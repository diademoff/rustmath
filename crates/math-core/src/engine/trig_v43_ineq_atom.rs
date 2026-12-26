//! Single-trig-atom substitution solver: rewrites an inequality into `t = atom(u)`
//! (`sin`, `cos`, `tan`, `cot`, or `sin +- cos`), delegates solving in `t` to
//! `tsolve`, and lifts real `t`-intervals via `lift`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported};

use super::atom_rw::{ExtraGuards, rewrite_pair};
use super::eval_num::{has_var_inv_trig, has_var_trig, is_circ};
use super::ext::{
    AngleLin, PeriodKind, build_periodic_answer, finalize_direct, fresh_param, linear_angle,
    sum_expr,
};
use super::lift::lift_to_periodic;
use super::tsolve::{apply_domain_to_t, solve_t_ineq};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AtomKind {
    Sin,
    Cos,
    Tan,
    Cot,
    SinMinusCos,
    SinPlusCos,
}

/// Route 2A: solves single-trig-atom inequalities by substitution `t = atom(u)`.
pub(super) fn try_single_atom(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !has_var_trig(input, var) || has_var_inv_trig(input, var) {
        return Ok(None);
    }
    let Some(base_u) = smallest_linear_arg(input, var) else {
        return Ok(None);
    };
    let Some(lin) = linear_angle(&base_u, var) else {
        return Ok(None);
    };
    let t_sym = fresh_param("t_trig", input);
    let (pre_l, pre_r, q1_guard) = preprocess_log_tan(left, right, &base_u);
    let kinds = [
        AtomKind::Sin,
        AtomKind::Cos,
        AtomKind::Tan,
        AtomKind::Cot,
        AtomKind::SinMinusCos,
        AtomKind::SinPlusCos,
    ];
    for kind in kinds {
        if let Some(res) = try_one_atom(
            input,
            op,
            (&pre_l, &pre_r),
            (&base_u, &lin),
            (kind, q1_guard),
            (var, &t_sym),
            opts,
        )? {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn try_one_atom(
    input: &Expr,
    op: RelOp,
    sides: (&Expr, &Expr),
    angle: (&Expr, &AngleLin),
    cfg: (AtomKind, bool),
    vars: (&SymbolId, &SymbolId),
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (kind, q1_guard) = cfg;
    let (var, t_sym) = vars;
    let t_expr = Expr::Symbol(t_sym.clone());
    let mut guards = ExtraGuards {
        q1_only: q1_guard,
        ..ExtraGuards::default()
    };
    let Some((tl, tr)) = rewrite_pair(sides.0, sides.1, angle.0, kind, &t_expr, &mut guards) else {
        return Ok(None);
    };
    if tl.free_symbols().contains(var) || tr.free_symbols().contains(var) {
        return Ok(None);
    }
    let Some(raw_ivs) = solve_t_ineq(op, &tl, &tr, t_sym, opts)? else {
        return Ok(None);
    };
    let t_ivs = apply_domain_to_t(
        raw_ivs,
        matches!(kind, AtomKind::Sin | AtomKind::Cos),
        matches!(kind, AtomKind::SinMinusCos | AtomKind::SinPlusCos),
        guards.q1_only && matches!(kind, AtomKind::Tan | AtomKind::Cot),
        guards.exclude_zero,
        guards.exclude_pm_one,
    )?;
    let param = fresh_param("k", input);
    let Some(p_ivs) = lift_to_periodic(&t_ivs, kind, angle.1, guards.q1_only, &param)? else {
        return Ok(None);
    };
    let ans = build_periodic_answer(var, p_ivs);
    Ok(finalize_direct(
        input,
        var,
        ans,
        "trig_v43_atom_ineq",
        MethodId::TrigInequality,
    ))
}

fn smallest_linear_arg(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut args = Vec::new();
    collect_trig_args(expr, var, &mut args);
    args.into_iter()
        .min_by(|(_, a), (_, b)| cmp_slope(&a.slope, &b.slope))
        .map(|(e, _)| e)
}

fn cmp_slope(a: &PeriodKind, b: &PeriodKind) -> Ordering {
    match (a, b) {
        (PeriodKind::Rat(x), PeriodKind::Rat(y)) | (PeriodKind::Pi(x), PeriodKind::Pi(y)) => {
            x.abs().cmp(&y.abs())
        }
        (PeriodKind::Rat(_), PeriodKind::Pi(_)) => Ordering::Less,
        (PeriodKind::Pi(_), PeriodKind::Rat(_)) => Ordering::Greater,
    }
}

fn collect_trig_args(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, AngleLin)>) {
    if let Expr::Func(k, a) = expr
        && a.len() == 1
        && is_circ(*k)
        && a[0].free_symbols().contains(var)
        && let Some(lin) = linear_angle(&a[0], var)
    {
        out.push((a[0].clone(), lin));
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_trig_args(x, var, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_trig_args(a, var, out);
            collect_trig_args(b, var, out);
        }
        _ => {}
    }
}

/// Folds `log_b(sin(u)) - log_b(cos(u))` into `log_b(tan(u))` while marking Q1 guard.
fn preprocess_log_tan(left: &Expr, right: &Expr, u: &Expr) -> (Expr, Expr, bool) {
    let mut q1 = false;
    (
        fold_log_sin_cos(left, u, &mut q1),
        fold_log_sin_cos(right, u, &mut q1),
        q1,
    )
}

fn fold_log_sin_cos(expr: &Expr, u: &Expr, q1: &mut bool) -> Expr {
    match expr {
        Expr::Add(xs) => {
            let mut terms: Vec<Expr> = xs.iter().map(|x| fold_log_sin_cos(x, u, q1)).collect();
            merge_log_sin_minus_cos(&mut terms, u, q1);
            sum_expr(terms)
        }
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| fold_log_sin_cos(x, u, q1)).collect()),
        Expr::Pow(b, e) => Expr::pow(fold_log_sin_cos(b, u, q1), fold_log_sin_cos(e, u, q1)),
        Expr::Func(k, xs) => {
            Expr::func(*k, xs.iter().map(|x| fold_log_sin_cos(x, u, q1)).collect())
        }
        _ => expr.clone(),
    }
}

fn merge_log_sin_minus_cos(terms: &mut Vec<Expr>, u: &Expr, q1: &mut bool) {
    let (mut pos_sin, mut neg_cos) = (None, None);
    for (i, t) in terms.iter().enumerate() {
        if let Expr::Func(FuncKind::Log, a) = t
            && a.len() == 2
            && matches!(&a[0], Expr::Func(FuncKind::Sin, s) if s.as_slice() == [u.clone()])
        {
            pos_sin = Some((i, a[1].clone()));
        }
        if let Expr::Mul(ms) = t
            && ms.len() == 2
            && let Some(Expr::Func(FuncKind::Log, a)) = if ms[0] == Expr::int(-1) {
                Some(&ms[1])
            } else if ms[1] == Expr::int(-1) {
                Some(&ms[0])
            } else {
                None
            }
            && a.len() == 2
            && matches!(&a[0], Expr::Func(FuncKind::Cos, c) if c.as_slice() == [u.clone()])
        {
            neg_cos = Some((i, a[1].clone()));
        }
    }
    if let (Some((si, sb)), Some((ci, cb))) = (pos_sin, neg_cos)
        && sb == cb
    {
        *q1 = true;
        let (hi, lo) = if si > ci { (si, ci) } else { (ci, si) };
        terms.remove(hi);
        terms.remove(lo);
        terms.push(Expr::log(Expr::func(FuncKind::Tan, vec![u.clone()]), sb));
    }
}
