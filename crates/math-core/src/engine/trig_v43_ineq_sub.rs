//! Route 1 (constant-trig reduction) and Route 3A (inverse-trig algebraic
//! reduction) delegating via `SubProof`.

#![forbid(unsafe_code)]

use crate::ast::{BaseSet, Expr, FuncKind, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::verify::domain_check_const;

use super::eval_num::{
    any_node, const_f64, flatten_mul, has_trig_or_inv, has_var_inv_trig, has_var_trig, is_circ,
    is_inv_trig,
};
use super::ext::{finalize_subproof, neg_expr, rat_expr};

/// Route 1: exact special-angle constant trig folding & monotone constant trig log bases.
pub(super) fn try_const_trig_reduce(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if has_var_trig(input, var) || has_var_inv_trig(input, var) {
        return Ok(None);
    }
    if domain_check_const::reject_unsatisfiable_const(input, BaseSet::Real).is_err() {
        return Ok(None);
    }
    let sub_opts = Opts::new()
        .with_target_var(var.clone())
        .with_preview_only(opts.preview_only());
    if let Some(res) = try_const_trig_fold(input, op, left, right, var, &sub_opts)? {
        return Ok(Some(res));
    }
    try_const_log_base(input, op, left, right, var, &sub_opts)
}

fn try_const_trig_fold(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    sub_opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let fl = crate::engine::m3_trig_steps::substitute_table_leaves(left)?;
    let fr = crate::engine::m3_trig_steps::substitute_table_leaves(right)?;
    if fl.is_none() && fr.is_none() {
        return Ok(None);
    }
    let reduced = Expr::rel(
        op,
        fl.unwrap_or_else(|| left.clone()),
        fr.unwrap_or_else(|| right.clone()),
    );
    if reduced == *input || has_trig_or_inv(&reduced) {
        return Ok(None);
    }
    let Ok((sub_sol, _)) = crate::engine::api::solve_with_report(&reduced, sub_opts) else {
        return Ok(None);
    };
    Ok(finalize_subproof(input, var, &sub_sol, "trig_const_reduce"))
}

fn try_const_log_base(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    sub_opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (Some((c1, u1, b1)), Some((c2, u2, b2))) = (
        scaled_const_base_log(left, var),
        scaled_const_base_log(right, var),
    ) else {
        return Ok(None);
    };
    if b1 != b2 || !c1.is_positive() || !c2.is_positive() {
        return Ok(None);
    }
    let Some(bv) = const_f64(&b1) else {
        return Ok(None);
    };
    let rep = if bv > 1e-6 && bv < 1.0 - 1e-6 {
        Expr::rat(1, 2)
    } else if bv > 1.0 + 1e-6 {
        Expr::int(2)
    } else {
        return Ok(None);
    };
    let (nl, nr) = if c1 == c2 {
        (Expr::log(u1, rep.clone()), Expr::log(u2, rep))
    } else {
        (
            Expr::mul(vec![rat_expr(&c1), Expr::log(u1, rep.clone())]),
            Expr::mul(vec![rat_expr(&c2), Expr::log(u2, rep)]),
        )
    };
    let reduced = Expr::rel(op, nl, nr);
    let Ok((sub_sol, _)) = crate::engine::api::solve_with_report(&reduced, sub_opts) else {
        return Ok(None);
    };
    Ok(finalize_subproof(
        input,
        var,
        &sub_sol,
        "trig_const_log_base",
    ))
}

fn scaled_const_base_log(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut log_part) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Log, args) = f
            && let [arg, base] = args.as_slice()
            && base.free_symbols().is_empty()
            && arg.free_symbols().contains(var)
            && log_part.is_none()
        {
            log_part = Some((arg, base));
        } else {
            return None;
        }
    }
    let (arg, base) = log_part?;
    match arg {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            Some((coeff.checked_mul(&half).ok()?, a[0].clone(), base.clone()))
        }
        _ => Some((coeff, arg.clone(), base.clone())),
    }
}

/// Route 3: inverse-trig algebraic reduction, monotonic comparison, and factored products.
pub(super) fn try_inv_trig(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !has_var_inv_trig(input, var) {
        return Ok(None);
    }
    let sub_opts = Opts::new()
        .with_target_var(var.clone())
        .with_preview_only(opts.preview_only());
    if let Some(res) = try_inv_trig_alg(input, op, left, right, var, &sub_opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::sub_ext::try_inv_trig_mono(input, op, left, right, var, &sub_opts)? {
        return Ok(Some(res));
    }
    super::sub_ext::try_inv_trig_factored(input, op, left, right, var)
}

fn try_inv_trig_alg(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    sub_opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let mut unit_args = Vec::new();
    let mut changed = false;
    let nl = rewrite_trig_of_inv(left, &mut unit_args, &mut changed);
    let nr = rewrite_trig_of_inv(right, &mut unit_args, &mut changed);
    if !changed || has_var_inv_trig(&nl, var) || has_var_inv_trig(&nr, var) {
        return Ok(None);
    }
    let rel = Expr::rel(op, nl, nr);
    let needs_box = unit_args.iter().any(|u| {
        let rad = Expr::add(vec![
            Expr::int(1),
            neg_expr(Expr::pow(u.clone(), Expr::int(2))),
        ]);
        !has_sqrt_of(&rel, &rad)
    });
    let reduced = if needs_box {
        let mut mems = vec![rel];
        for u in unit_args {
            mems.push(Expr::rel(RelOp::Ge, u.clone(), Expr::int(-1)));
            mems.push(Expr::rel(RelOp::Le, u, Expr::int(1)));
        }
        Expr::system(mems)
    } else {
        rel
    };
    let Ok((sub_sol, _)) = crate::engine::api::solve_with_report(&reduced, sub_opts) else {
        return Ok(None);
    };
    Ok(finalize_subproof(
        input,
        var,
        &sub_sol,
        "inv_trig_alg_reduce",
    ))
}

fn has_sqrt_of(expr: &Expr, target: &Expr) -> bool {
    let tc = canon(target).ok();
    any_node(
        expr,
        &|e| matches!(e, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && (a[0] == *target || (tc.is_some() && canon(&a[0]).ok() == tc))),
    )
}

fn rewrite_trig_of_inv(expr: &Expr, unit_args: &mut Vec<Expr>, changed: &mut bool) -> Expr {
    match expr {
        Expr::Func(outer, args) if args.len() == 1 && is_circ(*outer) => {
            if let Some(rw) = alg_trig_of_inv(*outer, &args[0], unit_args) {
                *changed = true;
                return rw;
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| rewrite_trig_of_inv(x, unit_args, changed))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| rewrite_trig_of_inv(x, unit_args, changed))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_trig_of_inv(b, unit_args, changed),
            rewrite_trig_of_inv(e, unit_args, changed),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_trig_of_inv(x, unit_args, changed))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn alg_trig_of_inv(outer: FuncKind, arg: &Expr, unit_args: &mut Vec<Expr>) -> Option<Expr> {
    let (scale, inner, u) = split_scaled_inv(arg)?;
    if matches!(inner, FuncKind::Asin | FuncKind::Acos) && !unit_args.contains(&u) {
        unit_args.push(u.clone());
    }
    let rad = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::int(1),
            neg_expr(Expr::pow(u.clone(), Expr::int(2))),
        ])],
    );
    if scale == Rat::one() {
        return match (outer, inner) {
            (FuncKind::Sin, FuncKind::Asin)
            | (FuncKind::Cos, FuncKind::Acos)
            | (FuncKind::Tan, FuncKind::Atan)
            | (FuncKind::Cot, FuncKind::Acot) => Some(u),
            (FuncKind::Cos, FuncKind::Asin) | (FuncKind::Sin, FuncKind::Acos) => Some(rad),
            _ => None,
        };
    }
    if scale == Rat::new(Int::one(), Int::from_i64(2)).ok()? && inner == FuncKind::Acos {
        let num = match outer {
            FuncKind::Sin => Expr::add(vec![Expr::int(1), neg_expr(u)]),
            FuncKind::Cos => Expr::add(vec![Expr::int(1), u]),
            _ => return None,
        };
        return Some(Expr::func(
            FuncKind::Sqrt,
            vec![Expr::mul(vec![Expr::rat(1, 2), num])],
        ));
    }
    alg_double_inv(outer, inner, u, rad, &scale)
}

fn alg_double_inv(
    outer: FuncKind,
    inner: FuncKind,
    u: Expr,
    rad: Expr,
    scale: &Rat,
) -> Option<Expr> {
    if *scale != Rat::from_i64(2) || !matches!(inner, FuncKind::Asin | FuncKind::Acos) {
        return None;
    }
    match (outer, inner) {
        (FuncKind::Cos, FuncKind::Asin) => Some(Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-2), Expr::pow(u, Expr::int(2))]),
        ])),
        (FuncKind::Cos, FuncKind::Acos) => Some(Expr::add(vec![
            Expr::mul(vec![Expr::int(2), Expr::pow(u, Expr::int(2))]),
            Expr::int(-1),
        ])),
        (FuncKind::Sin, FuncKind::Asin | FuncKind::Acos) => {
            Some(Expr::mul(vec![Expr::int(2), u, rad]))
        }
        _ => None,
    }
}

pub(super) fn split_scaled_inv(expr: &Expr) -> Option<(Rat, FuncKind, Expr)> {
    if let Expr::Func(k, a) = expr
        && is_inv_trig(*k)
        && a.len() == 1
    {
        return Some((Rat::one(), *k, a[0].clone()));
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Expr::Func(k, a) = f
            && is_inv_trig(*k)
            && a.len() == 1
        {
            found = Some((*k, a[0].clone()));
        } else {
            return None;
        }
    }
    let (k, u) = found?;
    Some((coeff, k, u))
}
