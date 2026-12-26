//! Independent TCB verification for extended single-sqrt rational, log-of-sqrt,
//! and three-square-root inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, scale_vec, vec_to_const_rat,
};
use super::ineq_rad_val_verify::{RadVal, claimed_surd_hints, eval_rad, half_int_exp, sign_rad};
use super::ineq_varbase_verify::{assemble_intervals, intervals_match};
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, exact_eval, rational_eval, single_sqrt_rat_verify, sturm};

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

fn holds_op(op: RelOp, s: Ordering) -> bool {
    match op {
        RelOp::Lt => s == Ordering::Less,
        RelOp::Le => s != Ordering::Greater,
        RelOp::Gt => s == Ordering::Greater,
        RelOp::Ge => s != Ordering::Less,
        RelOp::Neq => s != Ordering::Equal,
        RelOp::Eq => s == Ordering::Equal,
    }
}

fn contains_func(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(_, _)) || expr.any_child(contains_func)
}

fn record_rad(inner: &Expr, var: &SymbolId, found: &mut Option<Expr>) -> bool {
    if !inner.free_symbols().contains(var) || contains_func(inner) {
        return false;
    }
    match found {
        None => {
            *found = Some(inner.clone());
            true
        }
        Some(prev) => eval::eval_diff_is_zero(prev, inner),
    }
}

fn find_single_sqrt(expr: &Expr, var: &SymbolId, found: &mut Option<Expr>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| find_single_sqrt(x, var, found)),
        Expr::Pow(b, e) => {
            if exact_eval::constant_rational(e).is_some_and(|r| r.is_integer()) {
                find_single_sqrt(b, var, found)
            } else {
                half_int_exp(e).is_some() && record_rad(b, var, found)
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => record_rad(&args[0], var, found),
        _ => false,
    }
}

fn collect_denoms(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(b, e) => {
            if exact_eval::constant_rational(e).is_some_and(|r| r.is_negative())
                && b.free_symbols().contains(var)
                && !out.contains(b.as_ref())
            {
                out.push(b.as_ref().clone());
            }
            collect_denoms(b, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_denoms(x, var, out));
        }
        _ => {}
    }
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

fn split_log_quot(expr: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut num_l, mut den_l) = (None, None);
    for x in xs {
        if let Some((a, b)) = log_parts(x)
            && num_l.is_none()
        {
            num_l = Some((a.clone(), b));
        } else if let Expr::Pow(inner, e) = x
            && exact_eval::constant_rational(e) == Some(Rat::from_i64(-1))
            && let Some((a, b)) = log_parts(inner)
            && den_l.is_none()
        {
            den_l = Some((a.clone(), b));
        } else {
            return None;
        }
    }
    let ((a, b1), (d, b2)) = (num_l?, den_l?);
    eval::eval_diff_is_zero(&b1, &b2).then_some((a, d, b1))
}

struct RadModel {
    op: RelOp,
    target: Expr,
    rad_expr: Expr,
    rn: UniPoly,
    rd: UniPoly,
    pos_exprs: Vec<Expr>,
    neq_exprs: Vec<Expr>,
    req_pos: Vec<Expr>,
    req_nonneg: Vec<Expr>,
}

fn build_log_single_model(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<RadModel> {
    let (arg, base) = log_parts(left)?;
    let (c, b_rat, bp) = (
        eval_const_exp_rat(right, 0)?,
        eval_const_exp_rat(&base, 0)?,
        const_base_primes(&base)?,
    );
    if !b_rat.is_positive() || b_rat.is_one() {
        return None;
    }
    let val = scale_vec(&bp, &c).and_then(|s| vec_to_const_rat(&s))?;
    let mut rad_opt = None;
    if !find_single_sqrt(arg, var, &mut rad_opt) {
        return None;
    }
    let rad_expr = rad_opt?;
    let (rn, rd) = rational_eval::univariate_fraction(&rad_expr, &Expr::int(0), var)?;
    let eff_op = if b_rat > Rat::one() { op } else { flip_op(op) };
    let target = Expr::add(vec![
        arg.clone(),
        Expr::mul(vec![Expr::int(-1), rat_expr(&val)]),
    ]);
    let mut neq_exprs = Vec::new();
    collect_denoms(arg, var, &mut neq_exprs);
    Some(RadModel {
        op: eff_op,
        target,
        rad_expr: rad_expr.clone(),
        rn,
        rd,
        pos_exprs: vec![arg.clone()],
        neq_exprs,
        req_pos: vec![arg.clone()],
        req_nonneg: vec![rad_expr],
    })
}

fn build_log_quot_model(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<RadModel> {
    let (arg_a, arg_b, base) = split_log_quot(left)?;
    let (c, b_rat) = (eval_const_exp_rat(right, 0)?, eval_const_exp_rat(&base, 0)?);
    if !b_rat.is_positive() || b_rat.is_one() {
        return None;
    }
    let (p, q) = (c.numer().to_i64()?, c.denom().to_i64()?);
    if !(1..=3).contains(&p) || !(1..=3).contains(&q) {
        return None;
    }
    let mut rad_opt = None;
    if !find_single_sqrt(&arg_a, var, &mut rad_opt) || !find_single_sqrt(&arg_b, var, &mut rad_opt)
    {
        return None;
    }
    let rad_expr = rad_opt?;
    let (rn, rd) = rational_eval::univariate_fraction(&rad_expr, &Expr::int(0), var)?;
    let a_q = if q == 1 {
        arg_a.clone()
    } else {
        Expr::pow(arg_a.clone(), Expr::int(q))
    };
    let b_p = if p == 1 {
        arg_b.clone()
    } else {
        Expr::pow(arg_b.clone(), Expr::int(p))
    };
    let bm1 = Expr::add(vec![arg_b.clone(), Expr::int(-1)]);
    let target = Expr::mul(vec![
        Expr::add(vec![a_q, Expr::mul(vec![Expr::int(-1), b_p])]),
        bm1.clone(),
    ]);
    let mut neq_exprs = vec![bm1];
    collect_denoms(&arg_a, var, &mut neq_exprs);
    collect_denoms(&arg_b, var, &mut neq_exprs);
    Some(RadModel {
        op,
        target,
        rad_expr: rad_expr.clone(),
        rn,
        rd,
        pos_exprs: vec![arg_a.clone(), arg_b.clone()],
        neq_exprs,
        req_pos: vec![arg_a, arg_b],
        req_nonneg: vec![rad_expr],
    })
}

fn build_rad_model(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<RadModel> {
    for (o, l, r) in [(op, left, right), (flip_op(op), right, left)] {
        if let Some(m) =
            build_log_single_model(o, l, r, var).or_else(|| build_log_quot_model(o, l, r, var))
        {
            return Some(m);
        }
    }
    let mut rad_opt = None;
    if !find_single_sqrt(left, var, &mut rad_opt) || !find_single_sqrt(right, var, &mut rad_opt) {
        return None;
    }
    let rad_expr = rad_opt?;
    let (rn, rd) = rational_eval::univariate_fraction(&rad_expr, &Expr::int(0), var)?;
    let target = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let mut neq_exprs = Vec::new();
    collect_denoms(left, var, &mut neq_exprs);
    collect_denoms(right, var, &mut neq_exprs);
    Some(RadModel {
        op,
        target,
        rad_expr: rad_expr.clone(),
        rn,
        rd,
        pos_exprs: Vec::new(),
        neq_exprs,
        req_pos: Vec::new(),
        req_nonneg: vec![rad_expr],
    })
}

fn certified_roots(poly: &UniPoly, hints: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    if let Some(rs) = roots_of(poly)
        && sturm::real_root_count(poly) == Ok(rs.len())
    {
        return Some(rs);
    }
    let mut found: Vec<QuadSurd> = hints
        .iter()
        .filter(|h| poly.eval_surd(h).is_ok_and(|v| v.is_zero()))
        .cloned()
        .collect();
    found = sorted_critical(found)?;
    (sturm::real_root_count(poly) == Ok(found.len())).then_some(found)
}

fn expr_crit_roots(expr: &Expr, var: &SymbolId, hints: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let poly_expr =
        single_sqrt_rat_verify::consequence_poly(expr, &Expr::int(0)).or_else(|| {
            rational_eval::univariate_fraction(expr, &Expr::int(0), var)
                .map(|(n, _)| n.to_expr(var))
        })?;
    let poly = UniPoly::from_expr(&poly_expr, var).ok()??;
    certified_roots(&poly, hints)
}

fn rad_model_holds(model: &RadModel, var: &SymbolId, pt: &QuadSurd) -> Option<bool> {
    let den = model.rd.eval_surd(pt).ok()?;
    if den.is_zero() {
        return Some(false);
    }
    let g = model.rn.eval_surd(pt).ok()?.checked_div(&den).ok()?;
    if g.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    for e in &model.pos_exprs {
        let Some(v) = eval_rad(e, var, &model.rad_expr, pt, &g) else {
            return Some(false);
        };
        if sign_rad(&v, &g)? != Ordering::Greater {
            return Some(false);
        }
    }
    for e in &model.neq_exprs {
        let Some(v) = eval_rad(e, var, &model.rad_expr, pt, &g) else {
            return Some(false);
        };
        if sign_rad(&v, &g)? == Ordering::Equal {
            return Some(false);
        }
    }
    let Some(tv) = eval_rad(&model.target, var, &model.rad_expr, pt, &g) else {
        return Some(false);
    };
    Some(holds_op(model.op, sign_rad(&tv, &g)?))
}

fn expected_rad_intervals(
    model: &RadModel,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<Interval>> {
    let mut crit = certified_roots(&model.rn, hints)?;
    crit.extend(certified_roots(&model.rd, hints)?);
    crit.extend(expr_crit_roots(&model.target, var, hints)?);
    for e in model.pos_exprs.iter().chain(&model.neq_exprs) {
        crit.extend(expr_crit_roots(e, var, hints)?);
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let cell_ok: Vec<bool> = samples
        .iter()
        .map(|pt| rad_model_holds(model, var, pt))
        .collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical
        .iter()
        .map(|pt| rad_model_holds(model, var, pt))
        .collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}

fn expected_three_sqrt(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let one = |e: &Expr| match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some(a[0].clone()),
        _ => None,
    };
    let two = |e: &Expr| {
        let Expr::Add(xs) = e else { return None };
        let [x, y] = xs.as_slice() else { return None };
        Some((one(x)?, one(y)?))
    };
    let (eff_op, a, b, c) = if let (Some(a), Some((b, c))) = (one(left), two(right)) {
        (op, a, b, c)
    } else if let (Some((b, c)), Some(a)) = (two(left), one(right)) {
        (flip_op(op), a, b, c)
    } else {
        return None;
    };
    let (pa, pb, pc) = (
        UniPoly::from_expr(&a, var).ok()??,
        UniPoly::from_expr(&b, var).ok()??,
        UniPoly::from_expr(&c, var).ok()??,
    );
    let diff = pa.checked_sub(&pb).ok()?.checked_sub(&pc).ok()?;
    let conseq = diff
        .checked_mul(&diff)
        .ok()?
        .checked_sub(
            &pb.checked_mul(&pc)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let mut crit = Vec::new();
    for p in [&pa, &pb, &pc, &conseq] {
        crit.extend(certified_roots(p, &[])?);
    }
    let critical = sorted_critical(crit)?;
    let holds_at = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb, vc) = (
            pa.eval_surd(pt).ok()?,
            pb.eval_surd(pt).ok()?,
            pc.eval_surd(pt).ok()?,
        );
        if va.sign_real().ok()? == Ordering::Less
            || vb.sign_real().ok()? == Ordering::Less
            || vc.sign_real().ok()? == Ordering::Less
        {
            return Some(false);
        }
        let v = RadVal {
            a: va.checked_sub(&vb).ok()?.checked_sub(&vc).ok()?,
            b: QuadSurd::from_rat(&Rat::from_i64(-2)),
        };
        Some(holds_op(eff_op, sign_rad(&v, &vb.checked_mul(&vc).ok()?)?))
    };
    let samples = cell_samples(&critical)?;
    let cell_ok: Vec<bool> = samples.iter().map(holds_at).collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical.iter().map(holds_at).collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}

fn has_guard_pos(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(e) => {
            eval::equivalent(e, target) || super::chain_equiv::chain_equiv(e, target)
        }
        _ => false,
    })
}

fn has_guard_nonneg(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::NonNegative(e) | Constraint::Positive(e) => {
            eval::equivalent(e, target) || super::chain_equiv::chain_equiv(e, target)
        }
        _ => false,
    })
}

/// Independently verifies extended radical and log-of-radical inequalities.
pub(super) fn check_rad_ext_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some(expected) = expected_three_sqrt(op, left, right, var) {
        let ok = expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    let model = build_rad_model(op, left, right, var)?;
    if model.req_pos.iter().any(|p| !has_guard_pos(ctx, p))
        || model.req_nonneg.iter().any(|r| !has_guard_nonneg(ctx, r))
    {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let hints = claimed_surd_hints(claimed);
    let expected = expected_rad_intervals(&model, var, &hints)?;
    let ok = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently computes expected intervals for a single-sqrt inequality
/// (used by sub-verifiers that reduce to an auxiliary `t`-inequality).
pub(super) fn expected_single_sqrt_intervals(
    problem: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (op, left, right) = rel_parts(problem)?;
    if op == RelOp::Eq {
        return None;
    }
    let model = build_rad_model(op, left, right, var)?;
    expected_rad_intervals(&model, var, &[])
}

/// Independently certifies that an extended radical inequality has no real solutions.
pub(crate) fn check_rad_ext_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    if let Some(iv) = expected_three_sqrt(op, left, right, var) {
        return iv.is_empty();
    }
    build_rad_model(op, left, right, var)
        .and_then(|m| expected_rad_intervals(&m, var, &[]))
        .is_some_and(|iv| iv.is_empty())
}
