//! Core logarithmic equation and inequality solver for `v43_lograd`:
//! same-base log combining, variable-base & constant-base rationalization,
//! and shared logarithmic helper utilities.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::dom::{CritPt, RawSet, build_cells_from_crits, eval_const_f64};
use super::log_aux::{
    try_change_to_common_base, try_log_quotient_ratio, try_same_arg_dual_base,
    try_scaled_const_log_absorb, try_shifted_dual_base_log, try_two_const_base_same_arg,
};
use super::norm::{expr_same, log_arg_base, presimplify};
use super::poly::{diff_expr, flatten_add, flatten_mul, flip_op, mul_expr, sum_expr};
use super::solve_sub;

pub(super) fn has_var_log(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, args) => {
            args.iter().any(|a| a.free_symbols().contains(var))
        }
        _ => expr.any_child(|c| has_var_log(c, var)),
    }
}

/// Attempts direct logarithmic algebraic reduction and rationalization.
pub(super) fn try_solve_log(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if !has_var_log(left, var) && !has_var_log(right, var) {
        return None;
    }
    let (rule, method) = if op == RelOp::Eq {
        ("log_eq_exponentiate", MethodId::LogarithmicEqStandard)
    } else {
        ("ineq_log_domain", MethodId::InequalityTranscendental)
    };
    if let Some(set) = try_same_base_combine(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_same_arg_dual_base(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_log_quotient_ratio(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_change_to_common_base(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_scaled_const_log_absorb(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_two_const_base_same_arg(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_shifted_dual_base_log(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    None
}

fn try_same_base_combine(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let (base, logs, rest) = collect_same_base_terms(&diff, var)?;
    let lcm = common_denom_lcm(&logs)?;
    let (pos_e, neg_e) = build_log_ratio_products(logs, lcm)?;
    let target = canon(&Expr::mul(vec![Expr::int(-lcm), sum_expr(rest)])).ok()?;
    rationalize_log_ratio(
        raw_input, op, left, right, &base, &pos_e, &neg_e, &target, var, depth,
    )
}

type SameBaseTerms = (Expr, Vec<(Rat, Expr)>, Vec<Expr>);

fn collect_same_base_terms(diff: &Expr, var: &SymbolId) -> Option<SameBaseTerms> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let mut base: Option<Expr> = None;
    let mut logs = Vec::new();
    let mut rest = Vec::new();
    for t in terms {
        if let Some((c, arg, b)) = split_scaled_log(t, var) {
            match &base {
                None => base = Some(b),
                Some(prev) if expr_same(prev, &b, var) => {}
                Some(_) => return None,
            }
            logs.push((c, arg));
        } else if has_var_log(t, var) {
            return None;
        } else {
            rest.push(t.clone());
        }
    }
    let b = base?;
    (!logs.is_empty()).then_some((b, logs, rest))
}

fn build_log_ratio_products(logs: Vec<(Rat, Expr)>, lcm: i64) -> Option<(Expr, Expr)> {
    let (mut pos_facs, mut neg_facs) = (Vec::new(), Vec::new());
    for (c, arg) in logs {
        let scaled = c.checked_mul(&Rat::from_i64(lcm)).ok()?;
        let k = scaled.is_integer().then(|| scaled.numer().to_i64())??;
        if k == 0 || k.abs() > 6 {
            return None;
        }
        let item = pow_pos_int(arg, k.unsigned_abs() as u32);
        if k > 0 {
            pos_facs.push(item);
        } else {
            neg_facs.push(item);
        }
    }
    Some((
        canon(&mul_expr(pos_facs)).ok()?,
        canon(&mul_expr(neg_facs)).ok()?,
    ))
}

#[allow(clippy::too_many_arguments)]
fn rationalize_log_ratio(
    raw_input: &Expr,
    op: RelOp,
    orig_l: &Expr,
    orig_r: &Expr,
    base: &Expr,
    pos_e: &Expr,
    neg_e: &Expr,
    target: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    if !base.free_symbols().contains(var) {
        return rationalize_const_base(
            raw_input, op, orig_l, orig_r, base, pos_e, neg_e, target, var, depth,
        );
    }
    let r = as_rat(target)?;
    let (p_i, q_i) = (r.numer().to_i64()?, r.denom().to_i64()?);
    if p_i.abs() > 6 || !(1..=4).contains(&q_i) {
        return None;
    }
    let pos_q = pow_pos_int(pos_e.clone(), q_i as u32);
    let neg_q = pow_pos_int(neg_e.clone(), q_i as u32);
    let ap = p_i.unsigned_abs() as u32;
    let (lhs_t, rhs_t) = if p_i >= 0 {
        (pos_q, Expr::mul(vec![neg_q, pow_pos_int(base.clone(), ap)]))
    } else {
        (Expr::mul(vec![pos_q, pow_pos_int(base.clone(), ap)]), neg_q)
    };
    let prod = presimplify(
        &Expr::mul(vec![
            diff_expr(base, &Expr::int(1)),
            diff_expr(&lhs_t, &rhs_t),
        ]),
        var,
    );
    let (sub, _, _) = solve_sub(raw_input, op, &prod, &Expr::int(0), var, depth + 1)?;
    build_cells_from_crits(raw_input, op, orig_l, orig_r, var, collect_endpoints(&sub))
}

#[allow(clippy::too_many_arguments)]
fn rationalize_const_base(
    raw_input: &Expr,
    op: RelOp,
    orig_l: &Expr,
    orig_r: &Expr,
    base: &Expr,
    pos_e: &Expr,
    neg_e: &Expr,
    target: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let bv = eval_const_f64(base)?;
    if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
        return Some(RawSet::empty());
    }
    let eff_op = if bv > 1.0 { op } else { flip_op(op) };
    let b_pow = if *target == Expr::int(0) {
        Expr::int(1)
    } else {
        Expr::pow(base.clone(), target.clone())
    };
    let rhs_e = presimplify(&Expr::mul(vec![neg_e.clone(), b_pow]), var);
    let lhs_e = presimplify(pos_e, var);
    let (sub, _, _) = solve_sub(raw_input, eff_op, &lhs_e, &rhs_e, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, orig_l, orig_r, var, collect_endpoints(&sub))
}

/// Solves `log_base(arg) = target_expr` for exact real `x` critical points.
pub(super) fn invert_log_eq(
    raw_input: &Expr,
    arg: &Expr,
    base: &Expr,
    target_expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<Vec<CritPt>> {
    let lhs = Expr::log(arg.clone(), base.clone());
    let (set, _, _) = solve_sub(raw_input, RelOp::Eq, &lhs, target_expr, var, depth + 1)?;
    Some(collect_endpoints(&set))
}

pub(super) fn split_scaled_log(term: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    if let Some((a, b)) = log_arg_base(term)
        && (a.free_symbols().contains(var) || b.free_symbols().contains(var))
    {
        return Some((Rat::one(), a, b));
    }
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coef, mut log_part) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = as_rat(f) {
            coef = coef.checked_mul(&r).ok()?;
        } else if log_part.is_none()
            && let Some((a, b)) = log_arg_base(f)
            && (a.free_symbols().contains(var) || b.free_symbols().contains(var))
        {
            log_part = Some((a, b));
        } else {
            return None;
        }
    }
    let (a, b) = log_part?;
    Some((coef, a, b))
}

pub(super) fn common_denom_lcm(logs: &[(Rat, Expr)]) -> Option<i64> {
    let mut lcm = 1i64;
    for (c, _) in logs {
        let d = c.denom().to_i64()?;
        lcm = lcm_i64(lcm, d)?;
        if lcm > 6 {
            return None;
        }
    }
    Some(lcm)
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a.abs(), b.abs());
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

pub(super) fn pow_pos_int(base: Expr, exp: u32) -> Expr {
    if exp == 0 {
        Expr::int(1)
    } else if exp == 1 {
        base
    } else {
        Expr::pow(base, Expr::int(i64::from(exp)))
    }
}

pub(super) fn collect_endpoints(set: &RawSet) -> Vec<CritPt> {
    let mut out = Vec::new();
    for s in &set.spans {
        if let Some((pt, _)) = &s.lo {
            out.push(pt.clone());
        }
        if let Some((pt, _)) = &s.hi {
            out.push(pt.clone());
        }
    }
    out
}
