//! Auxiliary logarithmic transformations for `v43_lograd_log`:
//! dual-base same-argument rationalization, constant-base log quotient ratios,
//! and change-of-base to a single dominant constant base.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::dom::{RawSet, build_cells_from_crits, eval_const_f64};
use super::log::{collect_endpoints, common_denom_lcm, pow_pos_int, split_scaled_log};
use super::norm::{expr_same, log_arg_base, presimplify};
use super::poly::{
    diff_expr, flatten_add, flatten_mul, flip_op, int_from_expr, mul_expr, sum_expr,
};
use super::solve_sub;

/// Solves `p*log_{B1}(A) ± q*log_{B2}(A) op 0` via exact sign rationalization.
pub(super) fn try_same_arg_dual_base(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    let (c1, a1, b1) = split_scaled_log(terms[0], var)?;
    let (c2, a2, b2) = split_scaled_log(terms[1], var)?;
    if !expr_same(&a1, &a2, var) || expr_same(&b1, &b2, var) {
        return None;
    }
    let lcm = common_denom_lcm(&[(c1.clone(), a1.clone()), (c2.clone(), a2)])?;
    let mut k1 = c1.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?;
    let mut k2 = c2.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?;
    let mut eff_op = op;
    if k1 < 0 {
        k1 = -k1;
        k2 = -k2;
        eff_op = flip_op(eff_op);
    }
    if k1 == 0 || k2 == 0 || k1.abs() > 4 || k2.abs() > 4 {
        return None;
    }
    let b2_p = pow_pos_int(b2.clone(), k1 as u32);
    let b1_q = pow_pos_int(b1.clone(), k2.unsigned_abs() as u32);
    let mid = if k2 < 0 {
        diff_expr(&b2_p, &b1_q)
    } else {
        diff_expr(&Expr::mul(vec![b2_p, b1_q]), &Expr::int(1))
    };
    let prod = presimplify(
        &Expr::mul(vec![
            diff_expr(&a1, &Expr::int(1)),
            mid,
            diff_expr(&b1, &Expr::int(1)),
            diff_expr(&b2, &Expr::int(1)),
        ]),
        var,
    );
    let (sub, _, _) = solve_sub(raw_input, eff_op, &prod, &Expr::int(0), var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

/// Handles `(log_{b1}(U) - log_{b2}(U)) / (log_{b3}(V) - log_{b4}(V)) op K`.
pub(super) fn try_log_quotient_ratio(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (quot, k_expr, cur_op) = if !right.free_symbols().contains(var) {
        (left, right, op)
    } else if !left.free_symbols().contains(var) {
        (right, left, flip_op(op))
    } else {
        return None;
    };
    let (num, den) = split_simple_quotient(quot, var)?;
    let (u_arg, u_coef) = const_base_log_combo(&num, var)?;
    let (v_arg, v_coef) = const_base_log_combo(&den, var)?;
    if v_coef.abs() <= 1e-12 {
        return None;
    }
    let ratio = u_coef / v_coef;
    let target_rat = snap_small_rat(eval_const_f64(k_expr)? / ratio)?;
    if !verify_log_ratio_identity(&num, &den, k_expr, &target_rat, var) {
        return None;
    }
    let eff_op = if ratio > 0.0 { cur_op } else { flip_op(cur_op) };
    let reduced = Expr::log(u_arg, v_arg);
    let rhs = rat_expr(&target_rat);
    let (sub, _, _) = solve_sub(raw_input, eff_op, &reduced, &rhs, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn split_simple_quotient(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut num, mut den) = (Vec::new(), Vec::new());
    for f in fs {
        if let Expr::Pow(b, e) = f
            && int_from_expr(e) == Some(-1)
        {
            den.push(b.as_ref().clone());
        } else {
            num.push(f.clone());
        }
    }
    if den.is_empty() {
        return None;
    }
    let (n, d) = (mul_expr(num), mul_expr(den));
    (n.free_symbols().contains(var) && d.free_symbols().contains(var)).then_some((n, d))
}

fn const_base_log_combo(expr: &Expr, var: &SymbolId) -> Option<(Expr, f64)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let mut arg: Option<Expr> = None;
    let mut coef_sum = 0.0;
    for t in terms {
        let (c, a, b) = split_scaled_log(t, var)?;
        if b.free_symbols().contains(var) {
            return None;
        }
        let bv = eval_const_f64(&b)?;
        if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
            return None;
        }
        let cf = super::eval_num::rat_to_f64(&c)?;
        match &arg {
            None => arg = Some(a),
            Some(prev) if expr_same(prev, &a, var) => {}
            Some(_) => return None,
        }
        coef_sum += cf / bv.ln();
    }
    Some((arg?, coef_sum))
}

fn snap_small_rat(v: f64) -> Option<Rat> {
    for q in 1i64..=4 {
        let p = (v * (q as f64)).round() as i64;
        if p.abs() <= 4 && (v - (p as f64) / (q as f64)).abs() <= 1e-11 {
            return Rat::new(crate::num::Int::from_i64(p), crate::num::Int::from_i64(q)).ok();
        }
    }
    None
}

fn verify_log_ratio_identity(
    num: &Expr,
    den: &Expr,
    k_expr: &Expr,
    target_rat: &Rat,
    var: &SymbolId,
) -> bool {
    let mut u_terms = Vec::new();
    flatten_add(num, &mut u_terms);
    let mut v_terms = Vec::new();
    flatten_add(den, &mut v_terms);
    let (Some(u_inv), Some(v_inv)) = (
        exact_const_inv_log_sum(&u_terms, var),
        exact_const_inv_log_sum(&v_terms, var),
    ) else {
        return false;
    };
    let lhs_c = Expr::mul(vec![u_inv, Expr::pow(v_inv, Expr::int(-1))]);
    let rhs_c = Expr::mul(vec![
        k_expr.clone(),
        Expr::pow(rat_expr(target_rat), Expr::int(-1)),
    ]);
    let (Some(lv), Some(rv)) = (eval_const_f64(&lhs_c), eval_const_f64(&rhs_c)) else {
        return false;
    };
    (lv - rv).abs() <= 1e-12 * (1.0 + lv.abs())
}

fn exact_const_inv_log_sum(terms: &[&Expr], var: &SymbolId) -> Option<Expr> {
    let mut out = Vec::new();
    for t in terms {
        let (c, _, b) = split_scaled_log(t, var)?;
        out.push(Expr::mul(vec![
            rat_expr(&c),
            Expr::pow(Expr::ln(b), Expr::int(-1)),
        ]));
    }
    Some(sum_expr(out))
}

/// Rewrites variable-base logs `log_B(A) -> log_C(A) / log_C(B)` when one
/// constant base `C` is present alongside variable-base logs.
pub(super) fn try_change_to_common_base(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (mut const_bases, mut var_bases) = (Vec::new(), Vec::new());
    collect_log_bases(left, var, &mut const_bases, &mut var_bases);
    collect_log_bases(right, var, &mut const_bases, &mut var_bases);
    if const_bases.len() != 1 || var_bases.is_empty() {
        return None;
    }
    let c_base = &const_bases[0];
    let l2 = presimplify(&rewrite_var_logs_to_base(left, c_base, var), var);
    let r2 = presimplify(&rewrite_var_logs_to_base(right, c_base, var), var);
    if l2 == *left && r2 == *right {
        return None;
    }
    let (sub, _, _) = solve_sub(raw_input, op, &l2, &r2, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn collect_log_bases(expr: &Expr, var: &SymbolId, const_b: &mut Vec<Expr>, var_b: &mut Vec<Expr>) {
    if let Some((_, b)) = log_arg_base(expr) {
        if b.free_symbols().contains(var) {
            if !var_b.iter().any(|p| expr_same(p, &b, var)) {
                var_b.push(b);
            }
        } else if !const_b.contains(&b) {
            const_b.push(b);
        }
    }
    let _ = expr.any_child(|c| {
        collect_log_bases(c, var, const_b, var_b);
        false
    });
}

fn rewrite_var_logs_to_base(expr: &Expr, c_base: &Expr, var: &SymbolId) -> Expr {
    if let Some((arg, base)) = log_arg_base(expr)
        && base.free_symbols().contains(var)
    {
        let a2 = rewrite_var_logs_to_base(&arg, c_base, var);
        let b2 = rewrite_var_logs_to_base(&base, c_base, var);
        return Expr::mul(vec![
            Expr::log(a2, c_base.clone()),
            Expr::pow(Expr::log(b2, c_base.clone()), Expr::int(-1)),
        ]);
    }
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| rewrite_var_logs_to_base(c, c_base, var))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| rewrite_var_logs_to_base(c, c_base, var))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_var_logs_to_base(b, c_base, var),
            rewrite_var_logs_to_base(e, c_base, var),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| rewrite_var_logs_to_base(c, c_base, var))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

/// Absorbs `E(x) * log_B(c) op k` -> `log_B(c^(E(x))) op k` when `c` is a positive constant.
pub(super) fn try_scaled_const_log_absorb(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (prod, rhs, cur_op) = if !right.free_symbols().contains(var) {
        (left, right, op)
    } else if !left.free_symbols().contains(var) {
        (right, left, flip_op(op))
    } else {
        return None;
    };
    let mut fs = Vec::new();
    flatten_mul(prod, &mut fs);
    let (mut log_slot, mut rest) = (None, Vec::new());
    for f in fs {
        if log_slot.is_none()
            && let Some((a, b)) = log_arg_base(f)
            && !a.free_symbols().contains(var)
            && b.free_symbols().contains(var)
            && eval_const_f64(&a).is_some_and(|v| v > 0.0)
        {
            log_slot = Some((a, b));
        } else {
            rest.push(f.clone());
        }
    }
    let (c_arg, v_base) = log_slot?;
    let e_var = mul_expr(rest);
    if !e_var.free_symbols().contains(var) {
        return None;
    }
    let absorbed = Expr::log(Expr::pow(c_arg, e_var), v_base);
    let (sub, _, _) = solve_sub(raw_input, cur_op, &absorbed, rhs, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

/// Solves `c1*log_{b1}(A) + c2*log_{b2}(A) op d` when `exp(d / (c1/ln b1 + c2/ln b2))`
/// is an exact verified rational `r`.
pub(super) fn try_two_const_base_same_arg(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    let (mut arg, mut k_sum, mut d_terms) = (None::<Expr>, 0.0_f64, Vec::new());
    let mut log_cnt = 0usize;
    for t in terms {
        if let Some((c, a, b)) = split_scaled_log(t, var) {
            if b.free_symbols().contains(var) {
                return None;
            }
            let bv = eval_const_f64(&b)?;
            if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
                return None;
            }
            match &arg {
                None => arg = Some(a),
                Some(prev) if expr_same(prev, &a, var) => {}
                Some(_) => return None,
            }
            k_sum += super::eval_num::rat_to_f64(&c)? / bv.ln();
            log_cnt += 1;
        } else if !t.free_symbols().contains(var) {
            d_terms.push(t.clone());
        } else {
            return None;
        }
    }
    if log_cnt < 2 || k_sum.abs() <= 1e-12 {
        return None;
    }
    let d_val = eval_const_f64(&sum_expr(d_terms))?;
    let target = (-d_val / k_sum).exp();
    let r = snap_pos_rat(target)?;
    let eff_op = if k_sum > 0.0 { op } else { flip_op(op) };
    let (sub, _, _) = solve_sub(raw_input, eff_op, &arg?, &rat_expr(&r), var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn snap_pos_rat(v: f64) -> Option<Rat> {
    if !v.is_finite() || v <= 0.0 || v > 100.0 {
        return None;
    }
    for q in 1i64..=12 {
        let p = (v * (q as f64)).round() as i64;
        if (1..=100).contains(&p) && (v - (p as f64) / (q as f64)).abs() <= 1e-10 * (1.0 + v) {
            return Rat::new(crate::num::Int::from_i64(p), crate::num::Int::from_i64(q)).ok();
        }
    }
    None
}

/// Solves `log_{b1}(f + c) = log_{b2}(f)` (`b1 > b2 > 1, c > 0`) via unique
/// monotone power root `b1^u - b2^u = c` for small integer `u`.
pub(super) fn try_shifted_dual_base_log(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    if op != RelOp::Eq {
        return None;
    }
    let ((a1, b1), (a2, b2)) = (log_arg_base(left)?, log_arg_base(right)?);
    if b1.free_symbols().contains(var) || b2.free_symbols().contains(var) {
        return None;
    }
    let (v1, v2) = (eval_const_f64(&b1)?, eval_const_f64(&b2)?);
    if v1 <= 1.0 || v2 <= 1.0 || (v1 - v2).abs() <= 1e-9 {
        return None;
    }
    let gap = presimplify(&diff_expr(&a1, &a2), var);
    if gap.free_symbols().contains(var) {
        return None;
    }
    let cv = eval_const_f64(&gap)?;
    if (v1 > v2) != (cv > 0.0) {
        return None;
    }
    for &u in &[1i64, 2, 3, 4] {
        if (v1.powi(u as i32) - v2.powi(u as i32) - cv).abs() <= 1e-10 * (1.0 + cv.abs()) {
            let target = Expr::pow(b2, Expr::int(u));
            let (sub, _, _) = solve_sub(raw_input, RelOp::Eq, &a2, &target, var, depth + 1)?;
            return build_cells_from_crits(
                raw_input,
                op,
                left,
                right,
                var,
                collect_endpoints(&sub),
            );
        }
    }
    None
}
