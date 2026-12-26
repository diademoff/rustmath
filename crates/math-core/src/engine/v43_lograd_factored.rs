//! Factored product and quotient sign-chart solver for `v43_lograd`.
//!
//! Handles `prod F_i / prod G_j op 0`, `N / D op c` -> `(N - c*D) / D op 0`,
//! and shared-denominator `N1 / D op N2 / D` -> `(N1 - N2) / D op 0`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;

use super::dom::{CritPt, RawSet, build_cells_from_crits, eval_const_f64};
use super::norm::{expr_same, presimplify};
use super::poly::{
    diff_expr, extract_rat_poly, flatten_add, flatten_mul, mul_expr, poly_all_real_crits,
    surd_or_vieta_roots,
};
use super::solve_sub;

/// Attempts to solve a product/quotient relation via exact factor zero extraction
/// and raw-input cell sign evaluation.
pub(super) fn try_solve_factored(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    let factors = extract_sign_factors(left, right, var)?;
    let mut crits = Vec::new();
    for f in &factors {
        crits.extend(find_factor_zeros(raw_input, f, var, depth)?);
    }
    let set = build_cells_from_crits(raw_input, op, left, right, var, crits)?;
    let (rule, method) = if op == RelOp::Eq {
        ("ineq_find_critical_points", MethodId::InequalitySignChart)
    } else {
        ("ineq_rational_sign_chart", MethodId::InequalitySignChart)
    };
    Some((set, rule, method))
}

fn extract_sign_factors(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if *right == Expr::int(0) {
        return split_var_factors(left, var);
    }
    if *left == Expr::int(0) {
        return split_var_factors(right, var);
    }
    // `N / D op c` with non-zero constant `c` and variable denominator `D`.
    if !right.free_symbols().contains(var)
        && let Some((num, den)) = split_num_den(left, var)
    {
        let shifted = presimplify(
            &diff_expr(&num, &Expr::mul(vec![right.clone(), den.clone()])),
            var,
        );
        let mut out = Vec::new();
        push_base_factors(&shifted, var, &mut out);
        push_base_factors(&den, var, &mut out);
        if out.len() >= 2 {
            return Some(out);
        }
    }
    if !left.free_symbols().contains(var)
        && let Some((num, den)) = split_num_den(right, var)
    {
        let shifted = presimplify(
            &diff_expr(&Expr::mul(vec![left.clone(), den.clone()]), &num),
            var,
        );
        let mut out = Vec::new();
        push_base_factors(&shifted, var, &mut out);
        push_base_factors(&den, var, &mut out);
        if out.len() >= 2 {
            return Some(out);
        }
    }
    // Common variable denominator: `N1 / D op N2 / D` -> `(N1 - N2)` and `D`.
    if let (Some((n1, d1)), Some((n2, d2))) = (split_num_den(left, var), split_num_den(right, var))
        && expr_same(&d1, &d2, var)
    {
        let num_diff = presimplify(&diff_expr(&n1, &n2), var);
        let mut out = Vec::new();
        push_base_factors(&num_diff, var, &mut out);
        push_base_factors(&d1, var, &mut out);
        if out.len() >= 2 {
            return Some(out);
        }
    }
    None
}

fn split_var_factors(expr: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let mut raw = Vec::new();
    push_base_factors(expr, var, &mut raw);
    if raw.len() < 2 {
        return None;
    }
    Some(raw)
}

fn push_base_factors(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    for f in fs {
        let base = unwrap_power_factor(f);
        if base.free_symbols().contains(var) {
            out.push(base);
        }
    }
}

fn unwrap_power_factor(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(b, e) if as_rat(e).is_some_and(|r| !r.is_zero()) => unwrap_power_factor(b),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => unwrap_power_factor(&a[0]),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => unwrap_power_factor(&a[1]),
        _ => expr.clone(),
    }
}

fn split_num_den(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut num, mut den) = (Vec::new(), Vec::new());
    for f in fs {
        if let Expr::Pow(b, e) = f
            && let Some(r) = as_rat(e)
            && r.is_negative()
        {
            let pos = r.neg_val();
            let item = if pos.is_one() {
                b.as_ref().clone()
            } else {
                Expr::pow(
                    b.as_ref().clone(),
                    super::super::poly_extract::rat_expr(&pos),
                )
            };
            den.push(item);
        } else {
            num.push(f.clone());
        }
    }
    if den.is_empty() {
        return None;
    }
    let den_e = canon(&mul_expr(den)).ok()?;
    if !den_e.free_symbols().contains(var) {
        return None;
    }
    let num_e = canon(&mul_expr(num)).ok()?;
    Some((num_e, den_e))
}

/// Extracts all real zeros (and interval boundaries) of a single factor `F(x) = 0`.
fn find_factor_zeros(
    raw_input: &Expr,
    factor: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<Vec<CritPt>> {
    if !factor.free_symbols().contains(var) {
        return Some(Vec::new());
    }
    if let Expr::Func(FuncKind::Abs, a) = factor
        && a.len() == 1
    {
        return find_factor_zeros(raw_input, &a[0], var, depth);
    }
    if is_strictly_positive_sum(factor, var) {
        return Some(Vec::new());
    }
    if let Some((num, den)) = extract_rat_poly(factor, var) {
        let mut out = poly_all_real_crits(&num)?;
        out.extend(poly_all_real_crits(&den)?);
        return Some(out);
    }
    if let Some(rs) = surd_or_vieta_roots(factor, var) {
        return Some(rs);
    }
    let (set, _, _) = solve_sub(raw_input, RelOp::Eq, factor, &Expr::int(0), var, depth + 1)?;
    let mut out = Vec::new();
    for s in &set.spans {
        if let Some((pt, _)) = &s.lo {
            out.push(pt.clone());
        }
        if let Some((pt, _)) = &s.hi {
            out.push(pt.clone());
        }
    }
    Some(out)
}

/// Detects sums of nonnegative terms where at least one is strictly positive,
/// or sums `|a1*x + b1| + |a2*x + b2|` with distinct zeros (always `> 0`).
fn is_strictly_positive_sum(expr: &Expr, var: &SymbolId) -> bool {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    if terms.len() < 2 {
        return false;
    }
    let mut const_sum = 0.0;
    let mut nonneg_abs = Vec::new();
    for t in &terms {
        if !t.free_symbols().contains(var) {
            let Some(v) = eval_const_f64(t) else {
                return false;
            };
            const_sum += v;
        } else if is_nonneg_term(t) {
            if let Expr::Func(FuncKind::Abs, a) = t
                && a.len() == 1
            {
                nonneg_abs.push(&a[0]);
            }
        } else {
            return false;
        }
    }
    if const_sum > 1e-12 {
        return true;
    }
    if const_sum >= -1e-12
        && nonneg_abs.len() >= 2
        && let (Some((n1, d1)), Some((n2, d2))) = (
            extract_rat_poly(nonneg_abs[0], var),
            extract_rat_poly(nonneg_abs[1], var),
        )
        && d1.degree() == Some(0)
        && d2.degree() == Some(0)
        && let (Some(r1), Some(r2)) = (poly_all_real_crits(&n1), poly_all_real_crits(&n2))
    {
        return !r1.iter().any(|p1| {
            r2.iter()
                .any(|p2| (p1.approx - p2.approx).abs() <= 1e-9 * (1.0 + p1.approx.abs()))
        });
    }
    false
}

fn is_nonneg_term(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt, _) => true,
        Expr::Pow(b, e) => {
            if let Some(r) = as_rat(e) {
                r.is_integer() && r.numer().to_i64().is_some_and(|k| k > 0 && k % 2 == 0)
            } else {
                eval_const_f64(b).is_some_and(|v| v > 0.0)
            }
        }
        Expr::Mul(xs) => {
            let (mut coef, mut ok) = (1.0, true);
            for x in xs {
                if let Some(v) = eval_const_f64(x) {
                    coef *= v;
                } else if !is_nonneg_term(x) {
                    ok = false;
                }
            }
            ok && coef > 0.0
        }
        _ => false,
    }
}
