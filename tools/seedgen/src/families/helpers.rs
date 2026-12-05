//! Shared generator helpers for planted ground truth and independent AST bodies.

use math_core::ast::{Expr, FuncKind, MathConst};

use crate::truth::{PlantedRoot, PlantedTruth};

/// Standard variable-axis choices for single-variable families.
pub const VARS_SINGLE: &[&str] = &["x", "t", "s"];

/// Empty variable-axis slice for variable-free or multi-variable families.
pub const VARS_NONE: &[&str] = &[];

/// Sorts real roots ascending, deduplicates within `1e-12`, and wraps as `PlantedTruth::Roots`.
#[must_use]
pub fn roots_sorted(mut values: Vec<f64>) -> PlantedTruth {
    values.sort_by(f64::total_cmp);
    let mut out: Vec<PlantedRoot> = Vec::with_capacity(values.len());
    for v in values {
        if out.last().is_none_or(|prev| (v - prev.value).abs() > 1e-12) {
            out.push(PlantedRoot {
                value: v,
                multiplicity: None,
            });
        }
    }
    PlantedTruth::Roots(out)
}

/// Sorts real roots ascending, counts duplicates within `1e-12`, and plants exact multiplicities.
#[must_use]
pub fn roots_with_mult(mut values: Vec<f64>) -> PlantedTruth {
    values.sort_by(f64::total_cmp);
    let mut out: Vec<PlantedRoot> = Vec::with_capacity(values.len());
    for v in values {
        if let Some(prev) = out.last_mut()
            && (v - prev.value).abs() <= 1e-12
        {
            prev.multiplicity = prev.multiplicity.map(|m| m.saturating_add(1));
        } else {
            out.push(PlantedRoot {
                value: v,
                multiplicity: Some(1),
            });
        }
    }
    PlantedTruth::Roots(out)
}

/// Builds a single planted double root (`multiplicity = Some(2)`).
#[must_use]
pub fn double_root(value: f64) -> PlantedTruth {
    PlantedTruth::Roots(vec![PlantedRoot {
        value,
        multiplicity: Some(2),
    }])
}

/// Builds `ExprEquivProbes` by evaluating `f` at each probe point.
#[must_use]
pub fn expr_probes(points: &[f64], f: impl Fn(f64) -> f64) -> PlantedTruth {
    PlantedTruth::ExprEquivProbes(points.iter().map(|&x| (x, f(x))).collect())
}

/// Builds `PlantedTruth::Inequality`, merging coincident boundaries by AND (open pole wins)
/// and probing every gap midpoint between adjacent distinct boundaries.
#[must_use]
pub fn ineq_truth(mut boundaries: Vec<(f64, bool)>, holds: impl Fn(f64) -> bool) -> PlantedTruth {
    boundaries.sort_by(|a, b| a.0.total_cmp(&b.0));
    let mut uniq: Vec<(f64, bool)> = Vec::with_capacity(boundaries.len());
    for (pos, inc) in boundaries {
        if let Some(prev) = uniq.last_mut()
            && (pos - prev.0).abs() <= 1e-11
        {
            // Open boundaries (poles / strict domain edges) always beat closed roots.
            prev.1 &= inc;
        } else {
            uniq.push((pos, inc));
        }
    }
    let mut probes = Vec::new();
    if uniq.is_empty() {
        for x in [-3.0, 0.0, 3.0] {
            probes.push((x, holds(x)));
        }
    } else {
        let left = uniq[0].0 - 1.5;
        probes.push((left, holds(left)));
        for pair in uniq.windows(2) {
            let (a, b) = (pair[0].0, pair[1].0);
            if b - a > 1e-5 {
                let mid = 0.5 * (a + b);
                probes.push((mid, holds(mid)));
            }
        }
        let right = uniq[uniq.len() - 1].0 + 1.5;
        probes.push((right, holds(right)));
    }
    PlantedTruth::Inequality {
        probes,
        boundaries: uniq,
    }
}

/// Evaluates an inequality relation operator (`<`, `<=`, `>`, `>=`, `!=`) on two `f64` values.
#[must_use]
pub fn eval_ineq_op(lhs: f64, op: &str, rhs: f64) -> bool {
    match op {
        "<" => lhs < rhs,
        "<=" => lhs <= rhs,
        ">" => lhs > rhs,
        ">=" => lhs >= rhs,
        "!=" => (lhs - rhs).abs() > 1e-12,
        _ => false,
    }
}

/// True when `op` includes equality (`<=` or `>=`).
#[must_use]
pub fn op_inclusive(op: &str) -> bool {
    matches!(op, "<=" | ">=")
}

/// Evaluates descending polynomial coefficients `[c_n, ..., c_0]` at `x` via Horner's method.
#[must_use]
pub fn eval_poly(coeffs: &[i64], x: f64) -> f64 {
    coeffs.iter().fold(0.0, |acc, &c| acc * x + c as f64)
}

/// Exact integer `order`-th derivative of descending polynomial coefficients.
#[must_use]
pub fn poly_deriv_coeffs(coeffs: &[i64], order: u8) -> Vec<i64> {
    let mut cur = coeffs.to_vec();
    for _ in 0..order {
        if cur.len() <= 1 {
            return vec![0];
        }
        let deg = cur.len() - 1;
        cur = cur[..deg]
            .iter()
            .enumerate()
            .map(|(i, &c)| c * (deg - i) as i64)
            .collect();
    }
    cur
}

/// Exact `order`-th derivative of `sin(a * x)` at `x`.
#[must_use]
pub fn deriv_sin_ax(a: i64, order: u8, x: f64) -> f64 {
    let scale = (a as f64).powi(i32::from(order));
    let ax = a as f64 * x;
    let trig = match order % 4 {
        0 => ax.sin(),
        1 => ax.cos(),
        2 => -ax.sin(),
        _ => -ax.cos(),
    };
    scale * trig
}

/// Exact `order`-th derivative of `cos(a * x)` at `x`.
#[must_use]
pub fn deriv_cos_ax(a: i64, order: u8, x: f64) -> f64 {
    let scale = (a as f64).powi(i32::from(order));
    let ax = a as f64 * x;
    let trig = match order % 4 {
        0 => ax.cos(),
        1 => -ax.sin(),
        2 => -ax.cos(),
        _ => ax.sin(),
    };
    scale * trig
}

/// Exact `order`-th derivative of `e^(a * x)` at `x`.
#[must_use]
pub fn deriv_exp_ax(a: i64, order: u8, x: f64) -> f64 {
    (a as f64).powi(i32::from(order)) * (a as f64 * x).exp()
}

/// Exact `order`-th derivative (`order >= 1`) of `ln(x)` at `x > 0`.
#[must_use]
pub fn deriv_ln_x(order: u8, x: f64) -> f64 {
    let n = i32::from(order);
    let fact: f64 = (1..n).fold(1.0, |acc, k| acc * f64::from(k));
    let sign = if order % 2 == 1 { 1.0 } else { -1.0 };
    sign * fact / x.powi(n)
}

/// Exact `order`-th derivative of `1 / x` at `x != 0`.
#[must_use]
pub fn deriv_recip_x(order: u8, x: f64) -> f64 {
    let n = i32::from(order);
    let fact: f64 = (1..=n).fold(1.0, |acc, k| acc * f64::from(k));
    let sign = if order.is_multiple_of(2) { 1.0 } else { -1.0 };
    sign * fact / x.powi(n + 1)
}

/// Builds a polynomial `Expr` from descending integer coefficients `[c_n, ..., c_0]`.
#[must_use]
pub fn ast_poly(coeffs: &[i64], var: &str) -> Expr {
    let len = coeffs.len();
    let mut terms = Vec::new();
    for (idx, &c) in coeffs.iter().enumerate() {
        if c == 0 {
            continue;
        }
        let pow = (len - 1 - idx) as i64;
        let term = match pow {
            0 => Expr::int(c),
            1 if c == 1 => Expr::sym(var),
            1 => Expr::mul(vec![Expr::int(c), Expr::sym(var)]),
            p if c == 1 => Expr::pow(Expr::sym(var), Expr::int(p)),
            p => Expr::mul(vec![Expr::int(c), Expr::pow(Expr::sym(var), Expr::int(p))]),
        };
        terms.push(term);
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.swap_remove(0),
        _ => Expr::add(terms),
    }
}

/// Builds `num / den` as `Expr::mul([num, den^-1])`.
#[must_use]
pub fn ast_div(num: Expr, den: Expr) -> Expr {
    Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
}

/// Builds `e^arg`.
#[must_use]
pub fn ast_exp(arg: Expr) -> Expr {
    Expr::pow(Expr::constant(MathConst::E), arg)
}

/// Builds `sin(arg)`.
#[must_use]
pub fn ast_sin(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![arg])
}

/// Builds `cos(arg)`.
#[must_use]
pub fn ast_cos(arg: Expr) -> Expr {
    Expr::func(FuncKind::Cos, vec![arg])
}

/// Builds `ln(arg)`.
#[must_use]
pub fn ast_ln(arg: Expr) -> Expr {
    Expr::ln(arg)
}

/// Builds 8 finite-difference points strictly above `lower_exclusive`.
#[must_use]
pub fn fd_points_above(lower_exclusive: f64) -> Vec<f64> {
    [0.37, 0.83, 1.29, 1.71, 2.13, 2.57, 3.11, 3.67]
        .iter()
        .map(|&d| lower_exclusive + d)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::ineq_truth;
    use crate::truth::PlantedTruth;

    #[test]
    fn ineq_truth_probes_narrow_gaps_and_merges_coincident_poles_open() {
        let truth = ineq_truth(vec![(1.0, true), (1.5, true), (1.5, false)], |x| {
            (1.0..1.5).contains(&x)
        });
        let PlantedTruth::Inequality { probes, boundaries } = truth else {
            return;
        };
        assert_eq!(boundaries, vec![(1.0, true), (1.5, false)]);
        assert!(probes.iter().any(|&(x, ok)| (x - 1.25).abs() < 1e-12 && ok));
    }
}
