//! Exact verification for single-logarithm equations with quadratic arguments
//! whose roots involve radicals of exponential constants (e.g. `ln(x^2+4x-5)=1`).

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::Rat;

use super::{domain_filter_log_ext, eval, exact_eval, rational_eval};

/// Proves `log_b(a*x^2 + b*x + c) = k` at `x = p + q*sqrt(D)` by exact
/// substitution `a*x^2 + b*x + c == b^k` with `sqrt(D)^2 -> D`.
pub(crate) fn single_log_quad_zero(problem: &Expr, var: &SymbolId, root: &Expr) -> bool {
    let Some((base, arg, k_expr)) = parse_single_log_eq(problem) else {
        return false;
    };
    let Some(value) = eval_quad_at_affine_sqrt(&arg, var, root) else {
        return false;
    };
    let target = Expr::pow(base, k_expr);
    eval::eval_diff_is_zero(&value, &target)
}

/// Proves `arg(root) > 0` when `arg` is quadratic in `var` and `root = p + q*sqrt(D)`.
pub(crate) fn is_quad_sqrt_positive(arg: &Expr, var: &SymbolId, root: &Expr) -> bool {
    eval_quad_at_affine_sqrt(arg, var, root)
        .is_some_and(|value| exact_eval::is_provably_positive_const(&value))
}

/// Proves `log_b(a*x^2 + b*x + c) = k` has no real root when `b^2 - 4a(c - b^k) < 0`.
pub(crate) fn single_log_quad_empty(left: &Expr, right: &Expr, var: &SymbolId) -> bool {
    let eq = Expr::rel(RelOp::Eq, left.clone(), right.clone());
    let Some((base, arg, k_expr)) = parse_single_log_eq(&eq) else {
        return false;
    };
    let Some((a, b, c)) = quad_rat(&arg, var) else {
        return false;
    };
    let four = Rat::from_i64(4);
    let Ok(disc_const) = b.checked_mul(&b).and_then(|b2| {
        four.checked_mul(&a)
            .and_then(|fa| fa.checked_mul(&c))
            .and_then(|fac| b2.checked_sub(&fac))
    }) else {
        return false;
    };
    let Ok(four_a) = four.checked_mul(&a) else {
        return false;
    };
    let neg_disc = Expr::add(vec![
        rat_expr(&disc_const.neg_val()),
        Expr::mul(vec![rat_expr(&four_a.neg_val()), Expr::pow(base, k_expr)]),
    ]);
    domain_filter_log_ext::is_interval_positive(&neg_disc)
}

fn eval_quad_at_affine_sqrt(arg: &Expr, var: &SymbolId, root: &Expr) -> Option<Expr> {
    let (a, b, c) = quad_rat(arg, var)?;
    let (p, q, radicand) = affine_sqrt_parts(root, 0)?;
    if !exact_eval::is_provably_positive_const(&radicand) {
        return None;
    }
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let sqrt_coeff = two_a
        .checked_mul(&p)
        .and_then(|v| v.checked_add(&b))
        .and_then(|v| v.checked_mul(&q))
        .ok()?;
    if !sqrt_coeff.is_zero() {
        return None;
    }
    let poly_at_p = a
        .checked_mul(&p)
        .and_then(|ap| ap.checked_mul(&p))
        .and_then(|ap2| b.checked_mul(&p).and_then(|bp| ap2.checked_add(&bp)))
        .and_then(|s| s.checked_add(&c))
        .ok()?;
    let aq2 = a.checked_mul(&q).and_then(|aq| aq.checked_mul(&q)).ok()?;
    Some(Expr::add(vec![
        rat_expr(&poly_at_p),
        Expr::mul(vec![rat_expr(&aq2), radicand]),
    ]))
}

fn parse_single_log_eq(problem: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let (log_side, const_side) = if right.free_symbols().is_empty() {
        (left.as_ref(), right.as_ref())
    } else if left.free_symbols().is_empty() {
        (right.as_ref(), left.as_ref())
    } else {
        return None;
    };
    let (base, arg) = log_parts(log_side)?;
    if !exact_eval::valid_exp_base(&base) {
        return None;
    }
    Some((base, arg, const_side.clone()))
}

fn log_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((Expr::Const(MathConst::E), args[0].clone()))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((Expr::int(10), args[0].clone()))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((args[1].clone(), args[0].clone()))
        }
        _ => None,
    }
}

fn quad_rat(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let poly = eval::polynomial(expr).ok()??;
    let coeffs = rational_eval::univariate(&poly, var)?;
    if coeffs.keys().next_back().copied().unwrap_or(0) != 2 {
        return None;
    }
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (deg, surd) in coeffs {
        if !surd.b().is_zero() {
            return None;
        }
        match deg {
            2 => a = surd.a().clone(),
            1 => b = surd.a().clone(),
            0 => c = surd.a().clone(),
            _ => return None,
        }
    }
    (!a.is_zero()).then_some((a, b, c))
}

fn affine_sqrt_parts(expr: &Expr, depth: usize) -> Option<(Rat, Rat, Expr)> {
    if depth > 16 {
        return None;
    }
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        return Some((Rat::zero(), Rat::one(), args[0].clone()));
    }
    match expr {
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut non_rat = None;
            for item in items {
                if let Some(r) = exact_eval::constant_rational(item) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if non_rat.is_none() {
                    non_rat = Some(item);
                } else {
                    return None;
                }
            }
            let (p, q, d) = affine_sqrt_parts(non_rat?, depth + 1)?;
            Some((coeff.checked_mul(&p).ok()?, coeff.checked_mul(&q).ok()?, d))
        }
        Expr::Add(items) => {
            let (mut p, mut q) = (Rat::zero(), Rat::zero());
            let mut rad: Option<Expr> = None;
            for item in items {
                if let Some(r) = exact_eval::constant_rational(item) {
                    p = p.checked_add(&r).ok()?;
                } else {
                    let (ip, iq, id) = affine_sqrt_parts(item, depth + 1)?;
                    if let Some(existing) = &rad {
                        if !eval::equivalent(existing, &id) {
                            return None;
                        }
                    } else {
                        rad = Some(id);
                    }
                    p = p.checked_add(&ip).ok()?;
                    q = q.checked_add(&iq).ok()?;
                }
            }
            Some((p, q, rad?))
        }
        _ => None,
    }
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
