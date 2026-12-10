//! Geometric area under a curve: exact zero isolation and magnitude summation.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::factor;
use crate::poly::unipoly::UniPoly;

use super::integrate;
use super::kernels::KernelOutcome;
use super::limits_helpers;

const PI: f64 = std::f64::consts::PI;
const EPS: f64 = 1e-9;
const MAX_TRIG_ROOTS: i64 = 4096;

/// Evaluates a constant expression approximately (bounds and ordering only).
pub(crate) fn approximate(expr: &Expr) -> Option<f64> {
    match expr {
        Expr::Int(value) => value.to_i64().map(|value| value as f64),
        Expr::Rat(value) => rat_f64(value),
        Expr::Const(MathConst::Pi) => Some(PI),
        Expr::Const(MathConst::E) => Some(std::f64::consts::E),
        Expr::Const(MathConst::Infinity) => Some(f64::INFINITY),
        Expr::Add(items) => items
            .iter()
            .try_fold(0.0, |sum, item| approximate(item).map(|value| sum + value)),
        Expr::Mul(items) => items.iter().try_fold(1.0, |product, item| {
            approximate(item).map(|value| product * value)
        }),
        Expr::Pow(base, exponent) => Some(approximate(base)?.powf(approximate(exponent)?)),
        Expr::Func(FuncKind::Sqrt, args) => Some(approximate(args.first()?)?.sqrt()),
        Expr::Func(FuncKind::Abs, args) => Some(approximate(args.first()?)?.abs()),
        Expr::Func(FuncKind::Ln, args) => {
            let value = approximate(args.first()?)?;
            (value > 0.0).then(|| value.ln())
        }
        Expr::Func(FuncKind::Sin, args) => Some(approximate(args.first()?)?.sin()),
        Expr::Func(FuncKind::Cos, args) => Some(approximate(args.first()?)?.cos()),
        Expr::Func(FuncKind::Tan, args) => Some(approximate(args.first()?)?.tan()),
        Expr::Func(FuncKind::Atan, args) => Some(approximate(args.first()?)?.atan()),
        _ => None,
    }
}

fn rat_f64(value: &Rat) -> Option<f64> {
    let numer = value.numer().to_i64()? as f64;
    let denom = value.denom().to_i64()? as f64;
    Some(numer / denom)
}

/// Returns true when `value` lies strictly between `lower` and `upper`.
pub(crate) fn strictly_inside(value: &Expr, lower: &Expr, upper: &Expr) -> bool {
    let (Some(value), Some(first), Some(second)) =
        (approximate(value), approximate(lower), approximate(upper))
    else {
        return false;
    };
    let (low, high) = if first <= second {
        (first, second)
    } else {
        (second, first)
    };
    let tol = EPS * (1.0 + low.abs().max(high.abs()));
    value > low + tol && value < high - tol
}

/// Returns every distinct real root of a univariate polynomial.
///
/// Factors of degree one and two are solved exactly; higher-degree factors
/// that cannot be split exhaustively return `None`. The Sturm count confirms
/// that no real root was missed.
pub(crate) fn polynomial_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|degree| degree == 0) {
        return Some(Vec::new());
    }
    let factorization = factor::factor_unipoly(poly).ok()?;
    let mut roots = Vec::new();
    for factor in &factorization.factors {
        match factor.poly.degree()? {
            1 => {
                let root = factor
                    .poly
                    .coeff(0)
                    .neg_val()
                    .checked_div(&factor.poly.coeff(1))
                    .ok()?;
                roots.push(QuadSurd::from_rat(&root));
            }
            2 => roots.extend(quadratic_roots(&factor.poly)?),
            _ => return None,
        }
    }
    roots.sort_by(|left, right| left.cmp_real(right).unwrap_or(core::cmp::Ordering::Equal));
    roots.dedup_by(|left, right| left.cmp_real(right).ok() == Some(core::cmp::Ordering::Equal));
    (crate::verify::sturm_real_root_count(poly).ok()? == roots.len()).then_some(roots)
}

fn quadratic_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    let discriminant = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
    if discriminant.is_negative() {
        return Some(Vec::new());
    }
    let root = QuadSurd::from_sqrt_rat(&discriminant).ok()?;
    let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
    let minus_b = QuadSurd::from_rat(&Rat::zero().checked_sub(&b).ok()?);
    let first = minus_b.checked_add(&root).ok()?.checked_div(&two_a).ok()?;
    if discriminant.is_zero() {
        return Some(vec![first]);
    }
    let second = minus_b.checked_sub(&root).ok()?.checked_div(&two_a).ok()?;
    Some(vec![first, second])
}

/// Isolates all real zeros of `body` strictly inside `(lower, upper)`.
fn zero_roots(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    if let Ok(Some(poly)) = UniPoly::from_expr(body, var) {
        let Some(roots) = polynomial_roots(&poly) else {
            return Ok(None);
        };
        return Ok(Some(roots_to_exprs(roots, lower, upper)));
    }
    let target = strip_constant_factor(body, var);
    let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = target else {
        return Ok(None);
    };
    let Some(argument) = args.first() else {
        return Ok(None);
    };
    Ok(trig_zeros(*kind, argument, var, lower, upper))
}

fn strip_constant_factor<'a>(expr: &'a Expr, var: &SymbolId) -> &'a Expr {
    if let Expr::Mul(items) = expr {
        let mut var_items = items
            .iter()
            .filter(|item| item.free_symbols().contains(var));
        if let (Some(single), None) = (var_items.next(), var_items.next()) {
            return single;
        }
    }
    expr
}

fn roots_to_exprs(roots: Vec<QuadSurd>, lower: &Expr, upper: &Expr) -> Vec<Expr> {
    roots
        .into_iter()
        .map(|root| root.to_expr())
        .filter(|root| strictly_inside(root, lower, upper))
        .collect()
}

pub(crate) fn trig_zeros(
    kind: FuncKind,
    argument: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    let (slope, intercept) = integrate::linear_slope(argument, var)?;
    if !intercept.is_zero() || slope.is_zero() {
        return None;
    }
    let slope_f = rat_f64(&slope)?;
    let first = approximate(lower)?;
    let second = approximate(upper)?;
    let (low, high) = if first <= second {
        (first, second)
    } else {
        (second, first)
    };
    let (s0, s1) = (low * slope_f / PI, high * slope_f / PI);
    let (lo_s, hi_s) = if s0 <= s1 { (s0, s1) } else { (s1, s0) };
    if !lo_s.is_finite() || !hi_s.is_finite() || (hi_s - lo_s) > MAX_TRIG_ROOTS as f64 {
        return None;
    }
    let start = (lo_s.floor() as i64).checked_sub(2)?;
    let end = (hi_s.ceil() as i64).checked_add(2)?;
    if end.saturating_sub(start) > MAX_TRIG_ROOTS {
        return None;
    }
    let two = Int::from_i64(2);
    let mut roots = Vec::new();
    for n in start..=end {
        let numerator = if kind == FuncKind::Sin {
            Int::from_i64(n)
        } else {
            Int::from_i64(n)
                .checked_mul(&two)
                .ok()?
                .checked_add(&Int::one())
                .ok()?
        };
        let denominator = if kind == FuncKind::Sin {
            Int::one()
        } else {
            Int::from_i64(2)
        };
        let coefficient = Rat::new(numerator, denominator)
            .ok()?
            .checked_div(&slope)
            .ok()?;
        let root = canon(&Expr::mul(vec![
            rat_to_expr(&coefficient),
            Expr::constant(MathConst::Pi),
        ]))
        .ok()?;
        if strictly_inside(&root, lower, upper) {
            roots.push(root);
        }
    }
    roots.sort_by(|left, right| {
        approximate(left)
            .partial_cmp(&approximate(right))
            .unwrap_or(core::cmp::Ordering::Equal)
    });
    Some(roots)
}

/// Evaluates `F(high) - F(low)` and returns its magnitude.
fn piece_magnitude(primitive: &Expr, var: &SymbolId, low: &Expr, high: &Expr) -> Option<Expr> {
    let signed = if let (Ok(Some(poly)), Ok(Some(low)), Ok(Some(high))) = (
        UniPoly::from_expr(primitive, var),
        QuadSurd::try_from_expr(low),
        QuadSurd::try_from_expr(high),
    ) {
        let upper = poly.eval_surd(&high).ok()?;
        let lower = poly.eval_surd(&low).ok()?;
        upper.checked_sub(&lower).ok()?.to_expr()
    } else {
        let upper = canon(&limits_helpers::substitute(primitive, var, high)).ok()?;
        let lower = canon(&limits_helpers::substitute(primitive, var, low)).ok()?;
        let difference = Expr::add(vec![upper, Expr::mul(vec![Expr::int(-1), lower])]);
        canon(&difference).ok()?
    };
    let negative = if let Ok(Some(value)) = QuadSurd::try_from_expr(&signed) {
        value.sign_real().ok()? == core::cmp::Ordering::Less
    } else {
        approximate(&signed)? < 0.0
    };
    if negative {
        canon(&Expr::mul(vec![Expr::int(-1), signed])).ok()
    } else {
        Some(signed)
    }
}

/// Splits the interval at every real zero and sums the piece magnitudes.
pub(crate) fn step(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = current
    else {
        return Ok(None);
    };
    let Some(var) = var.clone().or_else(|| target.cloned()) else {
        return Ok(None);
    };
    if !finite(lower) || !finite(upper) {
        return Ok(None);
    }
    let Some(zeros) = zero_roots(body, &var, lower, upper)? else {
        return Err(Unsupported::OutOfScope("area_zeros_not_isolated"));
    };
    let (primitive, method) = integrate::find_antiderivative(body, &var)?;
    let (start, end) = ordered(lower, upper);
    let mut points = vec![start.clone()];
    points.extend(zeros.clone());
    points.push(end.clone());
    let mut total = Vec::new();
    for window in points.windows(2) {
        let Some(magnitude) = piece_magnitude(&primitive, &var, &window[0], &window[1]) else {
            return Err(Unsupported::OutOfScope("area_zeros_not_isolated"));
        };
        total.push(magnitude);
    }
    let value = canon(&Expr::add(total))?;
    Ok(Some(super::m3_def_area_steps::area_outcome(
        current, &var, body, &primitive, method, &zeros, value,
    )))
}

/// Evaluates `∫_lower^upper (rest(x) + c * |p(x)|) dx` by splitting at real roots of `p`.
pub(crate) fn definite_abs_step(
    current: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((rest_poly, coeff, abs_poly)) = split_abs_poly(body, var)? else {
        return Ok(None);
    };
    let (Ok(Some(lo_s)), Ok(Some(hi_s))) = (
        QuadSurd::try_from_expr(lower),
        QuadSurd::try_from_expr(upper),
    ) else {
        return Ok(None);
    };
    let Some(all_roots) = polynomial_roots(&abs_poly) else {
        return Ok(None);
    };
    let flip = lo_s.cmp_real(&hi_s).ok() == Some(core::cmp::Ordering::Greater);
    let (start, end) = if flip { (hi_s, lo_s) } else { (lo_s, hi_s) };
    let zeros: Vec<QuadSurd> = all_roots
        .into_iter()
        .filter(|r| {
            r.cmp_real(&start).ok() == Some(core::cmp::Ordering::Greater)
                && r.cmp_real(&end).ok() == Some(core::cmp::Ordering::Less)
        })
        .collect();
    let mut points = vec![start];
    points.extend(zeros.iter().cloned());
    points.push(end);
    let (piece_vals, total) = eval_abs_pieces(&points, &rest_poly, &coeff, &abs_poly, flip)?;
    let abs_expr = abs_poly.to_expr(var);
    let abs_prim = poly_antiderivative(&abs_poly)?.to_expr(var);
    let zero_exprs: Vec<Expr> = zeros.into_iter().map(|z| z.to_expr()).collect();
    let value = canon(&total.to_expr())?;
    Ok(Some(super::m3_def_area_steps::definite_abs_outcome(
        current,
        var,
        &abs_expr,
        &abs_prim,
        &zero_exprs,
        piece_vals,
        value,
    )))
}

fn eval_abs_pieces(
    points: &[QuadSurd],
    rest_poly: &UniPoly,
    coeff: &Rat,
    abs_poly: &UniPoly,
    flip: bool,
) -> Result<(Vec<Expr>, QuadSurd), Unsupported> {
    let half = QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(2)).map_err(num)?);
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let mut piece_vals = Vec::new();
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        let mid = pair[0]
            .checked_add(&pair[1])
            .and_then(|s| s.checked_mul(&half))?;
        let sign = if abs_poly.eval_surd(&mid)?.sign_real()? == core::cmp::Ordering::Less {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
        let scale = coeff.checked_mul(&sign).map_err(num)?;
        let piece_poly = rest_poly.checked_add(&abs_poly.checked_scale(&scale)?)?;
        let prim = poly_antiderivative(&piece_poly)?;
        let val = prim
            .eval_surd(&pair[1])?
            .checked_sub(&prim.eval_surd(&pair[0])?)?;
        let signed_val = if flip {
            val.checked_mul(&neg_one)?
        } else {
            val
        };
        total = total.checked_add(&signed_val)?;
        piece_vals.push(canon(&signed_val.to_expr())?);
    }
    Ok((piece_vals, total))
}

fn split_abs_poly(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, Rat, UniPoly)>, Unsupported> {
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut rest_terms = Vec::new();
    let mut found: Option<(Rat, UniPoly)> = None;
    for item in items {
        if let Some((c, inner)) = scaled_abs_term(item) {
            let Some(poly) = UniPoly::from_expr(inner, var)? else {
                return Ok(None);
            };
            if poly.degree().is_none_or(|d| d == 0 || d > 2) {
                return Ok(None);
            }
            match &mut found {
                None => found = Some((c, poly)),
                Some((prev_c, prev_p)) if *prev_p == poly => {
                    *prev_c = prev_c.checked_add(&c).map_err(num)?;
                }
                _ => return Ok(None),
            }
        } else {
            rest_terms.push(item.clone());
        }
    }
    let Some((coeff, abs_poly)) = found else {
        return Ok(None);
    };
    if coeff.is_zero() {
        return Ok(None);
    }
    let rest_poly = if rest_terms.is_empty() {
        UniPoly::zero()
    } else {
        let rest_expr = if rest_terms.len() == 1 {
            rest_terms.remove(0)
        } else {
            Expr::add(rest_terms)
        };
        let Some(p) = UniPoly::from_expr(&rest_expr, var)? else {
            return Ok(None);
        };
        p
    };
    Ok(Some((rest_poly, coeff, abs_poly)))
}

fn scaled_abs_term(expr: &Expr) -> Option<(Rat, &Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr {
        return (args.len() == 1).then(|| (Rat::one(), &args[0]));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut inner = None;
    for item in items {
        if let Some(r) = crate::canon::eval::as_rat(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Abs, args) = item
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(&args[0]);
        } else {
            return None;
        }
    }
    Some((coeff, inner?))
}

fn poly_antiderivative(poly: &UniPoly) -> Result<UniPoly, Unsupported> {
    let Some(deg) = poly.degree() else {
        return Ok(UniPoly::zero());
    };
    let mut coeffs = vec![Rat::zero(); deg + 2];
    for (k, slot) in coeffs.iter_mut().enumerate().skip(1) {
        let c = poly.coeff(k - 1);
        if !c.is_zero() {
            let denom = Rat::from_i64(i64::try_from(k).unwrap_or(1));
            *slot = c.checked_div(&denom).map_err(num)?;
        }
    }
    UniPoly::from_coeffs(coeffs)
}

fn num(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}

fn finite(expr: &Expr) -> bool {
    !expr.is_pos_infinity() && !expr.is_neg_infinity()
}

fn ordered<'a>(left: &'a Expr, right: &'a Expr) -> (&'a Expr, &'a Expr) {
    match (approximate(left), approximate(right)) {
        (Some(a), Some(b)) if a > b => (right, left),
        _ => (left, right),
    }
}
