//! 2-variable bilinear / hyperbolic integer equation divisor enumeration
//! (`y * (a*x + b) = P(x)`) for `sys_v43_int_box`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, RelOp, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::constrained::{IntSpec, satisfies_int_spec};
use super::eval::tuple_satisfies_all;
use super::helpers::{Tuple, build_tuple_solution, diff_expr};

/// Solves 2-variable integer systems containing an equation linear in one variable
/// `y * (a*x + b) = P(x)` (deg `P <= 2`) with nonzero remainder via exact divisor search.
pub(super) fn solve_2d_bilinear_divisors(
    input: &Expr,
    rels: &[Expr],
    specs: &[IntSpec],
    vars: &[SymbolId],
    domain: &Domain,
) -> Result<Option<Solution>, Unsupported> {
    let Some(Expr::Rel(RelOp::Eq, l, r)) = rels
        .iter()
        .find(|r| matches!(r, Expr::Rel(RelOp::Eq, _, _)))
    else {
        return Ok(None);
    };
    let Some(poly) = MultiPoly::from_expr(&diff_expr(l, r))? else {
        return Ok(None);
    };
    for (x, y) in [(&vars[0], &vars[1]), (&vars[1], &vars[0])] {
        if let Some(out) = try_bilinear_for_pair(&poly, rels, specs, x, y, domain)? {
            return Ok(Some(build_tuple_solution(
                input,
                vars.to_vec(),
                out,
                domain.clone(),
                "sys_v43_int_box",
                vec![Expr::Symbol(x.clone())],
                None,
            )));
        }
    }
    Ok(None)
}

fn try_bilinear_for_pair(
    poly: &MultiPoly,
    rels: &[Expr],
    specs: &[IntSpec],
    x: &SymbolId,
    y: &SymbolId,
    domain: &Domain,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let coeffs = poly.coeffs_in(y);
    if coeffs.keys().any(|&d| d > 1) {
        return Ok(None);
    }
    let (Some(dp), Some(np)) = (coeffs.get(&1), coeffs.get(&0)) else {
        return Ok(None);
    };
    let Some(d_uni) = UniPoly::from_expr(&dp.to_expr(), x)?.filter(|p| p.degree() == Some(1))
    else {
        return Ok(None);
    };
    let Some(n_uni) = UniPoly::from_expr(&np.to_expr(), x)?
        .filter(|p| p.degree().is_some_and(|deg| deg <= 2))
        .map(|p| p.checked_neg())
        .transpose()?
    else {
        return Ok(None);
    };
    let (_, rem) = n_uni.checked_div_rem(&d_uni)?;
    let Some((a1, b0, scaled_rem)) = extract_divisor_target(&d_uni, &rem) else {
        return Ok(None);
    };
    let mut out = Vec::new();
    for div in signed_divisors(scaled_rem) {
        if (div - b0) % a1 != 0 {
            continue;
        }
        let xi = (div - b0) / a1;
        let Some(yi) = eval_int_quot(&n_uni, &d_uni, xi) else {
            continue;
        };
        let t = BTreeMap::from([(x.clone(), Expr::int(xi)), (y.clone(), Expr::int(yi))]);
        if specs
            .iter()
            .all(|s| t.get(&s.var).is_some_and(|v| satisfies_int_spec(v, s)))
            && tuple_satisfies_all(rels, &t, domain)
        {
            out.push(t);
        }
    }
    Ok(Some(out))
}

fn extract_divisor_target(d_uni: &UniPoly, rem: &UniPoly) -> Option<(i64, i64, i64)> {
    if rem.degree() != Some(0) || rem.coeff(0).is_zero() {
        return None;
    }
    if !d_uni.coeff(1).is_integer() || !d_uni.coeff(0).is_integer() {
        return None;
    }
    let (a1, b0) = (
        d_uni.coeff(1).numer().to_i64()?,
        d_uni.coeff(0).numer().to_i64()?,
    );
    let scaled = rem
        .coeff(0)
        .checked_mul(&Rat::from_i64(a1.checked_mul(a1)?))
        .ok()?;
    let k = scaled
        .is_integer()
        .then(|| scaled.numer().to_i64())
        .flatten()?;
    (k != 0 && k.abs() <= 50_000).then_some((a1, b0, k))
}

fn eval_int_quot(n_uni: &UniPoly, d_uni: &UniPoly, xi: i64) -> Option<i64> {
    let x_rat = Rat::from_i64(xi);
    let den = d_uni.eval_rat(&x_rat).ok()?;
    if den.is_zero() {
        return None;
    }
    let yv = n_uni.eval_rat(&x_rat).ok()?.checked_div(&den).ok()?;
    yv.is_integer().then(|| yv.numer().to_i64()).flatten()
}

fn signed_divisors(n: i64) -> Vec<i64> {
    let m = n.abs();
    let (mut out, mut d) = (Vec::new(), 1i64);
    while d * d <= m {
        if m % d == 0 {
            out.push(d);
            out.push(-d);
            if d * d != m {
                out.push(m / d);
                out.push(-(m / d));
            }
        }
        d += 1;
    }
    out.sort();
    out
}
