//! Family C0: Exact polynomial divisibility remainder solver
//! `divides(c*v + d, P(v, k))`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, MethodId, Opts, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build_root_sol;
use super::common::{dedup_exprs, func_args, solve_quad_rat};

/// Solves `divides(c*v + d, P(v, k))` by evaluating the polynomial remainder
/// `P(-d/c, k) = 0` for the parameter `k`.
pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some([divisor, dividend]) = func_args(input, "divides", 2) else {
        return Ok(None);
    };
    let Some((v, root_v)) = parse_linear_divisor(divisor)? else {
        return Ok(None);
    };
    let mut rem_syms = dividend.free_symbols();
    rem_syms.remove(&v);
    if rem_syms.len() != 1 {
        return Ok(None);
    }
    let Some(k) = rem_syms.into_iter().next() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &k) {
        return Ok(None);
    }
    let Some(mp) = MultiPoly::from_expr(dividend)? else {
        return Ok(None);
    };
    let rem_mp = mp.substitute_var(&v, &MultiPoly::constant(root_v))?;
    if rem_mp.is_zero() {
        return Ok(None);
    }
    let Some(q) = UniPoly::from_expr(&rem_mp.to_expr(), &k)? else {
        return Ok(None);
    };
    let Some(roots) = solve_remainder_poly(&q)? else {
        return Ok(None);
    };
    Ok(build_root_sol(
        input,
        k,
        roots,
        "poly_rem_eval",
        MethodId::PolyStandard,
    ))
}

fn parse_linear_divisor(divisor: &Expr) -> Result<Option<(SymbolId, Rat)>, Unsupported> {
    let div_syms = divisor.free_symbols();
    if div_syms.len() != 1 {
        return Ok(None);
    }
    let Some(v) = div_syms.into_iter().next() else {
        return Ok(None);
    };
    let Some(lin) = UniPoly::from_expr(divisor, &v)? else {
        return Ok(None);
    };
    if lin.is_zero() || lin.degree() != Some(1) {
        return Ok(None);
    }
    let c = lin.coeff(1);
    if c.is_zero() {
        return Ok(None);
    }
    let Ok(root_v) = lin.coeff(0).neg_val().checked_div(&c) else {
        return Ok(None);
    };
    Ok(Some((v, root_v)))
}

fn solve_remainder_poly(q: &UniPoly) -> Result<Option<Vec<Expr>>, Unsupported> {
    if q.is_zero() {
        return Ok(None);
    }
    match q.degree() {
        Some(0) => Ok(Some(Vec::new())),
        Some(1) => Ok(solve_quad_rat(&Rat::zero(), &q.coeff(1), &q.coeff(0))),
        Some(2) => Ok(solve_quad_rat(&q.coeff(2), &q.coeff(1), &q.coeff(0))),
        Some(_) => {
            let ext = super::super::alg_eq::real_roots(q)?;
            if ext.unresolved_real {
                return Ok(None);
            }
            Ok(Some(dedup_exprs(
                ext.roots.into_iter().map(|(e, _)| e).collect(),
            )))
        }
        None => Ok(None),
    }
}
