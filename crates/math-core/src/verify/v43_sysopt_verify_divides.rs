//! Independent TCB verifier for Family C0: `divides(c*v + d, P(v, k))`.
#![forbid(unsafe_code)]

use crate::ast::{Answer, BaseSet, Completeness, Expr, Step, StepKind, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::sturm;
use super::common::{v_func_args, v_verify_unipoly_roots};

fn extract_divides_rem(problem: &Expr) -> Option<(SymbolId, UniPoly)> {
    let [divisor, dividend] = v_func_args(problem, "divides", 2)? else {
        return None;
    };
    let div_syms = divisor.free_symbols();
    if div_syms.len() != 1 {
        return None;
    }
    let v = div_syms.into_iter().next()?;
    let lin = UniPoly::from_expr(divisor, &v).ok()??;
    if lin.is_zero() || lin.degree() != Some(1) {
        return None;
    }
    let c = lin.coeff(1);
    let d = lin.coeff(0);
    if c.is_zero() {
        return None;
    }
    let root_v = d.neg_val().checked_div(&c).ok()?;
    let mut rem_syms = dividend.free_symbols();
    rem_syms.remove(&v);
    if rem_syms.len() != 1 {
        return None;
    }
    let k = rem_syms.into_iter().next()?;
    let mp = MultiPoly::from_expr(dividend).ok()??;
    let rem_mp = mp.substitute_var(&v, &MultiPoly::constant(root_v)).ok()?;
    if rem_mp.is_zero() {
        return None;
    }
    let q = UniPoly::from_expr(&rem_mp.to_expr(), &k).ok()??;
    if q.is_zero() {
        return None;
    }
    Some((k, q))
}

/// Independently verifies `Answer::RootSet` for `divides(c*v + d, P(v, k))`.
pub(super) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != *ctx.original_problem
    {
        return false;
    }
    let Some((k, q)) = extract_divides_rem(ctx.original_problem) else {
        return false;
    };
    if ctx.target_vars != [k.clone()] {
        return false;
    }
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if roots.is_empty() || roots.iter().any(|r| r.multiplicity != 1) {
        return false;
    }
    let exprs: Vec<Expr> = roots.iter().map(|r| r.expr.clone()).collect();
    v_verify_unipoly_roots(&q, &k, &exprs)
}

/// Independently verifies `Answer::NoSolution` for `divides(c*v + d, P(v, k))`.
pub(super) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != *ctx.original_problem
    {
        return false;
    }
    let Some((k, q)) = extract_divides_rem(ctx.original_problem) else {
        return false;
    };
    if ctx.target_vars != [k] {
        return false;
    }
    if !matches!(
        ctx.answer,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real
        })
    ) {
        return false;
    }
    q.degree() == Some(0) || matches!(sturm::real_root_count(&q), Ok(0))
}
