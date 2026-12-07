//! Derivative and limit intermediate shapes for M3 depth.
//!
//! Each constructor returns the textbook rewrite (rule expansion,
//! substitution, L'Hopital derivatives) before canonical simplification.
//! Callers store these in step `args`; verification still checks the final
//! `after` against the same existing obligation.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Confidence, Constraint, Domain, Expr, MethodId, RuleId, Step, SubProof, SubProofRole,
    SymbolId,
};

use super::deriv_rules;
use super::kernels::KernelStep;
use super::limits_helpers;
use super::taylor_series;

/// Raw sum/product/quotient/chain-rule expansion before canonicalization.
pub(crate) fn deriv_rule_shape(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let (raw, _) = deriv_rules::differentiate(body, var).ok()?;
    Some(raw)
}

/// Direct substitution `body[x := point]` without canonicalization.
pub(crate) fn limit_substitution(body: &Expr, var: &SymbolId, point: &Expr) -> Expr {
    limits_helpers::substitute(body, var, point)
}

/// Numerator/denominator derivatives for one L'Hopital round.
pub(crate) fn lhopital_pair(body: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let (numer, denom) = taylor_series::fraction(body);
    let (top, _) = deriv_rules::differentiate(&numer, var).ok()?;
    let (bottom, _) = deriv_rules::differentiate(&denom, var).ok()?;
    let top = crate::canon::canon(&top).ok()?;
    let bottom = crate::canon::canon(&bottom).ok()?;
    Some((top, bottom))
}

/// Textbook intermediates for one limit method: substitution always present,
/// plus the L'Hopital derivative pair for the L'Hopital method.
pub(crate) fn limit_shapes(method: &str, body: &Expr, var: &SymbolId, point: &Expr) -> Vec<Expr> {
    let mut shapes = vec![limit_substitution(body, var, point)];
    if method == "limit_lhopital"
        && let Some((top, bottom)) = lhopital_pair(body, var)
    {
        if !shapes.contains(&top) {
            shapes.push(top);
        }
        if !shapes.contains(&bottom) {
            shapes.push(bottom);
        }
    }
    shapes
}

/// Builds the first-order sub-proof backing one higher-order reduction.
pub(crate) fn derivative_subproof(
    prev: &Expr,
    var: &SymbolId,
    chain: &[KernelStep],
    guards: &[Constraint],
    next: &Expr,
) -> SubProof {
    let problem = Expr::deriv(prev.clone(), Some(var.clone()), 1);
    let fallback = if chain.len() > 1 {
        "deriv_product_quotient_chain"
    } else {
        "deriv_basic"
    };
    let mut domain = Domain::real();
    for guard in guards {
        domain.insert(guard.clone());
    }
    SubProof {
        role: SubProofRole::HigherOrderDeriv,
        problem: problem.clone(),
        method: MethodId::DerivStandard,
        target_vars: vec![var.clone()],
        domain,
        steps: materialize(problem, chain, fallback),
        answer: Answer::Expr(next.clone()),
        confidence: Confidence::Proved,
    }
}

fn materialize(problem: Expr, chain: &[KernelStep], fallback: &'static str) -> Vec<Step> {
    let mut steps = Vec::with_capacity(chain.len());
    let mut before = problem;
    for spec in chain {
        let step = Step {
            rule: RuleId::new(spec.rule.unwrap_or(fallback)),
            before: before.clone(),
            after: spec.after.clone(),
            obligation: spec.obligation.clone(),
            confidence: Confidence::Proved,
            args: spec.args.clone(),
            kind: spec.kind,
            detail: spec.detail.clone(),
            substeps: Vec::new(),
        };
        before = spec.after.clone();
        steps.push(step);
    }
    steps
}
