//! Structural fail-closed claim guards: variable binding and denominator exclusions.

use std::collections::BTreeSet;

use crate::schema::{CertExpr, Claim, Conclusion};
use crate::{Budget, CertError};

pub(crate) fn require_closed_constant_claim(claim: &Claim) -> Result<(), CertError> {
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    if !claim.targets.is_empty() {
        return Err(CertError::InvalidTargetArity);
    }
    Ok(())
}

/// Ensures every denominator containing a variable is explicitly excluded in `domain_restrictions`.
pub(crate) fn check_domain_exclusions(claim: &Claim) -> Result<(), CertError> {
    let mut denoms = Vec::new();
    collect_denominators(&claim.problem, &mut denoms);
    for denom in denoms {
        if expr_has_var(&denom) && !restriction_covers_nonzero(&claim.domain_restrictions, &denom) {
            return Err(CertError::LostDomainExclusion);
        }
    }
    Ok(())
}

fn restriction_covers_nonzero(restrictions: &[CertExpr], denom: &CertExpr) -> bool {
    let zero = CertExpr::Rat {
        value: crate::rat::CertRat::from_int(0),
    };
    restrictions.iter().any(|r| {
        matches!(
            r,
            CertExpr::Neq { lhs, rhs }
                if (lhs.as_ref() == denom && rhs.as_ref() == &zero)
                    || (rhs.as_ref() == denom && lhs.as_ref() == &zero)
        )
    })
}

fn collect_denominators(expr: &CertExpr, out: &mut Vec<CertExpr>) {
    match expr {
        CertExpr::Div { num, den } => {
            out.push(den.as_ref().clone());
            collect_denominators(num, out);
            collect_denominators(den, out);
        }
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right } => {
            collect_denominators(left, out);
            collect_denominators(right, out);
        }
        CertExpr::Pow { base, .. } => collect_denominators(base, out),
        CertExpr::Eq { lhs, rhs }
        | CertExpr::Neq { lhs, rhs }
        | CertExpr::Ineq { lhs, rhs, .. } => {
            collect_denominators(lhs, out);
            collect_denominators(rhs, out);
        }
        CertExpr::System { equations: es } => es.iter().for_each(|e| collect_denominators(e, out)),
        CertExpr::Rat { .. }
        | CertExpr::Var { .. }
        | CertExpr::Matrix { .. }
        | CertExpr::GeoSeries { .. }
        | CertExpr::ComplexArith { .. }
        | CertExpr::Combinatorics { .. }
        | CertExpr::GcdPair { .. }
        | CertExpr::LcmPair { .. }
        | CertExpr::ModInverse { .. }
        | CertExpr::Conic { .. }
        | CertExpr::OdeLinearConst { .. }
        | CertExpr::TaylorPoly { .. }
        | CertExpr::VectorPair { .. }
        | CertExpr::LaplacePoly { .. }
        | CertExpr::MultivarPoly { .. }
        | CertExpr::ImplicitCurve { .. }
        | CertExpr::TrigCircle { .. }
        | CertExpr::OdeSystemConst { .. }
        | CertExpr::FinitePolySum { .. }
        | CertExpr::NonlinearPolySystem { .. }
        | CertExpr::PolyArea { .. }
        | CertExpr::MatrixRowOp { .. }
        | CertExpr::PolyFunction { .. }
        | CertExpr::RationalLimit { .. }
        | CertExpr::PolyEqStep { .. }
        | CertExpr::PolyIneqStep { .. }
        | CertExpr::DomainFilterProblem { .. }
        | CertExpr::InjectiveEval { .. }
        | CertExpr::LinearSysRowOp { .. }
        | CertExpr::PolyPair { .. }
        | CertExpr::TrigCosBound { .. }
        | CertExpr::PolyGcdLcm { .. }
        | CertExpr::SymExpIdentityProblem { .. }
        | CertExpr::SchoolAlgebra { .. }
        | CertExpr::PolyDegProblem { .. }
        | CertExpr::PolyRemProblem { .. } => {}
    }
}

fn expr_has_var(expr: &CertExpr) -> bool {
    match expr {
        CertExpr::Var { .. } | CertExpr::SchoolAlgebra { .. } => true,
        CertExpr::Rat { .. }
        | CertExpr::Matrix { .. }
        | CertExpr::GeoSeries { .. }
        | CertExpr::ComplexArith { .. }
        | CertExpr::Combinatorics { .. }
        | CertExpr::GcdPair { .. }
        | CertExpr::LcmPair { .. }
        | CertExpr::ModInverse { .. }
        | CertExpr::Conic { .. }
        | CertExpr::OdeLinearConst { .. }
        | CertExpr::TaylorPoly { .. }
        | CertExpr::VectorPair { .. }
        | CertExpr::LaplacePoly { .. }
        | CertExpr::MultivarPoly { .. }
        | CertExpr::ImplicitCurve { .. }
        | CertExpr::TrigCircle { .. }
        | CertExpr::OdeSystemConst { .. }
        | CertExpr::FinitePolySum { .. }
        | CertExpr::NonlinearPolySystem { .. }
        | CertExpr::PolyArea { .. }
        | CertExpr::MatrixRowOp { .. }
        | CertExpr::PolyFunction { .. }
        | CertExpr::RationalLimit { .. }
        | CertExpr::PolyEqStep { .. }
        | CertExpr::PolyIneqStep { .. }
        | CertExpr::DomainFilterProblem { .. }
        | CertExpr::InjectiveEval { .. }
        | CertExpr::LinearSysRowOp { .. }
        | CertExpr::PolyPair { .. }
        | CertExpr::TrigCosBound { .. }
        | CertExpr::PolyGcdLcm { .. }
        | CertExpr::SymExpIdentityProblem { .. }
        | CertExpr::PolyDegProblem { .. }
        | CertExpr::PolyRemProblem { .. } => false,
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right } => expr_has_var(left) || expr_has_var(right),
        CertExpr::Pow { base, .. } => expr_has_var(base),
        CertExpr::Div { num, den } => expr_has_var(num) || expr_has_var(den),
        CertExpr::Eq { lhs, rhs }
        | CertExpr::Neq { lhs, rhs }
        | CertExpr::Ineq { lhs, rhs, .. } => expr_has_var(lhs) || expr_has_var(rhs),
        CertExpr::System { equations } => equations.iter().any(expr_has_var),
    }
}

/// Bound the submitted tree before recursive equality, including side conditions.
pub(crate) fn check_claim_structure(
    claim: &Claim,
    expected: &Claim,
    budget: &Budget,
) -> Result<(), CertError> {
    let mut seen = BTreeSet::new();
    let mut inspect = |expr| collect_vars(expr, &mut seen, budget, 0, &mut 0);
    // A family descriptor is a complete problem, never a scalar subexpression.
    if !matches!(claim.problem, CertExpr::SchoolAlgebra { .. }) {
        inspect(&claim.problem)?;
    }
    for expr in claim.domain_restrictions.iter().chain(&claim.assumptions) {
        inspect(expr)?;
    }
    match &claim.conclusion {
        Conclusion::Identity { lhs, rhs } => {
            inspect(lhs)?;
            inspect(rhs)?;
        }
        Conclusion::ParametricLinear { generic_root, .. } => inspect(generic_root)?,
        Conclusion::PolyDivision {
            quotient,
            remainder,
        } => {
            inspect(quotient)?;
            inspect(remainder)?;
        }
        Conclusion::PolyDerivative { derivative, .. } => inspect(derivative)?,
        Conclusion::PolyAntiderivative { antiderivative } => inspect(antiderivative)?,
        _ => {}
    }
    if claim != expected {
        return Err(CertError::ClaimMismatch);
    }
    let mut allowed: BTreeSet<&str> = claim.targets.iter().map(String::as_str).collect();
    if let Conclusion::CaseSplit { branches } = &claim.conclusion {
        for b in branches {
            allowed.insert(b.param.as_str());
        }
    }
    if let Conclusion::ParametricLinear { param, .. } = &claim.conclusion {
        allowed.insert(param.as_str());
    }
    for var in seen {
        if !allowed.contains(var) {
            return Err(CertError::UnboundVariable(var.to_owned()));
        }
    }
    Ok(())
}

fn collect_vars<'a>(
    expr: &'a CertExpr,
    out: &mut BTreeSet<&'a str>,
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<(), CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("expr_depth"));
    }
    if *nodes >= budget.max_nodes {
        return Err(CertError::BudgetExceeded("expr_nodes"));
    }
    *nodes += 1;
    let mut visit = |child| collect_vars(child, out, budget, depth + 1, nodes);
    match expr {
        CertExpr::SchoolAlgebra { .. } => return Err(CertError::UnsupportedOperator),
        CertExpr::Var { name } => {
            out.insert(name.as_str());
        }
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right }
        | CertExpr::Div {
            num: left,
            den: right,
        }
        | CertExpr::Eq {
            lhs: left,
            rhs: right,
        }
        | CertExpr::Neq {
            lhs: left,
            rhs: right,
        }
        | CertExpr::Ineq {
            lhs: left,
            rhs: right,
            ..
        } => {
            visit(left)?;
            visit(right)?;
        }
        CertExpr::Pow { base, .. } => visit(base)?,
        CertExpr::System { equations } => equations.iter().try_for_each(visit)?,
        _ => {}
    }
    Ok(())
}
