//! Structural fail-closed claim guards: variable binding and denominator exclusions.

use std::collections::BTreeSet;

use crate::CertError;
use crate::schema::{CertExpr, Claim, Conclusion};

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
        CertExpr::System { equations } => {
            for eq in equations {
                collect_denominators(eq, out);
            }
        }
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
        | CertExpr::SymExpIdentityProblem { .. } => {}
    }
}

fn expr_has_var(expr: &CertExpr) -> bool {
    match expr {
        CertExpr::Var { .. } => true,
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
        | CertExpr::SymExpIdentityProblem { .. } => false,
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

/// Ensures every symbol occurring in the problem or conclusion is bound by `targets` or parameters.
pub(crate) fn check_bound_variables(claim: &Claim) -> Result<(), CertError> {
    let mut allowed: BTreeSet<&str> = claim.targets.iter().map(String::as_str).collect();
    if let Conclusion::CaseSplit { branches } = &claim.conclusion {
        for b in branches {
            allowed.insert(b.param.as_str());
        }
    }
    if let Conclusion::ParametricLinear { param, .. } = &claim.conclusion {
        allowed.insert(param.as_str());
    }
    let mut seen = BTreeSet::new();
    collect_vars(&claim.problem, &mut seen);
    for restriction in &claim.domain_restrictions {
        collect_vars(restriction, &mut seen);
    }
    match &claim.conclusion {
        Conclusion::Identity { lhs, rhs } => {
            collect_vars(lhs, &mut seen);
            collect_vars(rhs, &mut seen);
        }
        Conclusion::ParametricLinear { generic_root, .. } => {
            collect_vars(generic_root, &mut seen);
        }
        Conclusion::PolyDivision {
            quotient,
            remainder,
        } => {
            collect_vars(quotient, &mut seen);
            collect_vars(remainder, &mut seen);
        }
        Conclusion::PolyDerivative { derivative, .. } => {
            collect_vars(derivative, &mut seen);
        }
        Conclusion::PolyAntiderivative { antiderivative } => {
            collect_vars(antiderivative, &mut seen);
        }
        _ => {}
    }
    for var in seen {
        if !allowed.contains(var) {
            return Err(CertError::UnboundVariable(var.to_owned()));
        }
    }
    Ok(())
}

fn collect_vars<'a>(expr: &'a CertExpr, out: &mut BTreeSet<&'a str>) {
    match expr {
        CertExpr::Var { name } => {
            out.insert(name.as_str());
        }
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
        | CertExpr::SymExpIdentityProblem { .. } => {}
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right } => {
            collect_vars(left, out);
            collect_vars(right, out);
        }
        CertExpr::Pow { base, .. } => collect_vars(base, out),
        CertExpr::Div { num, den } => {
            collect_vars(num, out);
            collect_vars(den, out);
        }
        CertExpr::Eq { lhs, rhs }
        | CertExpr::Neq { lhs, rhs }
        | CertExpr::Ineq { lhs, rhs, .. } => {
            collect_vars(lhs, out);
            collect_vars(rhs, out);
        }
        CertExpr::System { equations } => {
            for eq in equations {
                collect_vars(eq, out);
            }
        }
    }
}
