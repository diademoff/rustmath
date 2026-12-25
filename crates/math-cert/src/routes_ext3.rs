//! Extended route dispatchers (Routes #31-#44) completing 46/46 `Obligation` family coverage.

use crate::schema::{BaseSet, CertExpr, Claim, Completeness, Conclusion, Witness};
use crate::step_alg_q::{
    check_domain_filter_q, check_eq_step_q, check_ineq_step_q, check_injective_step_q,
    check_linear_sys_step_q, check_poly_outcome_q,
};
use crate::step_calc_q::{
    check_deriv_step_q, check_ftc_bar_q, check_ibp_step_q, check_ode_step_q, check_usubst_step_q,
};
use crate::step_ext_q::{
    check_implication_step_q, check_limit_lhopital_step_q, check_subst_roots_q,
    check_trig_cos_eq_q, check_trig_cos_ge_q,
};
use crate::{Budget, CertError, Verdict};

fn require_closed_reals(claim: &Claim) -> Result<(), CertError> {
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    crate::guards::require_closed_constant_claim(claim)
}

pub(crate) fn dispatch_ext3_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Option<Result<Verdict, CertError>> {
    match (&claim.conclusion, witness) {
        (Conclusion::EqStepResult { .. }, Witness::EqStepQ { .. }) => {
            Some(verify_eq_step_route(claim, witness, budget))
        }
        (Conclusion::IneqStepResult { .. }, Witness::IneqStepQ { .. }) => {
            Some(verify_ineq_step_route(claim, witness, budget))
        }
        (Conclusion::DomainFilterResult { .. }, Witness::DomainFilterQ { .. }) => {
            Some(verify_domain_filter_route(claim, witness, budget))
        }
        (Conclusion::PolyOutcome { .. }, Witness::PolyOutcomeQ { .. }) => {
            Some(verify_poly_outcome_route(claim, witness, budget))
        }
        (Conclusion::InjectivePair { .. }, Witness::InjectiveStepQ { .. }) => {
            Some(verify_injective_route(claim, witness, budget))
        }
        (Conclusion::LinearSysTransformed { .. }, Witness::LinearSysStepQ { .. }) => {
            Some(verify_linear_sys_step_route(claim, witness, budget))
        }
        (Conclusion::DerivStepResult { .. }, Witness::DerivStepQ { .. }) => {
            Some(verify_deriv_step_route(claim, witness, budget))
        }
        (Conclusion::IbpStepResult { .. }, Witness::IntegralIbpQ { .. }) => {
            Some(verify_ibp_route(claim, witness, budget))
        }
        (Conclusion::USubstResult { .. }, Witness::IntegralUSubstQ { .. }) => {
            Some(verify_usubst_route(claim, witness, budget))
        }
        (Conclusion::FtcBarResult { .. }, Witness::FtcBarQ { .. }) => {
            Some(verify_ftc_bar_route(claim, witness, budget))
        }
        (Conclusion::OdeStepVerified, Witness::OdeStepQ { .. }) => {
            Some(verify_ode_step_route(claim, witness, budget))
        }
        (Conclusion::ImplicationResult { .. }, Witness::ImplicationStepQ { .. }) => {
            Some(verify_implication_route(claim, witness, budget))
        }
        (Conclusion::TrigCosEqResult { .. }, Witness::TrigCosEqQ { .. }) => {
            Some(verify_trig_cos_eq_route(claim, witness, budget))
        }
        (Conclusion::TrigCosGeResult { .. }, Witness::TrigCosGeQ { .. }) => {
            Some(verify_trig_cos_ge_route(claim, witness, budget))
        }
        (Conclusion::LimitLhopitalValue { .. }, Witness::LimitStepQ { .. }) => {
            Some(verify_limit_step_route(claim, witness, budget))
        }
        (Conclusion::SubstRootsVerified { .. }, Witness::SubstCheckQ { .. }) => {
            Some(verify_subst_check_route(claim, witness, budget))
        }
        _ => crate::routes_v43::dispatch_v43_route(claim, witness, budget),
    }
}

fn verify_eq_step_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::EqStepResult {
            lhs_after,
            rhs_after,
        },
        Witness::EqStepQ { op_spec },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyEqStep { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_eq_step_q(op_spec, lhs, rhs, lhs_after, rhs_after, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_ineq_step_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::IneqStepResult {
            rel_after,
            lhs_after,
            rhs_after,
        },
        Witness::IneqStepQ { op_spec },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyIneqStep { rel, lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_ineq_step_q(
        op_spec, *rel, lhs, rhs, *rel_after, lhs_after, rhs_after, budget,
    )?;
    Ok(Verdict::Accepted)
}

fn verify_domain_filter_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::DomainFilterResult { kept, discarded },
        Witness::DomainFilterQ {
            kept: w_kept,
            discarded: w_disc,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::DomainFilterProblem { guards, candidates } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if kept != w_kept || discarded != w_disc {
        return Err(CertError::ConclusionMismatch);
    }
    check_domain_filter_q(guards, candidates, kept, discarded, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_poly_outcome_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::PolyOutcome { outcome: kind }, Witness::PolyOutcomeQ { kind: w_kind }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyEqStep { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if kind != w_kind {
        return Err(CertError::ConclusionMismatch);
    }
    check_poly_outcome_q(lhs, rhs, *kind, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_injective_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::InjectivePair { f_lhs, f_rhs }, Witness::InjectiveStepQ { map_spec }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::InjectiveEval { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_injective_step_q(map_spec, lhs, rhs, f_lhs, f_rhs, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_linear_sys_step_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::LinearSysTransformed { a_after, b_after },
        Witness::LinearSysStepQ {
            a_after: wa,
            b_after: wb,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::LinearSysRowOp {
        a_before,
        b_before,
        op_spec,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if a_after != wa || b_after != wb {
        return Err(CertError::ConclusionMismatch);
    }
    check_linear_sys_step_q(op_spec, a_before, b_before, a_after, b_after, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_deriv_step_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::DerivStepResult { derivative }, Witness::DerivStepQ { kind }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyPair { f, g } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_deriv_step_q(*kind, f, g, derivative, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_ibp_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::IbpStepResult { remainder }, Witness::IntegralIbpQ { v }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyPair { f: u, g: dv } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_ibp_step_q(u, dv, v, remainder, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_usubst_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::USubstResult { antideriv }, Witness::IntegralUSubstQ { outer_f, inner_g }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyFunction { poly: integrand } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_usubst_step_q(outer_f, inner_g, integrand, antideriv, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_ftc_bar_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::FtcBarResult { fa, fb, total }, Witness::FtcBarQ { antideriv }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyArea { poly, lower, upper } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_ftc_bar_q(poly, antideriv, lower, upper, fa, fb, total, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_ode_step_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::OdeStepVerified, Witness::OdeStepQ { mu, y }) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyPair { f: p, g: q } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_ode_step_q(p, q, mu, y, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_implication_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if claim.completeness != Completeness::SoundOnly {
        return Err(CertError::CompletenessUnproved);
    }
    let (
        Conclusion::ImplicationResult {
            lhs_after,
            rhs_after,
        },
        Witness::ImplicationStepQ { op_spec },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyEqStep { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_implication_step_q(op_spec, lhs, rhs, lhs_after, rhs_after, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_trig_cos_eq_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::TrigCosEqResult { point }, Witness::TrigCosEqQ { point: w_point }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::TrigCosBound { target } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if point != w_point {
        return Err(CertError::ConclusionMismatch);
    }
    if point.is_some() && claim.completeness != Completeness::SoundOnly {
        return Err(CertError::CompletenessUnproved);
    }
    let pt_ref = point.as_ref().map(|(c, s)| (c, s));
    check_trig_cos_eq_q(target, pt_ref, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_trig_cos_ge_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::TrigCosGeResult {
            always_holds,
            point,
        },
        Witness::TrigCosGeQ { point: w_point },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::TrigCosBound { target: bound } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if point != w_point {
        return Err(CertError::ConclusionMismatch);
    }
    if point.is_some() && claim.completeness != Completeness::SoundOnly {
        return Err(CertError::CompletenessUnproved);
    }
    let pt_ref = point.as_ref().map(|(c, s)| (c, s));
    check_trig_cos_ge_q(bound, *always_holds, pt_ref, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_limit_step_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::LimitLhopitalValue { value }, Witness::LimitStepQ { q, r }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::RationalLimit {
        num,
        den,
        target: crate::schema_types::RatLimitTarget::Finite { x0 },
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_limit_lhopital_step_q(num, den, q, r, x0, value, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_subst_check_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if claim.completeness != Completeness::SoundOnly {
        return Err(CertError::CompletenessUnproved);
    }
    let (Conclusion::SubstRootsVerified { roots }, Witness::SubstCheckQ { roots: w_roots }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_reals(claim)?;
    let CertExpr::PolyEqStep { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if roots != w_roots {
        return Err(CertError::ConclusionMismatch);
    }
    check_subst_roots_q(lhs, rhs, roots, budget)?;
    Ok(Verdict::Accepted)
}
