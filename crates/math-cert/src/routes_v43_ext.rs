//! Extended route dispatchers for the 9 `v4.3.0` proof-carrying certificate routes
//! (`Wave T2`..`Wave T5`): `LogExpSubstQ`, `AbsPiecewiseQ`, `TrigIntervalQ`,
//! `OptExtremumQ`, `PlanarAreaQ`, `DiophantineBoxQ`, `CondSumQ`, `RealCompareQ`,
//! and `ParamQuantifierQ`.

use crate::guards::require_closed_constant_claim;
use crate::schema::{BaseSet, CertExpr, Claim, Completeness, Conclusion, Witness};
use crate::v43_alg_q::{check_abs_piecewise_q, check_log_exp_subst_q};
use crate::v43_dioph_sum_q::{check_cond_sum_q, check_diophantine_box_q};
use crate::v43_opt_area_q::{check_opt_extremum_q, check_planar_area_q};
use crate::v43_param_q::check_param_quantifier_q;
use crate::v43_real_cmp_q::check_real_compare_q;
use crate::v43_trig_q::check_trig_interval_q;
use crate::{Budget, CertError, Verdict};

fn require_closed_rat_or_real(claim: &Claim) -> Result<(), CertError> {
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)
}

pub(crate) fn dispatch_v43_ext_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Option<Result<Verdict, CertError>> {
    match (&claim.conclusion, witness) {
        (Conclusion::LogExpSubstResult { .. }, Witness::LogExpSubstQ { .. }) => {
            Some(verify_log_exp_subst_route(claim, witness, budget))
        }
        (Conclusion::AbsPiecewiseResult { .. }, Witness::AbsPiecewiseQ { .. }) => {
            Some(verify_abs_piecewise_route(claim, witness, budget))
        }
        (Conclusion::TrigIntervalResult { .. }, Witness::TrigIntervalQ { .. }) => {
            Some(verify_trig_interval_route(claim, witness, budget))
        }
        (Conclusion::OptExtremumValue { .. }, Witness::OptExtremumQ { .. }) => {
            Some(verify_opt_extremum_route(claim, witness, budget))
        }
        (Conclusion::PlanarAreaValue { .. }, Witness::PlanarAreaQ { .. }) => {
            Some(verify_planar_area_route(claim, witness, budget))
        }
        (Conclusion::DiophantineBoxResult { .. }, Witness::DiophantineBoxQ { .. }) => {
            Some(verify_diophantine_box_route(claim, witness, budget))
        }
        (Conclusion::CondSumValue { .. }, Witness::CondSumQ { .. }) => {
            Some(verify_cond_sum_route(claim, witness, budget))
        }
        (Conclusion::RealCompareResult { .. }, Witness::RealCompareQ { .. }) => {
            Some(verify_real_compare_route(claim, witness, budget))
        }
        (Conclusion::ParamQuantifierResult { .. }, Witness::ParamQuantifierQ { .. }) => {
            Some(verify_param_quantifier_route(claim, witness, budget))
        }
        _ => None,
    }
}

fn verify_log_exp_subst_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::LogExpSubstResult { kept_u, rejected_u }, Witness::LogExpSubstQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_rat_or_real(claim)?;
    let CertExpr::LogExpSubst { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_log_exp_subst_q(spec, kept_u, rejected_u, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_abs_piecewise_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::AbsPiecewiseResult { intervals }, Witness::AbsPiecewiseQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_rat_or_real(claim)?;
    let CertExpr::AbsPiecewise { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_abs_piecewise_q(spec, intervals, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_trig_interval_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::TrigIntervalResult { points }, Witness::TrigIntervalQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_rat_or_real(claim)?;
    let CertExpr::TrigInterval { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    let is_complete = claim.completeness == Completeness::Complete;
    check_trig_interval_q(spec, points, witness, is_complete, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_opt_extremum_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::OptExtremumValue { value, attainer }, Witness::OptExtremumQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_rat_or_real(claim)?;
    let CertExpr::OptExtremum { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_opt_extremum_q(spec, value, attainer, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_planar_area_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::PlanarAreaValue { area }, Witness::PlanarAreaQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_rat_or_real(claim)?;
    let CertExpr::PlanarArea { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_planar_area_q(spec, area, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_diophantine_box_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::DiophantineBoxResult { solutions }, Witness::DiophantineBoxQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if claim.base_set != BaseSet::Integers {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::DiophantineBox { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_diophantine_box_q(spec, solutions, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_cond_sum_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::CondSumValue { total, match_count }, Witness::CondSumQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Integers | BaseSet::Rationals | BaseSet::Reals
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::CondSum { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_cond_sum_q(spec, total, *match_count, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_real_compare_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::RealCompareResult { order }, Witness::RealCompareQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    require_closed_rat_or_real(claim)?;
    let CertExpr::RealCompare { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_real_compare_q(spec, *order, witness, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_param_quantifier_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::ParamQuantifierResult { intervals }, Witness::ParamQuantifierQ { witness }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if claim.base_set != BaseSet::Reals {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::ParamQuantifier { spec } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_param_quantifier_q(spec, intervals, witness, budget)?;
    Ok(Verdict::Accepted)
}
