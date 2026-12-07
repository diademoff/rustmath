//! Compositional M3 obligation selectors for the rubric evaluator.

use math_core::ast::{IntegralSubst, LimitStepKind, Obligation, OdeStepKind};

use crate::eval_schema::ObligationSelector;

/// Matches the v1.6 M3 selectors, returning `None` for other selectors.
pub(crate) fn obligation_match(
    obligation: &Obligation,
    selector: ObligationSelector,
) -> Option<bool> {
    Some(match selector {
        ObligationSelector::TrigIdentity => matches!(obligation, Obligation::TrigIdentity),
        ObligationSelector::DerivStep => matches!(obligation, Obligation::DerivStep),
        ObligationSelector::FtcEvalBar => matches!(obligation, Obligation::FtcEvalBar),
        ObligationSelector::AntiderivativeBackSubst => {
            matches!(obligation, Obligation::AntiderivativeBackSubst { .. })
        }
        ObligationSelector::IntegralStep => matches!(obligation, Obligation::IntegralStep { .. }),
        ObligationSelector::IntegralStepForward => matches!(
            obligation,
            Obligation::IntegralStep {
                subst: Some(IntegralSubst::Forward { .. })
            }
        ),
        ObligationSelector::IntegralStepBackward => matches!(
            obligation,
            Obligation::IntegralStep {
                subst: Some(IntegralSubst::Backward { .. })
            }
        ),
        ObligationSelector::LimitStepAlgebraic => limit_step(obligation, &LimitStepKind::Algebraic),
        ObligationSelector::LimitStepLhopital => limit_step(obligation, &LimitStepKind::LHopital),
        ObligationSelector::LimitStepSubst => {
            matches!(
                obligation,
                Obligation::LimitStep {
                    kind: LimitStepKind::Subst { .. }
                }
            )
        }
        ObligationSelector::LimitStepExpLogLift => {
            limit_step(obligation, &LimitStepKind::ExpLogLift)
        }
        ObligationSelector::SumStep => matches!(obligation, Obligation::SumStep),
        _ => return ode_step_match(obligation, selector),
    })
}

fn limit_step(obligation: &Obligation, expected: &LimitStepKind) -> bool {
    matches!(obligation, Obligation::LimitStep { kind } if kind == expected)
}

fn ode_step_match(obligation: &Obligation, selector: ObligationSelector) -> Option<bool> {
    let Obligation::OdeStep { kind, .. } = obligation else {
        return None;
    };
    Some(match selector {
        ObligationSelector::OdeStepAlgebraic => matches!(kind, OdeStepKind::Algebraic { .. }),
        ObligationSelector::OdeStepIntegratingFactor => {
            matches!(kind, OdeStepKind::IntegratingFactor { .. })
        }
        ObligationSelector::OdeStepSeparate => matches!(kind, OdeStepKind::Separate { .. }),
        ObligationSelector::OdeStepIntegrateBothSides => {
            matches!(kind, OdeStepKind::IntegrateBothSides)
        }
        ObligationSelector::OdeStepExpLift => matches!(kind, OdeStepKind::ExpLift),
        ObligationSelector::OdeStepCharPolyHomogeneous => {
            matches!(kind, OdeStepKind::CharPolyHomogeneous { .. })
        }
        ObligationSelector::OdeStepSuperposition => {
            matches!(kind, OdeStepKind::Superposition { .. })
        }
        _ => return None,
    })
}
