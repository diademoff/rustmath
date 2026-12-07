//! Compositional M3 obligation selectors for the rubric evaluator.

use math_core::ast::{IntegralSubst, LimitStepKind, Obligation};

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
        _ => return None,
    })
}

fn limit_step(obligation: &Obligation, expected: &LimitStepKind) -> bool {
    matches!(obligation, Obligation::LimitStep { kind } if kind == expected)
}
