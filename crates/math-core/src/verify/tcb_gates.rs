//! Compact Trusted Computing Base (TCB) decision gates for core `verify` obligations.
//!
//! Kept deliberately small and dependency-free so every gate can be exhaustively
//! verified under bounded model checking (Kani) as well as invoked directly on
//! every step audited by `obligations` and `solution_sym`.

use crate::ast::{
    BaseSet, CalcLine, CaseItem, Confidence, Constraint, Endpoint, Expr, Guard, IntegralSubst,
    LimitStepKind, Obligation, OdeStepKind, RootCheckItem, SignInterval, Step, StepDetail,
    SubProof, VerifyFailure,
};

/// Rejects any step when either side contains an unverifiable `Opaque` node.
pub(crate) fn opaque_guard_verdict(
    before_opaque: bool,
    after_opaque: bool,
) -> Option<VerifyFailure> {
    if before_opaque || after_opaque {
        Some(VerifyFailure::OpaqueNotVerifiable)
    } else {
        None
    }
}

/// Rejects any step whose `before`, `after`, `args`, `detail`, or `substeps`
/// contains an unverifiable `Opaque` node.
pub(crate) fn check_opaque_guard(step: &Step) -> Option<VerifyFailure> {
    if step_contains_opaque(step, 0) {
        Some(VerifyFailure::OpaqueNotVerifiable)
    } else {
        None
    }
}

fn step_contains_opaque(step: &Step, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    opaque_guard_verdict(step.before.contains_opaque(), step.after.contains_opaque()).is_some()
        || obligation_contains_opaque(&step.obligation)
        || step.args.iter().any(Expr::contains_opaque)
        || step
            .detail
            .as_ref()
            .is_some_and(|d| detail_contains_opaque(d, depth + 1))
        || step
            .substeps
            .iter()
            .any(|s| step_contains_opaque(s, depth + 1))
}

fn obligation_contains_opaque(obligation: &Obligation) -> bool {
    match obligation {
        Obligation::EqScale { factor } => factor.contains_opaque(),
        Obligation::InequalityPreserved { scale, .. } => {
            scale.as_ref().is_some_and(Expr::contains_opaque)
        }
        Obligation::DomainFilter { discarded } => discarded.iter().any(Expr::contains_opaque),
        Obligation::IntegralStep {
            subst: Some(IntegralSubst::Forward { expr, .. } | IntegralSubst::Backward { expr, .. }),
        }
        | Obligation::AntiderivativeBackSubst { expr, .. }
        | Obligation::LimitStep {
            kind: LimitStepKind::Subst { expr, .. },
        } => expr.contains_opaque(),
        Obligation::OdeStep { kind, .. } => match kind {
            OdeStepKind::Algebraic { scale } => scale.as_ref().is_some_and(Expr::contains_opaque),
            OdeStepKind::IntegratingFactor { mu } => mu.contains_opaque(),
            OdeStepKind::Separate { divisor } => divisor.contains_opaque(),
            OdeStepKind::CharPolyHomogeneous { y_h } => y_h.contains_opaque(),
            OdeStepKind::Superposition { y_h, y_p } => {
                y_h.contains_opaque() || y_p.contains_opaque()
            }
            OdeStepKind::IntegrateBothSides | OdeStepKind::ExpLift => false,
        },
        _ => false,
    }
}

fn detail_contains_opaque(detail: &StepDetail, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    match detail {
        StepDetail::Calculations(lines) => lines.iter().any(calc_line_contains_opaque),
        StepDetail::DomainGuards(items) => items.iter().any(|item| {
            constraint_contains_opaque(&item.constraint)
                || item.simplified.iter().any(Expr::contains_opaque)
        }),
        StepDetail::SubProof(proof) => subproof_contains_opaque(proof, depth + 1),
        StepDetail::CaseSplit { items, .. } => items
            .iter()
            .any(|item| case_item_contains_opaque(item, depth + 1)),
        StepDetail::RootChecks(items) => items.iter().any(root_check_contains_opaque),
        StepDetail::SignChart {
            points, intervals, ..
        } => {
            points.iter().any(|point| point.value.contains_opaque())
                || intervals.iter().any(interval_contains_opaque)
        }
    }
}

fn calc_line_contains_opaque(line: &CalcLine) -> bool {
    line.lhs.iter().any(Expr::contains_opaque)
        || line.formula.iter().any(Expr::contains_opaque)
        || line.chain.iter().any(Expr::contains_opaque)
}

fn constraint_contains_opaque(constraint: &Constraint) -> bool {
    match constraint {
        Constraint::NonZero(expr)
        | Constraint::NonNegative(expr)
        | Constraint::Positive(expr)
        | Constraint::Negative(expr)
        | Constraint::Zero(expr) => expr.contains_opaque(),
    }
}

fn subproof_contains_opaque(proof: &SubProof, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    proof.problem.contains_opaque()
        || proof
            .domain
            .constraints
            .iter()
            .any(constraint_contains_opaque)
        || proof
            .steps
            .iter()
            .any(|s| step_contains_opaque(s, depth + 1))
}

fn case_item_contains_opaque(item: &CaseItem, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    match item {
        CaseItem::Branch { guard, subproof } => {
            guard.as_ref().is_some_and(Expr::contains_opaque)
                || subproof_contains_opaque(subproof, depth + 1)
        }
        CaseItem::Group { guard, children } => {
            guard_contains_opaque(guard)
                || children
                    .iter()
                    .any(|child| case_item_contains_opaque(child, depth + 1))
        }
        CaseItem::ConditionalLeaf { .. } => false,
    }
}

fn guard_contains_opaque(guard: &Guard) -> bool {
    guard.lhs().contains_opaque()
}

fn root_check_contains_opaque(item: &RootCheckItem) -> bool {
    item.candidate.contains_opaque()
        || item.lhs_eval.iter().any(Expr::contains_opaque)
        || item.rhs_eval.iter().any(Expr::contains_opaque)
        || item
            .violated_guard
            .as_ref()
            .is_some_and(constraint_contains_opaque)
}

fn interval_contains_opaque(interval: &SignInterval) -> bool {
    endpoint_contains_opaque(&interval.lower)
        || endpoint_contains_opaque(&interval.upper)
        || interval.test_point.iter().any(Expr::contains_opaque)
        || interval.test_value.iter().any(Expr::contains_opaque)
}

fn endpoint_contains_opaque(endpoint: &Endpoint) -> bool {
    match endpoint {
        Endpoint::Finite(expr) => expr.contains_opaque(),
        Endpoint::NegInf | Endpoint::PosInf => false,
    }
}

/// Bounds nested detail sub-proof recursion.
#[allow(dead_code)]
pub(crate) fn substep_depth_allowed(depth: usize) -> bool {
    depth <= 4
}

/// Rejects simultaneous `SubProof`/`CaseSplit` detail and non-empty `substeps`.
pub(crate) fn detail_substeps_combo_allowed(
    is_subproof_or_case_split: bool,
    has_substeps: bool,
) -> bool {
    !(is_subproof_or_case_split && has_substeps)
}

/// Conclusion obligations that always state a final answer.
pub(crate) fn is_conclusion_obligation(obligation: &Obligation) -> bool {
    matches!(
        obligation,
        Obligation::RootIsolation { .. }
            | Obligation::NoSolutionProof
            | Obligation::IdentityProof
            | Obligation::DomainFilter { .. }
            | Obligation::IntervalSignProof
            | Obligation::ParametricCaseSplit
            | Obligation::SystemSubstitution
            | Obligation::NonlinearSystemProof
            | Obligation::DerivativeCheck
            | Obligation::ImplicitDerivCheck
            | Obligation::GradientCheck
            | Obligation::TaylorCheck
            | Obligation::AntiderivativeCheck
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck
            | Obligation::TrigEquationProof
            | Obligation::TrigInequalityProof
            | Obligation::AntiderivativeBackSubst { .. }
            | Obligation::ComplexIdentity { .. }
            | Obligation::CombinatoricsCheck
            | Obligation::MatrixCheck { .. }
            | Obligation::MatrixDecompCheck { .. }
            | Obligation::SeriesCheck { .. }
            | Obligation::ConicCheck
            | Obligation::FunctionAnalysisCheck
            | Obligation::OdeCheck { .. }
            | Obligation::OdeSystemCheck
            | Obligation::LaplaceCheck
            | Obligation::NumberTheoryCheck
    )
}

/// Scalar conclusion gate: a conclusion either belongs to the answer
/// obligations, restates the same expression, or carries a verified detail.
pub(crate) fn conclusion_kind_allowed(
    is_conclusion_obligation: bool,
    before_eq_after: bool,
    has_detail: bool,
) -> bool {
    is_conclusion_obligation || before_eq_after || has_detail
}

/// Full conclusion gate for one obligation used as `StepKind::Conclusion`.
pub(crate) fn conclusion_obligation_allowed(
    obligation: &Obligation,
    before_eq_after: bool,
    has_detail: bool,
) -> bool {
    if is_conclusion_obligation(obligation) {
        return true;
    }
    if matches!(obligation, Obligation::ExprIdentity | Obligation::EqAddSub) {
        return conclusion_kind_allowed(false, before_eq_after, has_detail);
    }
    if matches!(
        obligation,
        Obligation::TrigIdentity
            | Obligation::DerivStep
            | Obligation::IntegralStep { .. }
            | Obligation::LimitStep { .. }
            | Obligation::FtcEvalBar
    ) {
        return conclusion_kind_allowed(false, before_eq_after, has_detail);
    }
    if matches!(
        obligation,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false
        }
    ) {
        return conclusion_kind_allowed(false, before_eq_after, has_detail);
    }
    false
}

/// Prevents a step tagged `Confidence::Proved` from passing when the obligation
/// checker only established `Confidence::Numeric`.
pub(crate) fn calc_gate(
    step: &Step,
    result: Result<Confidence, VerifyFailure>,
) -> Option<VerifyFailure> {
    match result {
        Err(failure) => Some(failure),
        Ok(Confidence::Numeric) if step.confidence == Confidence::Proved => {
            Some(VerifyFailure::FalseProvedDowngrade)
        }
        Ok(_) => None,
    }
}

/// Core soundness predicate for `EqScale`: a constant zero factor can never
/// be rescued by a forged domain constraint; a symbolic factor requires a guard.
pub(crate) fn eq_scale_factor_allowed(
    const_is_nonzero: Option<bool>,
    domain_covers_nonzero: bool,
) -> bool {
    match const_is_nonzero {
        Some(nonzero) => nonzero,
        None => domain_covers_nonzero,
    }
}

/// Structural degree, non-zero leading coefficient, and positive-multiplicity
/// gate for linear and quadratic `RootIsolation` checks.
pub(crate) fn root_isolation_shape_ok(
    degree: u8,
    max_coeff_degree: u32,
    lead_is_zero: bool,
    multiplicities: &[u8],
) -> bool {
    if lead_is_zero || max_coeff_degree > u32::from(degree) {
        return false;
    }
    if multiplicities.contains(&0) {
        return false;
    }
    let total: u32 = multiplicities.iter().map(|&m| u32::from(m)).sum();
    match degree {
        1 => multiplicities.len() == 1 && total == 1,
        2 => total == 2,
        _ => false,
    }
}

/// Constant-residual soundness gate for `NoSolutionProof`: `0 = 0` must never pass.
pub(crate) fn no_solution_constant_verdict(residual_is_zero: bool) -> Option<VerifyFailure> {
    if residual_is_zero {
        Some(VerifyFailure::NoSolutionUnproved)
    } else {
        None
    }
}

/// Real base-set consistency gate for `NoSolutionProof` (complex quadratics
/// always have roots by the fundamental theorem of algebra).
pub(crate) fn no_solution_base_set_allowed(active: BaseSet, claimed: Option<BaseSet>) -> bool {
    active == BaseSet::Real && claimed.is_none_or(|b| b == active)
}

/// Exact integer quadratic discriminant negativity check (`a != 0 && b^2 - 4ac < 0`).
pub(crate) fn quadratic_discriminant_negative_i64(a: i64, b: i64, c: i64) -> bool {
    if a == 0 {
        return false;
    }
    let a = i128::from(a);
    let b = i128::from(b);
    let c = i128::from(c);
    b.checked_mul(b)
        .and_then(|b2| {
            a.checked_mul(c)
                .and_then(|ac| ac.checked_mul(4))
                .and_then(|four_ac| b2.checked_sub(four_ac))
        })
        .is_some_and(|disc| disc < 0)
}
