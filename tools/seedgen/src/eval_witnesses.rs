//! Recursive AST witnesses and card walks for the rubric evaluator.

use std::collections::BTreeSet;

use math_core::ast::{
    Answer, AssignRole, CalcKind, CaseItem, CaseSplitKind, MatrixStepKind, Obligation, OdeForm,
    Solution, Step, StepDetail, StepKind, SubProofRole,
};
use math_core::display_ast::expr_to_display;
use math_steps::{CaseItemCard, StepCard, StepDetailCard};

use crate::eval_schema::{DetailSelector, ObligationSelector};

pub(crate) fn detail_present(steps: &[Step], answer: &Answer, selector: DetailSelector) -> bool {
    detail_in_steps(steps, selector) || detail_in_answer(answer, selector)
}

pub(crate) fn obligation_present(
    steps: &[Step],
    answer: &Answer,
    selector: ObligationSelector,
) -> bool {
    obligation_in_steps(steps, selector) || obligation_in_answer(answer, selector)
}

pub(crate) fn check_selectors(
    label: &str,
    steps: &[Step],
    answer: &Answer,
    details: &[DetailSelector],
    obligations: &[ObligationSelector],
    failures: &mut Vec<String>,
) {
    for selector in details {
        if !detail_present(steps, answer, *selector) {
            failures.push(format!("{label} detail '{}' unmet", selector.as_str()));
        }
    }
    for selector in obligations {
        if !obligation_present(steps, answer, *selector) {
            failures.push(format!("{label} obligation '{}' unmet", selector.as_str()));
        }
    }
}

fn detail_in_steps(steps: &[Step], selector: DetailSelector) -> bool {
    steps.iter().any(|step| {
        detail_in_opt(step.detail.as_ref(), selector) || detail_in_steps(&step.substeps, selector)
    })
}

fn detail_in_opt(detail: Option<&StepDetail>, selector: DetailSelector) -> bool {
    match detail {
        Some(StepDetail::Calculations(lines)) => {
            selector == DetailSelector::Calculations
                || lines.iter().any(|line| calc_matches(line.kind, selector))
        }
        Some(StepDetail::DomainGuards(_)) => selector == DetailSelector::DomainGuards,
        Some(StepDetail::SubProof(proof)) => {
            subproof_matches(proof.role, selector)
                || detail_in_steps(&proof.steps, selector)
                || detail_in_answer(&proof.answer, selector)
        }
        Some(StepDetail::CaseSplit { kind, items, .. }) => {
            case_kind_matches(kind, selector) || items_match(items, selector)
        }
        Some(StepDetail::RootChecks(_)) => selector == DetailSelector::RootChecks,
        Some(StepDetail::SignChart { .. }) => selector == DetailSelector::SignChart,
        _ => false,
    }
}

fn calc_matches(kind: CalcKind, selector: DetailSelector) -> bool {
    let role = match &kind {
        CalcKind::Assign { role } => Some(*role),
        _ => None,
    };
    match selector {
        DetailSelector::CalculationsPolyCoeff => {
            matches!(role, Some(AssignRole::PolyCoeff { .. }))
        }
        DetailSelector::CalculationsVietaSum => matches!(role, Some(AssignRole::VietaSum)),
        DetailSelector::CalculationsVietaProduct => matches!(role, Some(AssignRole::VietaProduct)),
        DetailSelector::CalculationsSubExpr => matches!(role, Some(AssignRole::SubExpr)),
        DetailSelector::CalculationsFactorSplit => matches!(role, Some(AssignRole::FactorSplit)),
        DetailSelector::CalculationsIntegralSplit => {
            matches!(role, Some(AssignRole::IntegralSplit))
        }
        DetailSelector::CalculationsQuotientSplit => {
            matches!(role, Some(AssignRole::QuotientSplit))
        }
        DetailSelector::CalculationsExprChain => matches!(kind, CalcKind::ExprChain),
        DetailSelector::CalculationsDeriv => matches!(kind, CalcKind::Deriv),
        DetailSelector::CalculationsAntideriv => matches!(kind, CalcKind::Antideriv),
        DetailSelector::CalculationsLimit => matches!(kind, CalcKind::Limit { .. }),
        DetailSelector::CalculationsIndeterminate => {
            matches!(
                kind,
                CalcKind::Limit {
                    indeterminate: Some(_)
                }
            )
        }
        DetailSelector::CalculationsDet => matches!(kind, CalcKind::Det),
        _ => false,
    }
}

fn case_kind_matches(kind: &CaseSplitKind, selector: DetailSelector) -> bool {
    let mapped = match kind {
        CaseSplitKind::ZeroProduct { .. } => DetailSelector::CaseSplitZeroProduct,
        CaseSplitKind::AbsSplit => DetailSelector::CaseSplitAbsSplit,
        CaseSplitKind::PiecewiseIntervals => DetailSelector::CaseSplitPiecewiseIntervals,
        CaseSplitKind::ParametricTree => DetailSelector::CaseSplitParametricTree,
        _ => return false,
    };
    selector == mapped
}

fn subproof_matches(role: SubProofRole, selector: DetailSelector) -> bool {
    let slug = match role {
        SubProofRole::FactorBranch => "factor_branch",
        SubProofRole::ReducedEquation => "reduced_equation",
        SubProofRole::HigherOrderDeriv => "higher_order_deriv",
        SubProofRole::IntegralRemainder => "integral_remainder",
        SubProofRole::DefinitePrimitive => "definite_primitive",
        SubProofRole::PartialFracSystem => "partial_frac_system",
        SubProofRole::SystemEliminated => "system_eliminated",
        SubProofRole::SystemMatrixInv => "system_matrix_inv",
        SubProofRole::OdeCharPoly => "ode_char_poly",
        SubProofRole::OdeIvp => "ode_ivp",
        SubProofRole::EigenCharPoly => "eigen_char_poly",
        SubProofRole::SeriesTestLimit => "series_test_limit",
        _ => return false,
    };
    selector.as_str().strip_prefix("sub_proof:") == Some(slug)
}

fn items_match(items: &[CaseItem], selector: DetailSelector) -> bool {
    items.iter().any(|item| match item {
        CaseItem::Branch { subproof, .. } => {
            subproof_matches(subproof.role, selector)
                || detail_in_steps(&subproof.steps, selector)
                || detail_in_answer(&subproof.answer, selector)
        }
        CaseItem::Group { children, .. } => items_match(children, selector),
        _ => false,
    })
}

fn detail_in_answer(answer: &Answer, selector: DetailSelector) -> bool {
    match answer {
        Answer::Conditional { branches } => branches.iter().any(|branch| {
            detail_in_steps(&branch.steps, selector) || detail_in_answer(&branch.answer, selector)
        }),
        _ => false,
    }
}

fn obligation_in_steps(steps: &[Step], selector: ObligationSelector) -> bool {
    steps.iter().any(|step| {
        obligation_matches(&step.obligation, selector)
            || obligation_in_steps(&step.substeps, selector)
            || obligation_in_detail(step.detail.as_ref(), selector)
    })
}

fn obligation_in_detail(detail: Option<&StepDetail>, selector: ObligationSelector) -> bool {
    match detail {
        Some(StepDetail::SubProof(proof)) => {
            obligation_in_steps(&proof.steps, selector)
                || obligation_in_answer(&proof.answer, selector)
        }
        Some(StepDetail::CaseSplit { items, .. }) => obligation_in_items(items, selector),
        _ => false,
    }
}

fn obligation_in_items(items: &[CaseItem], selector: ObligationSelector) -> bool {
    items.iter().any(|item| match item {
        CaseItem::Branch { subproof, .. } => {
            obligation_in_steps(&subproof.steps, selector)
                || obligation_in_answer(&subproof.answer, selector)
        }
        CaseItem::Group { children, .. } => obligation_in_items(children, selector),
        _ => false,
    })
}

fn obligation_in_answer(answer: &Answer, selector: ObligationSelector) -> bool {
    match answer {
        Answer::Conditional { branches } => branches.iter().any(|branch| {
            obligation_in_steps(&branch.steps, selector)
                || obligation_in_answer(&branch.answer, selector)
        }),
        _ => false,
    }
}

fn matrix_step(obligation: &Obligation, expected: MatrixStepKind) -> bool {
    matches!(obligation, Obligation::MatrixStep { kind } if *kind == expected)
}

fn obligation_matches(obligation: &Obligation, selector: ObligationSelector) -> bool {
    match selector {
        ObligationSelector::RootIsolation => matches!(obligation, Obligation::RootIsolation { .. }),
        ObligationSelector::NoSolutionProof => matches!(obligation, Obligation::NoSolutionProof),
        ObligationSelector::IdentityProof => matches!(obligation, Obligation::IdentityProof),
        ObligationSelector::EqScale => matches!(obligation, Obligation::EqScale { .. }),
        ObligationSelector::DomainFilter => matches!(obligation, Obligation::DomainFilter { .. }),
        ObligationSelector::IntervalSignProof => {
            matches!(obligation, Obligation::IntervalSignProof)
        }
        ObligationSelector::SystemSubstitution => {
            matches!(obligation, Obligation::SystemSubstitution)
        }
        ObligationSelector::MatrixStepAugmentIdentity => {
            matrix_step(obligation, MatrixStepKind::AugmentIdentity)
        }
        ObligationSelector::MatrixStepAugmentSystem => {
            matrix_step(obligation, MatrixStepKind::AugmentSystem)
        }
        ObligationSelector::MatrixStepRowOp => matrix_step(obligation, MatrixStepKind::RowOp),
        ObligationSelector::MatrixStepExtractSystem => {
            matrix_step(obligation, MatrixStepKind::ExtractSystem)
        }
        ObligationSelector::OdeCheckParticular => matches!(
            obligation,
            Obligation::OdeCheck {
                form: OdeForm::Particular
            }
        ),
        // Remaining M2/M3/M4 obligations gain dedicated AST variants in later stages.
        _ => false,
    }
}

pub(crate) fn check_noops(label: &str, steps: &[Step], failures: &mut Vec<String>) {
    for (index, step) in steps.iter().enumerate() {
        if step.kind == StepKind::Transform && step.before == step.after {
            failures.push(format!("axis2: {label} step {index} is a transform no-op"));
        } else if step.kind == StepKind::Transform
            && expr_to_display(&step.before) == expr_to_display(&step.after)
        {
            failures.push(format!("axis2: {label} step {index} is a visual no-op"));
        }
        let child = format!("{label} step {index}");
        check_noops_detail(&child, step.detail.as_ref(), failures);
        check_noops(&child, &step.substeps, failures);
    }
}

fn check_noops_detail(label: &str, detail: Option<&StepDetail>, failures: &mut Vec<String>) {
    match detail {
        Some(StepDetail::SubProof(proof)) => check_noops(label, &proof.steps, failures),
        Some(StepDetail::CaseSplit { items, .. }) => check_noop_items(label, items, failures),
        _ => {}
    }
}

fn check_noop_items(label: &str, items: &[CaseItem], failures: &mut Vec<String>) {
    for item in items {
        match item {
            CaseItem::Branch { subproof, .. } => check_noops(label, &subproof.steps, failures),
            CaseItem::Group { children, .. } => check_noop_items(label, children, failures),
            _ => {}
        }
    }
}

pub(crate) fn check_noops_answer(label: &str, answer: &Answer, failures: &mut Vec<String>) {
    if let Answer::Conditional { branches } = answer {
        for branch in branches {
            check_noops(label, &branch.steps, failures);
        }
    }
}

pub(crate) fn visit_cards(cards: &[StepCard], visit: &mut impl FnMut(&StepCard)) {
    for card in cards {
        visit(card);
        visit_cards(&card.substeps, visit);
        if let Some(detail) = card.detail.as_ref() {
            visit_detail(detail, visit);
        }
    }
}

fn visit_detail(detail: &StepDetailCard, visit: &mut impl FnMut(&StepCard)) {
    match detail {
        StepDetailCard::SubProof { proof } => visit_cards(&proof.steps, visit),
        StepDetailCard::CaseSplit { items, .. } => visit_items(items, visit),
        _ => {}
    }
}

fn visit_items(items: &[CaseItemCard], visit: &mut impl FnMut(&StepCard)) {
    for item in items {
        match item {
            CaseItemCard::Branch { subproof, .. } => visit_cards(&subproof.steps, visit),
            CaseItemCard::Group { children, .. } => visit_items(children, visit),
            _ => {}
        }
    }
}

/// Collects every rule id fired in a solution, including nested details and branches.
pub(crate) fn collect_rule_ids(solution: &Solution) -> BTreeSet<String> {
    let mut rules = BTreeSet::new();
    push_step_rules(&solution.steps, &mut rules);
    push_answer_rules(&solution.answer, &mut rules);
    for alt in &solution.alternatives {
        push_step_rules(&alt.steps, &mut rules);
        push_answer_rules(&alt.answer, &mut rules);
    }
    rules
}

fn push_step_rules(steps: &[Step], rules: &mut BTreeSet<String>) {
    for step in steps {
        rules.insert(step.rule.as_str().to_owned());
        push_step_rules(&step.substeps, rules);
        match step.detail.as_ref() {
            Some(StepDetail::SubProof(proof)) => push_step_rules(&proof.steps, rules),
            Some(StepDetail::CaseSplit { items, .. }) => push_case_rules(items, rules),
            _ => {}
        }
    }
}

fn push_case_rules(items: &[CaseItem], rules: &mut BTreeSet<String>) {
    for item in items {
        match item {
            CaseItem::Branch { subproof, .. } => push_step_rules(&subproof.steps, rules),
            CaseItem::Group { children, .. } => push_case_rules(children, rules),
            _ => {}
        }
    }
}

fn push_answer_rules(answer: &Answer, rules: &mut BTreeSet<String>) {
    if let Answer::Conditional { branches } = answer {
        for branch in branches {
            push_step_rules(&branch.steps, rules);
        }
    }
}
