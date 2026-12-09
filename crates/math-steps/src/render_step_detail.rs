//! Rendering of `math_core::StepDetail` and recursive substeps into cards.

use std::collections::BTreeMap;

use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, DisplayOpts, EndpointDto, UnaryOp, expr_to_display,
    expr_to_display_with_opts,
};
use math_core::rules::RuleRegistry;
use math_core::{
    CalcKind, CaseItem, Constraint, CriticalPoint, DomainGuardItem, Endpoint, Expr,
    IndeterminateForm, MatrixCheckKind, MatrixStepKind, Obligation, RelOp, RootCheckItem,
    RootVerdict, SignInterval, SignValue, Step, StepDetail, SubProof,
};

use crate::StepsError;
use crate::TheoryCard;
use crate::card::Locale;
use crate::card_detail::{
    BranchConnectorCard, CalcLineCard, CaseItemCard, CriticalPointCard, DomainGuardItemCard,
    RootCheckItemCard, RootVerdictCard, SignChartCard, SignIntervalCard, SignValueCard,
    StepDetailCard, SubProofCard,
};
use crate::catalog::Catalog;
use crate::render::render_step_cards_with;
use crate::render_detail::{method_label, render_domain, render_domain_spans};
use crate::render_spans::{localized, render_answer_spans, render_confidence};

pub(crate) fn render_detail(
    detail: &StepDetail,
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    parent_ok: bool,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<StepDetailCard, StepsError> {
    match detail {
        StepDetail::Calculations(lines) => Ok(StepDetailCard::Calculations {
            lines: lines
                .iter()
                .map(|line| calc_line_card(line, locale))
                .collect(),
        }),
        StepDetail::DomainGuards(items) => Ok(StepDetailCard::DomainGuards {
            items: items.iter().map(guard_item_card).collect(),
        }),
        StepDetail::SubProof(proof) => Ok(StepDetailCard::SubProof {
            proof: subproof_card(proof, catalog, registry, locale, parent_ok, theory_cards)?,
        }),
        StepDetail::CaseSplit {
            connector, items, ..
        } => Ok(StepDetailCard::CaseSplit {
            connector: connector_card(*connector),
            items: items
                .iter()
                .map(|item| {
                    case_item_card(item, catalog, registry, locale, parent_ok, theory_cards)
                })
                .collect::<Result<Vec<_>, _>>()?,
        }),
        StepDetail::RootChecks(checks) => Ok(StepDetailCard::RootChecks {
            checks: checks.iter().map(root_check_card).collect(),
        }),
        StepDetail::SignChart {
            var,
            points,
            intervals,
        } => Ok(StepDetailCard::SignChart {
            chart: SignChartCard {
                var: var.as_str().to_owned(),
                points: points.iter().map(critical_point_card).collect(),
                intervals: intervals.iter().map(sign_interval_card).collect(),
            },
        }),
        _ => Ok(StepDetailCard::Calculations { lines: Vec::new() }),
    }
}

/// Counts every nested substep and sub-proof step, including case branches.
pub(crate) fn substep_count(steps: &[Step]) -> usize {
    steps
        .iter()
        .map(|step| {
            step.substeps.len()
                + substep_count(&step.substeps)
                + detail_step_count(step.detail.as_ref())
        })
        .sum()
}

fn detail_step_count(detail: Option<&StepDetail>) -> usize {
    match detail {
        Some(StepDetail::SubProof(proof)) => proof.steps.len() + substep_count(&proof.steps),
        Some(StepDetail::CaseSplit { items, .. }) => case_items_count(items),
        _ => 0,
    }
}

fn case_items_count(items: &[CaseItem]) -> usize {
    items
        .iter()
        .map(|item| match item {
            CaseItem::Branch { subproof, .. } => {
                subproof.steps.len() + substep_count(&subproof.steps)
            }
            CaseItem::Group { children, .. } => case_items_count(children),
            _ => 0,
        })
        .sum()
}

fn calc_line_card(line: &math_core::CalcLine, locale: Locale) -> CalcLineCard {
    CalcLineCard {
        lhs: line.lhs.as_ref().map(expr_to_display),
        formula: line.formula.as_ref().map(expr_to_display),
        chain: line.chain.iter().map(expr_to_display).collect(),
        indeterminate: match line.kind {
            CalcKind::Limit {
                indeterminate: Some(form),
            } => Some(indeterminate_label(form, locale)),
            _ => None,
        },
        indeterminate_display: match line.kind {
            CalcKind::Limit {
                indeterminate: Some(form),
            } => indeterminate_display(form),
            _ => None,
        },
        confidence: line.confidence,
        confidence_label: render_confidence(line.confidence, locale),
    }
}

fn indeterminate_label(form: IndeterminateForm, locale: Locale) -> String {
    let text = match form {
        IndeterminateForm::ZeroOverZero => "0/0",
        IndeterminateForm::InfinityOverInfinity => "∞/∞",
        IndeterminateForm::ZeroTimesInfinity => "0·∞",
        IndeterminateForm::InfinityMinusInfinity => "∞-∞",
        IndeterminateForm::OneToInfinity => "1^∞",
        IndeterminateForm::ZeroToZero => "0^0",
        IndeterminateForm::InfinityToZero => "∞^0",
        _ => return localized(locale, "indeterminate", "неопределённость"),
    };
    text.to_owned()
}
fn indeterminate_display(form: IndeterminateForm) -> Option<DisplayNode> {
    let zero = || Box::new(DisplayNode::atom(AtomKind::Number, "0"));
    let one = || Box::new(DisplayNode::atom(AtomKind::Number, "1"));
    let inf = || Box::new(DisplayNode::atom(AtomKind::Const, "∞"));
    Some(match form {
        IndeterminateForm::ZeroOverZero => DisplayNode::new(DisplayNodeKind::Frac {
            num: zero(),
            den: zero(),
        }),
        IndeterminateForm::InfinityOverInfinity => DisplayNode::new(DisplayNodeKind::Frac {
            num: inf(),
            den: inf(),
        }),
        IndeterminateForm::ZeroTimesInfinity => DisplayNode::new(DisplayNodeKind::Mul {
            factors: vec![*zero(), *inf()],
        }),
        IndeterminateForm::InfinityMinusInfinity => DisplayNode::new(DisplayNodeKind::Add {
            terms: vec![
                *inf(),
                DisplayNode::new(DisplayNodeKind::Unary {
                    op: UnaryOp::Neg,
                    arg: inf(),
                }),
            ],
        }),
        IndeterminateForm::OneToInfinity => DisplayNode::new(DisplayNodeKind::Pow {
            base: one(),
            exp: inf(),
        }),
        IndeterminateForm::ZeroToZero => DisplayNode::new(DisplayNodeKind::Pow {
            base: zero(),
            exp: zero(),
        }),
        IndeterminateForm::InfinityToZero => DisplayNode::new(DisplayNodeKind::Pow {
            base: inf(),
            exp: zero(),
        }),
        _ => return None,
    })
}

fn guard_item_card(item: &DomainGuardItem) -> DomainGuardItemCard {
    DomainGuardItemCard {
        constraint: constraint_display(&item.constraint),
        simplified: item.simplified.iter().map(expr_to_display).collect(),
    }
}
fn root_check_card(item: &RootCheckItem) -> RootCheckItemCard {
    RootCheckItemCard {
        candidate: expr_to_display(&item.candidate),
        lhs_eval: item.lhs_eval.as_ref().map(expr_to_display),
        rhs_eval: item.rhs_eval.as_ref().map(expr_to_display),
        violated_guard: item.violated_guard.as_ref().map(constraint_display),
        verdict: match item.verdict {
            RootVerdict::Valid => RootVerdictCard::Valid,
            RootVerdict::ExtraneousMismatch => RootVerdictCard::ExtraneousMismatch,
            RootVerdict::DomainViolation => RootVerdictCard::DomainViolation,
            _ => RootVerdictCard::ExtraneousMismatch,
        },
    }
}

fn critical_point_card(point: &CriticalPoint) -> CriticalPointCard {
    CriticalPointCard {
        value: expr_to_display(&point.value),
        is_pole: point.is_pole,
        included: point.included,
        multiplicity: point.multiplicity,
    }
}
fn sign_interval_card(interval: &SignInterval) -> SignIntervalCard {
    SignIntervalCard {
        lower: endpoint_card(&interval.lower),
        upper: endpoint_card(&interval.upper),
        test_point: interval.test_point.as_ref().map(expr_to_display),
        test_value: interval.test_value.as_ref().map(expr_to_display),
        sign: match interval.sign {
            SignValue::Pos => SignValueCard::Pos,
            SignValue::Neg => SignValueCard::Neg,
            SignValue::Undefined => SignValueCard::Undefined,
            _ => SignValueCard::Undefined,
        },
        selected: interval.selected,
    }
}

fn endpoint_card(endpoint: &Endpoint) -> EndpointDto {
    match endpoint {
        Endpoint::Finite(value) => EndpointDto::Finite {
            value: expr_to_display(value),
            // Sign-chart intervals are open between critical points; inclusion lives on CriticalPoint.
            inclusive: false,
        },
        Endpoint::NegInf => EndpointDto::NegInf,
        Endpoint::PosInf => EndpointDto::PosInf,
        _ => EndpointDto::PosInf,
    }
}

fn constraint_display(constraint: &Constraint) -> DisplayNode {
    let (op, expr) = match constraint {
        Constraint::NonZero(expr) => (RelOp::Neq, expr),
        Constraint::NonNegative(expr) => (RelOp::Ge, expr),
        Constraint::Positive(expr) => (RelOp::Gt, expr),
        Constraint::Negative(expr) => (RelOp::Lt, expr),
        Constraint::Zero(expr) => (RelOp::Eq, expr),
        _ => return DisplayNode::atom(AtomKind::Symbol, "constraint"),
    };
    expr_to_display(&Expr::rel(op, expr.clone(), Expr::int(0)))
}

fn connector_card(connector: math_core::BranchConnector) -> BranchConnectorCard {
    match connector {
        math_core::BranchConnector::Or => BranchConnectorCard::Or,
        math_core::BranchConnector::And => BranchConnectorCard::And,
        _ => BranchConnectorCard::And,
    }
}

fn subproof_card(
    proof: &SubProof,
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    parent_ok: bool,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<SubProofCard, StepsError> {
    Ok(SubProofCard {
        problem_display: expr_to_display(&proof.problem),
        method_id: proof.method.as_str().to_owned(),
        method_label: method_label(proof.method.as_str(), catalog, locale)?,
        steps: render_step_cards_with(
            catalog,
            registry,
            locale,
            &proof.steps,
            &[],
            Some(&proof.answer),
            parent_ok,
            theory_cards,
        )?,
        answer_spans: render_answer_spans(&proof.answer, catalog, locale, proof.confidence, false),
        domain: render_domain(&proof.domain, locale),
        domain_spans: render_domain_spans(&proof.domain, locale),
        confidence: proof.confidence,
        confidence_label: render_confidence(proof.confidence, locale),
    })
}

fn case_item_card(
    item: &CaseItem,
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    parent_ok: bool,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<CaseItemCard, StepsError> {
    match item {
        CaseItem::Branch { guard, subproof } => Ok(CaseItemCard::Branch {
            guard: guard.as_ref().map(expr_to_display),
            subproof: subproof_card(subproof, catalog, registry, locale, parent_ok, theory_cards)?,
        }),
        CaseItem::Group { guard, children } => Ok(CaseItemCard::Group {
            guard: group_guard_spans(guard, locale),
            children: children
                .iter()
                .map(|child| {
                    case_item_card(child, catalog, registry, locale, parent_ok, theory_cards)
                })
                .collect::<Result<Vec<_>, _>>()?,
        }),
        CaseItem::ConditionalLeaf { branch_index } => Ok(CaseItemCard::ConditionalLeaf {
            branch_index: *branch_index,
        }),
        _ => Ok(CaseItemCard::ConditionalLeaf { branch_index: 0 }),
    }
}

fn group_guard_spans(guard: &math_core::Guard, locale: Locale) -> Vec<crate::TextSpan> {
    let relation = Expr::rel(guard.op(), guard.lhs().clone(), Expr::int(0));
    vec![
        crate::TextSpan::text(localized(locale, "if ", "если ")),
        crate::TextSpan::math(expr_to_display(&relation)),
    ]
}

/// Displays a step side, placing the augmented matrix divider when known.
pub(crate) fn display_step(expr: &Expr, step: &Step) -> DisplayNode {
    let opts = DisplayOpts {
        augmented_col: augmented_col(expr, step),
        ..DisplayOpts::default()
    };
    expr_to_display_with_opts(expr, opts)
}

/// Places the divider after the coefficient block of `[A | b]` or `[A | I]`.
pub(crate) fn augmented_col(expr: &Expr, step: &Step) -> Option<u8> {
    let Expr::Matrix(rows) = expr else {
        return None;
    };
    let columns = rows.first()?.len();
    let count = match &step.obligation {
        Obligation::MatrixStep { kind } => match kind {
            MatrixStepKind::AugmentSystem | MatrixStepKind::ExtractSystem => {
                columns.checked_sub(1)?
            }
            MatrixStepKind::AugmentIdentity if columns == 2 * rows.len() => rows.len(),
            MatrixStepKind::RowOp if columns == rows.len() + 1 => columns - 1,
            MatrixStepKind::RowOp
                if columns == 2 * rows.len()
                    && matches!(step.rule.as_str(), "system_row_op" | "matrix_row_op") =>
            {
                rows.len()
            }
            _ => return None,
        },
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Inverse,
        } if columns == 2 * rows.len() => rows.len(),
        _ => return None,
    };
    u8::try_from(count).ok().filter(|value| *value >= 1)
}

#[cfg(test)]
mod tests {
    use super::augmented_col;
    use math_core::{Confidence, Expr, MatrixStepKind, Obligation, RuleId, Step};

    fn check(rows: usize, cols: usize, kind: MatrixStepKind, rule: &str) -> Option<u8> {
        let m = Expr::matrix(vec![vec![Expr::int(0); cols]; rows]);
        let step = Step::transform(
            RuleId::new(rule),
            Expr::int(0),
            m.clone(),
            Obligation::MatrixStep { kind },
            Confidence::Proved,
            vec![],
        );
        augmented_col(&m, &step)
    }
    #[test]
    fn augmented_dividers_follow_the_matrix_shape() {
        assert_eq!(check(2, 3, MatrixStepKind::AugmentSystem, "a"), Some(2));
        assert_eq!(check(2, 4, MatrixStepKind::AugmentIdentity, "x"), Some(2));
        assert_eq!(check(2, 2, MatrixStepKind::AugmentIdentity, "x"), None);
        assert_eq!(check(2, 4, MatrixStepKind::RowOp, "system_row_op"), Some(2));
        assert_eq!(check(2, 4, MatrixStepKind::RowOp, "matrix_row_op"), Some(2));
        assert_eq!(check(2, 4, MatrixStepKind::RowOp, "other"), None);
        assert_eq!(check(2, 2, MatrixStepKind::RowOp, "system_row_op"), None);
    }
}
