//! Independent planted-truth oracle: outcome structure, RU/EN parity and variable hygiene.
//!
//! Imports only the public IR types; never the solver engine, parser or verifier.

use math_core::ast::{Answer, Solution, Unsupported};
use serde::Serialize;

use crate::oracle_leak::{check_protocol_leak, check_solution_leak};
use crate::oracle_truth::check_truth;
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome};

/// One rendered card (primary solution or alternative) in one locale.
#[derive(Clone, Debug, Default)]
pub struct RenderedCard<'a> {
    /// Step texts.
    pub steps: Vec<&'a str>,
    /// Rendered answer.
    pub answer: &'a str,
}

/// Rendered primary and alternative cards for both locales.
#[derive(Clone, Debug, Default)]
pub struct RenderedView<'a> {
    /// Russian primary card.
    pub ru: RenderedCard<'a>,
    /// English primary card.
    pub en: RenderedCard<'a>,
    /// Russian alternative cards, in solver order.
    pub ru_alts: Vec<RenderedCard<'a>>,
    /// English alternative cards, in solver order.
    pub en_alts: Vec<RenderedCard<'a>>,
}

/// What the pipeline actually produced for one case.
#[derive(Debug)]
pub enum Observed<'a> {
    /// Solved, with both renders.
    Solved {
        /// Solver output.
        solution: &'a Solution,
        /// RU/EN renders.
        rendered: RenderedView<'a>,
    },
    /// Structured solver refusal.
    Unsupported(&'a Unsupported),
    /// The protocol failed to parse.
    ParseError,
    /// Reserved slot; the solver was not invoked.
    Pending,
}

/// Machine-readable oracle mismatch category.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MismatchCode {
    OutcomeKind,
    Value,
    RootCount,
    Multiplicity,
    IntervalProbe,
    IntervalBoundary,
    UnplantedEndpoint,
    SystemValue,
    FreeVarCount,
    Residual,
    BranchSelect,
    Eval,
    StepParity,
    EmptyStep,
    NanAnswer,
    VarLeak,
    TruthShape,
}

/// One oracle disagreement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OracleMismatch {
    /// Category.
    pub code: MismatchCode,
    /// Human-readable detail.
    pub detail: String,
}

/// Builds an [`OracleMismatch`].
pub(crate) fn mismatch(code: MismatchCode, detail: impl Into<String>) -> OracleMismatch {
    OracleMismatch {
        code,
        detail: detail.into(),
    }
}

/// Checks one observed result against the builder's planted truth.
///
/// # Errors
///
/// Returns the first [`OracleMismatch`] found.
pub fn check_case(case: &BuiltCase, observed: &Observed<'_>) -> Result<(), OracleMismatch> {
    if let Some(why) = case.truth.shape_error(case.expected) {
        return Err(mismatch(MismatchCode::TruthShape, why));
    }
    check_protocol_leak(case)?;
    match observed {
        Observed::Pending => expect_outcome(case.expected == ExpectedOutcome::Pending, "pending"),
        Observed::ParseError => Err(mismatch(MismatchCode::OutcomeKind, "parse error")),
        Observed::Unsupported(err) => {
            let refused = matches!(
                err,
                Unsupported::OutOfScope(_) | Unsupported::NeedsAssumption { .. }
            );
            expect_outcome(
                refused && case.expected == ExpectedOutcome::OutOfScope,
                &format!("unsupported: {err:?}"),
            )
        }
        Observed::Solved { solution, rendered } => {
            check_rendered(rendered, solution.alternatives.len())?;
            check_solution_leak(case, solution)?;
            check_answer(case, &solution.answer)?;
            solution
                .alternatives
                .iter()
                .try_for_each(|alt| check_answer(case, &alt.answer))
        }
    }
}

fn expect_outcome(ok: bool, observed: &str) -> Result<(), OracleMismatch> {
    if ok {
        Ok(())
    } else {
        Err(mismatch(MismatchCode::OutcomeKind, observed))
    }
}

fn check_answer(case: &BuiltCase, answer: &Answer) -> Result<(), OracleMismatch> {
    if !outcome_matches(case.expected, answer) {
        return Err(mismatch(
            MismatchCode::OutcomeKind,
            format!(
                "expected {}, got {}",
                case.expected.slug(),
                answer_label(answer)
            ),
        ));
    }
    check_truth(&case.truth, answer, case.var, &[])
}

/// True when `answer` has the structure promised by `expected`.
pub(crate) fn outcome_matches(expected: ExpectedOutcome, answer: &Answer) -> bool {
    match (expected, answer) {
        (ExpectedOutcome::Solved(kind), _) => answer_kind(answer) == Some(kind),
        (ExpectedOutcome::NoSolution, Answer::NoSolution { .. })
        | (ExpectedOutcome::Identity, Answer::Identity(_)) => true,
        (ExpectedOutcome::Diverges(want), Answer::Diverges { kind }) => want == *kind,
        _ => false,
    }
}

fn answer_kind(answer: &Answer) -> Option<AnswerKind> {
    match answer {
        Answer::Expr(_) => Some(AnswerKind::Expr),
        Answer::RootSet { .. } => Some(AnswerKind::RootSet),
        Answer::IntervalSet { .. } => Some(AnswerKind::IntervalSet),
        Answer::SystemSolution { .. } => Some(AnswerKind::SystemSolution),
        Answer::SolutionTuples { .. } => Some(AnswerKind::SolutionTuples),
        Answer::Conditional { .. } => Some(AnswerKind::Conditional),
        Answer::Antiderivative { .. } => Some(AnswerKind::Antiderivative),
        Answer::Complex(_) => Some(AnswerKind::Complex),
        Answer::Eigen(_) => Some(AnswerKind::Eigen),
        Answer::Series(_) => Some(AnswerKind::Series),
        Answer::Conic(_) => Some(AnswerKind::Conic),
        Answer::FunctionAnalysis(_) => Some(AnswerKind::FunctionAnalysis),
        Answer::Ode(_) => Some(AnswerKind::Ode),
        Answer::PeriodicSet { .. } => Some(AnswerKind::PeriodicSet),
        Answer::PeriodicIntervalSet { .. } => Some(AnswerKind::PeriodicIntervalSet),
        _ => None,
    }
}

fn answer_label(answer: &Answer) -> &'static str {
    match answer {
        Answer::NoSolution { .. } => "no_solution",
        Answer::Identity(_) => "identity",
        Answer::Diverges { .. } => "diverges",
        _ => match answer_kind(answer) {
            Some(kind) => ExpectedOutcome::Solved(kind).slug(),
            None => "unknown",
        },
    }
}

fn check_rendered(view: &RenderedView<'_>, expected_alts: usize) -> Result<(), OracleMismatch> {
    if view.ru_alts.len() != expected_alts || view.en_alts.len() != expected_alts {
        return Err(mismatch(
            MismatchCode::StepParity,
            format!(
                "expected {expected_alts} alts, got ru={} en={}",
                view.ru_alts.len(),
                view.en_alts.len()
            ),
        ));
    }
    check_card_pair(&view.ru, &view.en, "primary")?;
    view.ru_alts
        .iter()
        .zip(&view.en_alts)
        .enumerate()
        .try_for_each(|(i, (ru, en))| check_card_pair(ru, en, &format!("alt #{i}")))
}

fn check_card_pair(
    ru: &RenderedCard<'_>,
    en: &RenderedCard<'_>,
    label: &str,
) -> Result<(), OracleMismatch> {
    if ru.steps.len() != en.steps.len() {
        return Err(mismatch(
            MismatchCode::StepParity,
            format!(
                "{label}: ru {} steps vs en {}",
                ru.steps.len(),
                en.steps.len()
            ),
        ));
    }
    let steps = ru.steps.iter().chain(&en.steps);
    if let Some(pos) = steps.clone().position(|text| text.trim().is_empty()) {
        return Err(mismatch(
            MismatchCode::EmptyStep,
            format!("{label}: step #{pos}"),
        ));
    }
    let answers = [ru.answer, en.answer];
    if answers
        .iter()
        .any(|a| a.trim().is_empty() || a.contains("NaN"))
    {
        return Err(mismatch(MismatchCode::NanAnswer, format!("{answers:?}")));
    }
    Ok(())
}
