//! Contract tests for the v2 didactic rendering surface.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::AnalysisMode;
use math_core::display_ast::expr_to_display;
use math_core::{
    Answer, Confidence, Expr, MethodId, Opts, Report, Solution, StepKind, SymbolId, parse_protocol,
    solve_with_report, to_expr,
};
use math_steps::{
    DidacticSolution, Locale, TextSpan, TheoryCatalog, render_preview_with_report,
    render_solution_with_report,
};

const NUMERIC_LIMIT: &str = "{lim({inf},{(1+frac({1},{x}))^x})}";
const QUADRATIC: &str = "{x^2-5x+6=0}";
const LINEAR: &str = "{2x+3=7}";

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> (Solution, Report) {
    solve_with_report(&expr(input), opts).unwrap()
}

fn render(input: &str, opts: &Opts, locale: Locale) -> DidacticSolution {
    let (solution, report) = solved(input, opts);
    render_solution_with_report(&solution, &report, locale).unwrap()
}

#[test]
fn numeric_passing_solution_and_steps_are_verified() {
    let (solution, report) = solved(NUMERIC_LIMIT, &Opts::new());
    assert_eq!(solution.confidence, Confidence::Numeric);
    assert!(
        report.passed(),
        "the numeric solution must pass verification"
    );
    for locale in [Locale::En, Locale::Ru] {
        let card = render_solution_with_report(&solution, &report, locale).unwrap();
        assert!(
            card.verified,
            "a passing report marks the solution verified"
        );
        assert_eq!(card.confidence, Confidence::Numeric);
        let label = card.confidence_label.to_lowercase();
        assert!(!label.contains("proved") && !label.contains("доказано"));
        assert!(!card.steps.is_empty());
        for step in &card.steps {
            assert!(step.verified, "passing step reports mark steps verified");
        }
    }
}

#[test]
fn preview_matches_answer_fields_and_skips_details() {
    for locale in [Locale::En, Locale::Ru] {
        let (solution, report) = solved(QUADRATIC, &Opts::new());
        let full = render_solution_with_report(&solution, &report, locale).unwrap();
        let preview = render_preview_with_report(&solution, &report, locale).unwrap();
        assert!(preview.steps.is_empty());
        assert!(preview.alternatives.is_empty());
        assert!(preview.branches.is_empty());
        assert!(preview.theory_cards.is_empty());
        assert!(preview.structured_sections.is_empty());
        assert_eq!(preview.answer, full.answer);
        assert_eq!(preview.answer_spans, full.answer_spans);
        assert_eq!(preview.domain, full.domain);
        assert_eq!(preview.verified, full.verified);
        assert_eq!(preview.confidence, full.confidence);
        assert_eq!(
            preview.alternative_eligible_count,
            full.alternative_eligible_count
        );
    }
}

#[test]
fn conclusion_summaries_are_never_empty_and_leak_no_placeholders() {
    for locale in [Locale::En, Locale::Ru] {
        let card = render(LINEAR, &Opts::new(), locale);
        let mut conclusions = 0;
        for step in &card.steps {
            if step.kind != StepKind::Conclusion {
                continue;
            }
            conclusions += 1;
            assert!(
                !step.summary_spans.is_empty(),
                "conclusion cards always carry a summary"
            );
            for span in step.title_spans.iter().chain(&step.summary_spans) {
                if let TextSpan::Text { text } = span {
                    assert!(!text.contains("ARG"), "placeholder leak: {text}");
                }
            }
        }
        assert!(conclusions > 0, "expected a conclusion step");
    }
}

fn summary_skeleton(spans: &[TextSpan]) -> String {
    spans
        .iter()
        .map(|span| match span {
            TextSpan::Text { text } => text.clone(),
            TextSpan::Math { .. } => "#".to_owned(),
        })
        .collect()
}

#[test]
fn quadratic_conclusion_summaries_derive_from_details() {
    let opts = Opts::new().with_method(MethodId::QuadraticFormula);
    for locale in [Locale::En, Locale::Ru] {
        let card = render(QUADRATIC, &opts, locale);
        let identify = card
            .steps
            .iter()
            .find(|step| step.rule_id == "quad_identify_coeffs")
            .expect("identify step");
        assert_eq!(summary_skeleton(&identify.summary_spans), "#, #, #");
        let discriminant = card
            .steps
            .iter()
            .find(|step| step.rule_id == "quad_discriminant")
            .expect("discriminant step");
        let summary = summary_skeleton(&discriminant.summary_spans);
        assert!(summary.starts_with("# ("), "{summary}");
        assert!(
            matches!(
                discriminant.summary_spans.first(),
                Some(TextSpan::Math { display })
                    if matches!(display.node, math_core::display_ast::DisplayNodeKind::Rel { op: math_core::display_ast::RelOpDto::Gt, .. })
            ),
            "expected TeX inequality D = 1 > 0: {:?}",
            discriminant.summary_spans
        );
    }
}

#[test]
fn theory_cards_are_deduplicated_and_never_substituted() {
    let (solution, report) = solved(LINEAR, &Opts::new());
    let card = render_solution_with_report(&solution, &report, Locale::En).unwrap();
    assert!(!card.theory_cards.is_empty());
    assert!(card.theory_cards.len() <= card.steps.len());
    let builtin = TheoryCatalog::builtin();
    for (rule_id, theory) in &card.theory_cards {
        assert_eq!(builtin.get(rule_id), Some(theory), "cards stay unmutated");
        assert!(!theory.formula.is_empty());
        assert!(
            !theory.formula.contains("ARG"),
            "theory formulas stay generic without placeholders"
        );
        assert!(!theory.formula_spans_en.is_empty());
        assert!(!theory.formula_spans_ru.is_empty());
        assert!(
            card.steps
                .iter()
                .any(|step| step.why_id.as_deref() == Some(rule_id.as_str())),
            "every cached card is referenced by a step"
        );
    }
}

#[test]
fn structured_sections_render_for_m4_answers() {
    let cases = [
        (
            "{x^2+y^2-1=0}",
            Opts::new().with_analysis_mode(AnalysisMode::ConicSection),
            "conic",
        ),
        (
            "{x^2-2*x+1}",
            Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties),
            "function",
        ),
        (
            "{1+imag({})}",
            Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar),
            "complex",
        ),
    ];
    for (input, opts, id) in cases {
        let card = render(input, &opts, Locale::En);
        let section = card
            .structured_sections
            .iter()
            .find(|section| section.id == id)
            .unwrap_or_else(|| panic!("missing {id} section"));
        assert!(!section.title.is_empty());
        assert!(!section.rows.is_empty());
        for row in &section.rows {
            assert!(!row.label.is_empty());
            assert!(!row.value_spans.is_empty());
        }
    }
}

#[test]
fn parametric_answer_renders_branch_cards() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (solution, report) = solved("{a*x=b}", &opts);
    assert!(matches!(solution.answer, Answer::Conditional { .. }));
    let card = render_solution_with_report(&solution, &report, Locale::En).unwrap();
    assert!(!card.branches.is_empty());
    let expected: usize = card.steps.len()
        + card
            .branches
            .iter()
            .map(|branch| branch.steps.len())
            .sum::<usize>();
    assert_eq!(card.verified_step_count, expected);
    for branch in &card.branches {
        assert!(!branch.condition_spans.is_empty());
        assert!(!branch.answer_spans.is_empty());
        assert!(!branch.domain.is_empty());
    }
    let ru = render_solution_with_report(&solution, &report, Locale::Ru).unwrap();
    assert!(!ru.branches.is_empty());
}

#[test]
fn root_set_sorts_numerically_in_answer_and_spans() {
    let card = render("{2*x^2+3*x-5=0}", &Opts::new(), Locale::En);
    assert_eq!(card.answer, "-5/2, 1");
    let expected = [
        TextSpan::math(expr_to_display(&Expr::rat(-5, 2))),
        TextSpan::text(", "),
        TextSpan::math(expr_to_display(&Expr::int(1))),
    ];
    assert_eq!(card.answer_spans, expected);
}
