//! End-to-end regression gate verifying 100% "Why?" theory coverage and zero
//! plaintext ASCII math leaks across the 144-fixture corpus, built-in examples,
//! and representative M4 analysis modes in both English and Russian.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::{BTreeMap, BTreeSet};

use math_core::ast::AnalysisMode;
use math_core::{Opts, SymbolId, parse_protocol, solve_with_report, to_expr};
use math_steps::{
    AlternativeCard, CaseItemCard, ConditionalBranchCard, DidacticSolution, Locale,
    PropertySection, StepCard, StepDetailCard, TextSpan, TheoryCard, render_solution_with_report,
};
use serde::Deserialize;

const CORPUS_JSON: &str = include_str!("../../math-core/tests/fixtures/inputs_144.json");

const BUILTIN_EXAMPLES: &[(&str, &str)] = &[
    ("builtin_quad", "{x^2-5x+6=0}"),
    (
        "builtin_compare",
        "{function({compare_real},{root2({2})},{frac({3},{2})})}",
    ),
    (
        "builtin_nested_frac",
        "{frac({root({3},{frac({16},{2})})},{2})}",
    ),
    (
        "builtin_sys3",
        "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}",
    ),
    ("builtin_param_ineq", "{x^2>a}"),
    ("builtin_rad4", "{root({4},{x})=2}"),
    ("builtin_quad_ineq", "{x^2-5x+6<0}"),
    ("builtin_cubic", "{x^3-1=0}"),
    ("builtin_frac_add", "{frac({2},{3})+frac({5},{6})}"),
    ("builtin_mixed_add", "{mfrac({2},{1},{3})+frac({1},{6})}"),
];

#[derive(Deserialize)]
struct CorpusFixture {
    id: String,
    proto: String,
}

#[derive(Default)]
struct AuditReport {
    missing_why: BTreeSet<String>,
    leaks: Vec<String>,
}

const FORBIDDEN_PLAIN_TOKENS: &[&str] = &[
    "^",
    "!=",
    ">=",
    "<=",
    "sqrt(",
    "frac(",
    "det(",
    "C1*",
    "mat_row",
    "ARG",
    "x-intercepts",
    "graph samples",
    "действительные числа",
    "комплексные числа",
    "целые числа",
];

fn check_spans(ctx: &str, spans: &[TextSpan], report: &mut AuditReport) {
    for span in spans {
        if let TextSpan::Text { text } = span {
            for token in FORBIDDEN_PLAIN_TOKENS {
                if text.contains(token) {
                    report
                        .leaks
                        .push(format!("{ctx}: forbidden token `{token}` in `{text}`"));
                }
            }
        }
    }
}

const TRIVIAL_NO_WHY_RULES: &[&str] = &[
    "quad_identify_coeffs",
    "kernel_identify_coeffs",
    "kernel_unsupported",
    "kernel_final_canonical",
    "kernel_eval_exact_arith",
    "add",
    "sub",
    "mul",
    "div",
    "kernel_normalize_expr",
    "kernel_normalize_sides",
    "kernel_verify_answer",
    "system_augment",
    "system_extract",
];

fn is_trivial_no_why(step: &StepCard) -> bool {
    if matches!(
        step.explain_key.as_str(),
        "compare_real_exact" | "eval_where_conditions"
    ) {
        return false;
    }
    TRIVIAL_NO_WHY_RULES.contains(&step.rule_id.as_str())
        || TRIVIAL_NO_WHY_RULES.contains(&step.explain_key.as_str())
}

fn audit_step(
    ctx: &str,
    step: &StepCard,
    theory_cards: &BTreeMap<String, TheoryCard>,
    report: &mut AuditReport,
) {
    if is_trivial_no_why(step) {
        if let Some(id) = &step.why_id {
            report.missing_why.insert(format!(
                "{ctx} trivial rule={} explain={} unexpectedly emitted why_id={id}",
                step.rule_id, step.explain_key
            ));
        }
    } else {
        match &step.why_id {
            Some(id) if theory_cards.contains_key(id) => {}
            Some(id) => {
                report.missing_why.insert(format!(
                    "{ctx} rule={} explain={} missing_map_id={id}",
                    step.rule_id, step.explain_key
                ));
            }
            None => {
                report.missing_why.insert(format!(
                    "{ctx} rule={} explain={} why_id=None",
                    step.rule_id, step.explain_key
                ));
            }
        }
    }
    check_spans(&format!("{ctx}.title"), &step.title_spans, report);
    check_spans(&format!("{ctx}.summary"), &step.summary_spans, report);
    if let Some(detail) = &step.detail {
        audit_detail(ctx, detail, theory_cards, report);
    }
    for (idx, sub) in step.substeps.iter().enumerate() {
        audit_step(&format!("{ctx}.sub[{idx}]"), sub, theory_cards, report);
    }
}

fn audit_detail(
    ctx: &str,
    detail: &StepDetailCard,
    theory_cards: &BTreeMap<String, TheoryCard>,
    report: &mut AuditReport,
) {
    match detail {
        StepDetailCard::SubProof { proof } => {
            check_spans(&format!("{ctx}.subproof.ans"), &proof.answer_spans, report);
            check_spans(&format!("{ctx}.subproof.dom"), &proof.domain_spans, report);
            for (idx, s) in proof.steps.iter().enumerate() {
                audit_step(
                    &format!("{ctx}.subproof.step[{idx}]"),
                    s,
                    theory_cards,
                    report,
                );
            }
        }
        StepDetailCard::CaseSplit { items, .. } => {
            for (idx, item) in items.iter().enumerate() {
                audit_case_item(&format!("{ctx}.case[{idx}]"), item, theory_cards, report);
            }
        }
        _ => {}
    }
}

fn audit_case_item(
    ctx: &str,
    item: &CaseItemCard,
    theory_cards: &BTreeMap<String, TheoryCard>,
    report: &mut AuditReport,
) {
    match item {
        CaseItemCard::Branch { subproof, .. } => {
            check_spans(&format!("{ctx}.ans"), &subproof.answer_spans, report);
            check_spans(&format!("{ctx}.dom"), &subproof.domain_spans, report);
            for (idx, s) in subproof.steps.iter().enumerate() {
                audit_step(&format!("{ctx}.step[{idx}]"), s, theory_cards, report);
            }
        }
        CaseItemCard::Group { guard, children } => {
            check_spans(&format!("{ctx}.guard"), guard, report);
            for (idx, child) in children.iter().enumerate() {
                audit_case_item(&format!("{ctx}.child[{idx}]"), child, theory_cards, report);
            }
        }
        CaseItemCard::ConditionalLeaf { .. } => {}
    }
}

fn audit_branches(
    ctx: &str,
    branches: &[ConditionalBranchCard],
    theory_cards: &BTreeMap<String, TheoryCard>,
    report: &mut AuditReport,
) {
    for (bidx, branch) in branches.iter().enumerate() {
        let bctx = format!("{ctx}.branch[{bidx}]");
        check_spans(&format!("{bctx}.cond"), &branch.condition_spans, report);
        check_spans(&format!("{bctx}.ans"), &branch.answer_spans, report);
        check_spans(&format!("{bctx}.dom"), &branch.domain_spans, report);
        for (sidx, step) in branch.steps.iter().enumerate() {
            audit_step(&format!("{bctx}.step[{sidx}]"), step, theory_cards, report);
        }
    }
}

fn audit_sections(ctx: &str, sections: &[PropertySection], report: &mut AuditReport) {
    for section in sections {
        for row in &section.rows {
            check_spans(
                &format!("{ctx}.sec.{}.{}", section.id, row.label),
                &row.value_spans,
                report,
            );
        }
    }
}

fn audit_alternative(
    ctx: &str,
    alt: &AlternativeCard,
    theory_cards: &BTreeMap<String, TheoryCard>,
    report: &mut AuditReport,
) {
    check_spans(&format!("{ctx}.answer"), &alt.answer_spans, report);
    check_spans(&format!("{ctx}.domain"), &alt.domain_spans, report);
    for (sidx, step) in alt.steps.iter().enumerate() {
        audit_step(&format!("{ctx}.step[{sidx}]"), step, theory_cards, report);
    }
    audit_branches(ctx, &alt.branches, theory_cards, report);
    audit_sections(ctx, &alt.structured_sections, report);
}

fn audit_theory_map(
    ctx: &str,
    theory_cards: &BTreeMap<String, TheoryCard>,
    report: &mut AuditReport,
) {
    for (id, theory) in theory_cards {
        check_spans(
            &format!("{ctx}.t.{id}.f_en"),
            &theory.formula_spans_en,
            report,
        );
        check_spans(
            &format!("{ctx}.t.{id}.f_ru"),
            &theory.formula_spans_ru,
            report,
        );
        check_spans(&format!("{ctx}.t.{id}.t_en"), &theory.text_spans_en, report);
        check_spans(&format!("{ctx}.t.{id}.t_ru"), &theory.text_spans_ru, report);
        check_spans(
            &format!("{ctx}.t.{id}.e_en"),
            &theory.example_after_spans_en,
            report,
        );
        check_spans(
            &format!("{ctx}.t.{id}.e_ru"),
            &theory.example_after_spans_ru,
            report,
        );
    }
}

fn audit_solution(label: &str, card: &DidacticSolution, report: &mut AuditReport) {
    check_spans(&format!("{label}.answer"), &card.answer_spans, report);
    check_spans(&format!("{label}.domain"), &card.domain_spans, report);
    for (idx, step) in card.steps.iter().enumerate() {
        audit_step(
            &format!("{label}.step[{idx}]"),
            step,
            &card.theory_cards,
            report,
        );
    }
    audit_branches(label, &card.branches, &card.theory_cards, report);
    audit_sections(label, &card.structured_sections, report);
    for (aidx, alt) in card.alternatives.iter().enumerate() {
        audit_alternative(
            &format!("{label}.alt[{aidx}]"),
            alt,
            &card.theory_cards,
            report,
        );
    }
    audit_theory_map(label, &card.theory_cards, report);
}

fn solve_and_audit(id: &str, proto: &str, opts: &Opts, report: &mut AuditReport) -> bool {
    let Ok(parsed) = parse_protocol(proto) else {
        return false;
    };
    let Ok(expr) = to_expr(&parsed) else {
        return false;
    };
    let solved = solve_with_report(&expr, opts).or_else(|_| {
        let with_x = opts.clone().with_target_var(SymbolId::new("x"));
        solve_with_report(&expr, &with_x)
    });
    let Ok((solution, ver_report)) = solved else {
        return false;
    };
    for locale in [Locale::En, Locale::Ru] {
        let card = render_solution_with_report(&solution, &ver_report, locale)
            .unwrap_or_else(|err| panic!("{id} ({locale:?}): render failed: {err}"));
        audit_solution(&format!("{id}({locale:?})"), &card, report);
    }
    true
}

fn m4_cases() -> Vec<(&'static str, &'static str, Opts)> {
    vec![
        (
            "m4_conic_hyp",
            "{x^2/4-y^2/9=1}",
            Opts::new().with_analysis_mode(AnalysisMode::ConicSection),
        ),
        (
            "m4_conic_ell",
            "{x^2/9+y^2/4=1}",
            Opts::new().with_analysis_mode(AnalysisMode::ConicSection),
        ),
        (
            "m4_func_rat",
            "{frac({x^2+1},{x-1})}",
            Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties),
        ),
        (
            "m4_func_quad",
            "{x^2-4}",
            Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties),
        ),
        (
            "m4_complex_polar",
            "{1+imag({})}",
            Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar),
        ),
        (
            "m4_quad_complex",
            "{x^2+2x+5=0}",
            Opts::new().with_allow_complex(true),
        ),
        (
            "m4_lim_00",
            "{lim({0},{frac({sin({x})},{x})})}",
            Opts::new(),
        ),
        (
            "m4_lim_1inf",
            "{lim({inf},{(1+frac({1},{x}))^x})}",
            Opts::new(),
        ),
    ]
}

#[test]
fn corpus_builtins_and_m4_have_complete_why_coverage_and_no_plaintext_leaks() {
    let fixtures: Vec<CorpusFixture> =
        serde_json::from_str(CORPUS_JSON).expect("inputs_144.json must parse");
    let mut report = AuditReport::default();
    let solved_count = fixtures
        .iter()
        .filter(|fixture| solve_and_audit(&fixture.id, &fixture.proto, &Opts::new(), &mut report))
        .count();

    for (id, proto) in BUILTIN_EXAMPLES {
        assert!(
            solve_and_audit(id, proto, &Opts::new(), &mut report),
            "builtin example `{id}` failed to solve"
        );
    }
    for (id, proto, opts) in m4_cases() {
        assert!(
            solve_and_audit(id, proto, &opts, &mut report),
            "M4 case `{id}` failed to solve"
        );
    }

    assert!(
        solved_count >= 90,
        "expected >= 90 solved corpus fixtures, got {solved_count}"
    );
    assert!(
        report.missing_why.is_empty(),
        "steps missing theory cards ({}):\n{}",
        report.missing_why.len(),
        report
            .missing_why
            .into_iter()
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        report.leaks.is_empty(),
        "plaintext ASCII math leaks ({}):\n{}",
        report.leaks.len(),
        report.leaks.join("\n")
    );
}
