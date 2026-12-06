//! End-to-end execution: parse, solve, verify, RU+EN render, and independent oracle check.

use std::collections::BTreeSet;
use std::time::Instant;

use math_core::ast::{Answer, Solution, Step};
use math_core::{
    Confidence, MethodId, Unsupported, parse_protocol, solve, to_expr_for_solve, verify,
};
use math_steps::{DidacticSolution, Locale, StepCard, render_solution, render_unsupported};

pub use crate::inspect_dto::{AlternativeJson, AuditOutcome, InspectionReport, StepJson};
use crate::inspect_dto::{alt_to_json, conf_slug, failed_report, locale_slug, step_to_json};
use crate::oracle_check::{Observed, OracleMismatch, RenderedCard, RenderedView, check_case};
use crate::registry::{build_family, find_family};
use crate::truth::{BuiltCase, ExpectedOutcome};
use crate::types::{GeneratedProblem, MeasuredComplexity};

const SLOW_THRESHOLD_US: u64 = 20_000;

/// Reconstructs the planted [`BuiltCase`] for `problem` and runs full inspection.
#[must_use]
pub fn inspect_problem(problem: GeneratedProblem, locale: Locale) -> InspectionReport {
    let built = find_family(problem.family_id)
        .and_then(|spec| {
            build_family(
                spec,
                problem.local_seed,
                problem.scale_bps,
                problem.var,
                problem.seed,
            )
            .ok()
        })
        .map(|(_, b)| b);
    match built {
        Some(case) => inspect_case(problem, &case, locale),
        None => failed_report(
            problem,
            locale,
            "oracle_failed",
            MeasuredComplexity::default(),
            false,
            None,
            None,
            "unknown family_id during rebuild".to_owned(),
            vec!["oracle-failed"],
        ),
    }
}

/// Parses, solves, verifies, renders RU+EN, and checks `built` with the independent oracle.
#[must_use]
pub fn inspect_case(
    problem: GeneratedProblem,
    built: &BuiltCase,
    locale: Locale,
) -> InspectionReport {
    audit_case(problem, built, locale).report
}

/// Like [`inspect_case`], also returning all observed `MethodId` and `RuleId` hits.
#[must_use]
pub fn audit_case(problem: GeneratedProblem, built: &BuiltCase, locale: Locale) -> AuditOutcome {
    // Decide Pending strictly from the planted expectation so no solvable family
    // can bypass solve() by claiming Pending; Tier::T7 has been solvable since M4.
    // A non-empty protocol with a Pending expectation is a forged bypass attempt.
    if built.expected == ExpectedOutcome::Pending {
        let observed = if built.protocol.is_empty() {
            Observed::Pending
        } else {
            Observed::ParseError
        };
        let oracle = check_case(built, &observed);
        return empty_audit(pending_report(problem, locale, oracle.err()));
    }
    let started = Instant::now();
    let expr = match parse_protocol(&problem.protocol).and_then(|n| to_expr_for_solve(&n)) {
        Ok(e) => e,
        Err(err) => {
            let us = started.elapsed().as_micros() as u64;
            let mismatch = check_case(built, &Observed::ParseError).err();
            let cx = MeasuredComplexity {
                elapsed_us: us,
                ..MeasuredComplexity::default()
            };
            return empty_audit(failed_report(
                problem,
                locale,
                "parse_error",
                cx,
                false,
                mismatch,
                None,
                format!("{err:?}"),
                vec!["parse-error"],
            ));
        }
    };
    let expr_nodes = expr.node_count();
    let solved = solve(&expr, &problem.opts.to_core_opts());
    let elapsed_us = started.elapsed().as_micros() as u64;
    match solved {
        Ok(sol) => build_solved_outcome(problem, built, &sol, expr_nodes, elapsed_us, locale),
        Err(err) => build_unsupported_outcome(problem, built, &err, expr_nodes, elapsed_us, locale),
    }
}

fn empty_audit(report: InspectionReport) -> AuditOutcome {
    AuditOutcome {
        report,
        methods: Vec::new(),
        rules: BTreeSet::new(),
    }
}

fn build_unsupported_outcome(
    problem: GeneratedProblem,
    built: &BuiltCase,
    unsupported: &Unsupported,
    expr_nodes: usize,
    elapsed_us: u64,
    locale: Locale,
) -> AuditOutcome {
    let oracle = check_case(built, &Observed::Unsupported(unsupported));
    let localized = render_unsupported(unsupported, locale);
    let mut flags = vec![if oracle.is_ok() {
        "expected-out-of-scope"
    } else {
        "unsupported"
    }];
    if elapsed_us >= SLOW_THRESHOLD_US {
        flags.push("slow");
    }
    let cx = MeasuredComplexity {
        expr_nodes,
        elapsed_us,
        ..MeasuredComplexity::default()
    };
    let status = if oracle.is_ok() {
        "out_of_scope"
    } else {
        "oracle_failed"
    };
    empty_audit(failed_report(
        problem,
        locale,
        status,
        cx,
        oracle.is_ok(),
        oracle.err(),
        Some(localized),
        format!("{unsupported:?}"),
        flags,
    ))
}

fn build_solved_outcome(
    problem: GeneratedProblem,
    built: &BuiltCase,
    solution: &Solution,
    expr_nodes: usize,
    elapsed_us: u64,
    locale: Locale,
) -> AuditOutcome {
    let verify_passed = verify(solution).passed();
    let methods = collect_methods(solution);
    let rules = collect_rules(solution);
    let complexity = MeasuredComplexity {
        expr_nodes,
        step_count: solution.steps.len(),
        distinct_rules: rules.len(),
        elapsed_us,
    };
    let (ru, en) = match (
        render_solution(solution, Locale::Ru),
        render_solution(solution, Locale::En),
    ) {
        (Ok(ru), Ok(en)) => (ru, en),
        (Err(err), _) | (_, Err(err)) => {
            let report = failed_report(
                problem,
                locale,
                "render_error",
                complexity,
                false,
                None,
                None,
                err.to_string(),
                vec!["render-error"],
            );
            return AuditOutcome {
                report,
                methods,
                rules,
            };
        }
    };
    let rendered = build_rendered_view(&ru, &en);
    let oracle = check_case(built, &Observed::Solved { solution, rendered });
    let card = if locale == Locale::Ru { ru } else { en };
    let report = assemble_solved_report(problem, locale, card, verify_passed, oracle, complexity);
    AuditOutcome {
        report,
        methods,
        rules,
    }
}

fn assemble_solved_report(
    problem: GeneratedProblem,
    locale: Locale,
    card: DidacticSolution,
    verify_passed: bool,
    oracle: Result<(), OracleMismatch>,
    complexity: MeasuredComplexity,
) -> InspectionReport {
    let oracle_passed = oracle.is_ok();
    let mut flags = Vec::new();
    if !verify_passed {
        flags.push("verify-failed");
    }
    if !oracle_passed {
        flags.push("oracle-failed");
    }
    if card.confidence == Confidence::Numeric {
        flags.push("numeric-only");
    }
    if card.steps.len() <= 1 {
        flags.push("few-steps");
    }
    if complexity.elapsed_us >= SLOW_THRESHOLD_US {
        flags.push("slow");
    }
    let status = if !verify_passed {
        "verify_failed"
    } else if !oracle_passed {
        "oracle_failed"
    } else {
        "ok"
    };
    InspectionReport {
        locale: locale_slug(locale),
        problem,
        status,
        method: Some(card.method_id.as_str()),
        method_label: Some(card.method_label),
        confidence: Some(conf_slug(card.confidence)),
        confidence_label: Some(card.confidence_label),
        verify_passed,
        oracle_passed,
        oracle_mismatch: oracle.err(),
        step_count: card.steps.len(),
        elapsed_us: complexity.elapsed_us,
        complexity,
        answer: Some(card.answer),
        domain: (!card.domain.is_empty()).then_some(card.domain),
        steps: card.steps.iter().map(step_to_json).collect(),
        alternatives: card.alternatives.iter().map(alt_to_json).collect(),
        error_localized: None,
        error_raw: None,
        interesting_flags: flags,
    }
}

fn build_rendered_view<'a>(ru: &'a DidacticSolution, en: &'a DidacticSolution) -> RenderedView<'a> {
    let to_card = |steps: &'a [StepCard], answer: &'a str| RenderedCard {
        steps: steps.iter().map(|s| s.text.as_str()).collect(),
        answer,
    };
    RenderedView {
        ru: to_card(&ru.steps, &ru.answer),
        en: to_card(&en.steps, &en.answer),
        ru_alts: ru
            .alternatives
            .iter()
            .map(|a| to_card(&a.steps, &a.answer))
            .collect(),
        en_alts: en
            .alternatives
            .iter()
            .map(|a| to_card(&a.steps, &a.answer))
            .collect(),
    }
}

fn collect_methods(solution: &Solution) -> Vec<MethodId> {
    let mut out = Vec::with_capacity(1 + solution.alternatives.len());
    out.push(solution.method);
    out.extend(solution.alternatives.iter().map(|a| a.method));
    out
}

fn collect_rules(solution: &Solution) -> BTreeSet<String> {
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
    }
}

fn push_answer_rules(answer: &Answer, rules: &mut BTreeSet<String>) {
    if let Answer::Conditional { branches } = answer {
        for branch in branches {
            push_step_rules(&branch.steps, rules);
        }
    }
}

fn pending_report(
    problem: GeneratedProblem,
    locale: Locale,
    mismatch: Option<OracleMismatch>,
) -> InspectionReport {
    let msg = match locale {
        Locale::Ru => "Уровень ожидает решения и зарезервирован для будущих этапов.",
        Locale::En => "Tier is pending and reserved for future milestones.",
        _ => "Tier is pending and reserved for future milestones.",
    };
    let passed = mismatch.is_none();
    failed_report(
        problem,
        locale,
        if passed {
            "m4_pending"
        } else {
            "oracle_failed"
        },
        MeasuredComplexity::default(),
        passed,
        mismatch,
        Some(msg.to_owned()),
        "M4Pending".to_owned(),
        vec!["m4-pending"],
    )
}
