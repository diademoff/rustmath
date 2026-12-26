//! New school-algebra routes must render real solutions in every UI locale.
mod common;

use std::collections::{BTreeMap, BTreeSet};

use math_core::{Opts, SymbolId, parse_protocol, solve_with_report, to_expr_for_solve};
use math_steps::{Catalog, Locale, StepDetailCard, TextSpan, render_solution_with_report};

const LOCALES: [(Locale, &str); 8] = [
    (Locale::En, " or "),
    (Locale::Ru, " или "),
    (Locale::Es, " o "),
    (Locale::Fr, " ou "),
    (Locale::De, " oder "),
    (Locale::Ar, " أو "),
    (Locale::Zh, " 或 "),
    (Locale::Pt, " ou "),
];

#[test]
fn school_rules_have_translated_titles_explanations_and_typeset_examples()
-> Result<(), Box<dyn std::error::Error>> {
    let catalog = Catalog::embedded()?;
    for (data, count) in [
        (include_str!("../data/school/explanations.json"), 16),
        (include_str!("../data/school_trig/explanations.json"), 10),
        (include_str!("../data/school_systems/explanations.json"), 19),
        (include_str!("../data/school_exact/explanations.json"), 11),
        (
            include_str!("../data/school_parameters/explanations.json"),
            21,
        ),
    ] {
        let keys: BTreeMap<String, serde_json::Value> = serde_json::from_str(data)?;
        assert_eq!(keys.len(), count);
        for key in keys.keys() {
            if key.starts_with("method_") {
                let titles = LOCALES
                    .map(|(locale, _)| catalog.render(key, &[], locale))
                    .into_iter()
                    .collect::<Result<BTreeSet<_>, _>>()?;
                assert_eq!(titles.len(), LOCALES.len());
            } else {
                check_school_card(&catalog, key)?;
            }
        }
    }
    Ok(())
}

#[test]
fn finite_parameter_sets_name_the_target_in_preview_answer_and_summary()
-> Result<(), Box<dyn std::error::Error>> {
    use math_core::{Confidence, MethodId, Obligation, Report, RuleId, Step, StepReport};
    use math_steps::render_preview_with_report;

    // The catalog can be built independently of the parameter solver.
    let node = parse_protocol("{a+1=0}").map_err(|e| e.to_string())?;
    let input = to_expr_for_solve(&node).map_err(|e| e.to_string())?;
    let (mut solution, _) =
        solve_with_report(&input, &Opts::new()).map_err(|e| format!("{e:?}"))?;
    let query = "{function({card_set},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{(1+a)*x^2+3*a*x-1=0})})=1}";
    let node = parse_protocol(query).map_err(|e| e.to_string())?;
    solution.problem = to_expr_for_solve(&node).map_err(|e| e.to_string())?;
    solution.method = MethodId::InequalityParametric;
    let rule = RuleId::new("param_v43_quad_solve");
    solution.steps = vec![Step::conclusion(
        rule.clone(),
        solution.problem.clone(),
        solution.problem.clone(),
        Obligation::DomainFilter { discarded: vec![] },
        Confidence::Proved,
        vec![],
    )];
    let report = Report::new(
        vec![StepReport::new(0, rule, Some(Confidence::Proved))],
        vec![],
    );
    let catalog = Catalog::embedded()?;
    for (locale, _) in LOCALES {
        let view = render_solution_with_report(&solution, &report, locale)?;
        let preview = render_preview_with_report(&solution, &report, locale)?;
        assert_eq!(
            view.method_label,
            catalog.render("method_quantified_parameter", &[], locale)?
        );
        assert_eq!(view.steps[0].explain_key, "quantifier_cardinality");
        assert_eq!(
            view.steps[0].why_id.as_deref(),
            Some("quantifier_cardinality")
        );
        assert_eq!(view.answer, "a = -1");
        assert_eq!(preview.answer, view.answer);
        assert_eq!(preview.answer_spans, view.answer_spans);
        assert_eq!(view.steps[0].summary_spans, view.answer_spans);
        assert!(
            matches!(&view.steps[0].detail, Some(StepDetailCard::Calculations { lines }) if lines.len() == 4)
        );
    }
    Ok(())
}

#[test]
fn comparison_keeps_its_own_explanation_on_the_shared_arithmetic_route() {
    let problem = "{function({compare_real},{root2({2})},{frac({3},{2})})}";
    for (locale, _) in LOCALES {
        let view = common::render(problem, locale);
        let step = &view.steps[view.steps.len() - 1];
        assert_eq!(step.rule_id, "kernel_eval_exact_arith");
        assert_eq!(step.explain_key, "compare_real_exact");
        assert_eq!(step.why_id.as_deref(), Some("compare_real_exact"));
        assert!(!step.text.contains("ARG"));
    }
}

#[test]
fn worked_calculations_preserve_the_verified_confidence() -> Result<(), Box<dyn std::error::Error>>
{
    let node = parse_protocol("{root2({1-cos({2*x})})=sin({2*x})}").map_err(|e| e.to_string())?;
    let input = to_expr_for_solve(&node).map_err(|e| e.to_string())?;
    let (solution, mut report) =
        solve_with_report(&input, &Opts::new()).map_err(|e| format!("{e:?}"))?;
    let render =
        |report: &math_core::Report| render_solution_with_report(&solution, report, Locale::Ar);
    let view = render(&report)?;
    let Some(StepDetailCard::Calculations { lines }) = &view.steps[0].detail else {
        return Err("missing sine guard".into());
    };
    assert!(lines.len() >= 4);
    let confidence = solution.steps[0].confidence;
    assert!(lines.iter().all(|l| l.confidence == confidence));
    report.step_reports[0].confidence = None;
    assert!(render(&report)?.steps[0].detail.is_none());
    report.step_reports[0].confidence = Some(confidence);
    report.step_reports[0].rule = math_core::RuleId::new("trig_eq_basic");
    assert!(render(&report)?.steps[0].detail.is_none());
    report.step_reports.clear();
    assert!(render(&report)?.steps[0].detail.is_none());
    Ok(())
}

fn check_school_card(catalog: &Catalog, key: &str) -> Result<(), Box<dyn std::error::Error>> {
    let card = catalog.theory_card(key).ok_or_else(|| key.to_owned())?;
    let mut titles = BTreeSet::new();
    let mut prose = BTreeSet::new();
    for (locale, _) in LOCALES {
        let title = catalog.render(key, &[], locale)?;
        assert!(!title.is_empty() && !title.contains("ARG"));
        assert!(titles.insert(title), "{key} {locale:?}");
        let text = card.explanation(locale);
        assert!(!text.is_empty() && prose.insert(text), "{key} {locale:?}");
        for spans in [card.formula_spans(locale), card.example_after_spans(locale)] {
            assert!(spans.iter().any(|s| matches!(s, TextSpan::Math { .. })));
        }
        if locale == Locale::Ar {
            assert!(text.contains(|c| ('\u{0600}'..='\u{06ff}').contains(&c)));
            assert!(
                !text.contains(|c: char| c.is_ascii_alphabetic()),
                "{key}: {text}"
            );
        }
    }
    Ok(())
}

#[test]
fn alternatives_and_coordinates_have_distinct_separators_in_text_and_math() {
    let input = "{system({=({sin({x})+tan({y})},{0})},{=({(sin({x}))^2+(tan({y}))^2},{1})})}";
    for (locale, or) in LOCALES {
        let d = common::render(input, locale);
        assert_eq!(d.steps[0].why_id.as_deref(), Some("trig_sys_separable"));
        let count = d.answer.matches(or).count();
        assert!(count > 0 && d.answer.contains(", y = "), "{}", d.answer);
        assert_eq!(common::spans(&d.answer_spans).matches(or).count(), count);
        assert_eq!(d.steps[0].summary_spans, d.answer_spans);
        assert_eq!(
            d.answer_spans
                .iter()
                .filter(|s| matches!(s, TextSpan::Math { .. }))
                .count(),
            2 * (count + 1)
        );
    }
}

#[test]
fn school_domains_and_inverse_angles_use_their_own_theory() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    for (problem, expected) in [
        (
            "{frac({abs({x})-4},{abs({x-3})-1})=1}",
            "abs_distance_ratio",
        ),
        ("{log({2*x^2-8*x+6},{2*x+2})=2}", "log_variable_base"),
        ("{log({x^2+x-6},{x+1})>=4}", "log_variable_base"),
        ("{x^(log({2*x},{root2({x})}))=4}", "log_variable_base"),
        ("{abs({x-3})^(2*x^2-7*x)>1}", "power_variable_base"),
        (
            "{log({3^x-1},{3})*log({3^(x+1)-3},{3})=6}",
            "log_substitution",
        ),
        (
            "{root2({1+log({x},{2})})+root2({4*log({x},{4})-2})=4}",
            "log_substitution",
        ),
        ("{root2({1-3*x})-root2({5+x})>1}", "ineq_radical_domain"),
        ("{root({4},{17+x})+root({4},{17-x})=2}", "radical_sum_bound"),
        (
            "{sin({3*acos({x})})=frac({1},{2})}",
            "kernel_trig_inv_range",
        ),
        ("{sin({3*cos({x})})=frac({1},{2})}", "trig_inner_range"),
        (
            "{frac({abs({sin({x})})},{sin({x})})=1-cos({2*x})}",
            "trig_guarded",
        ),
        ("{root2({1-cos({2*x})})=sin({2*x})}", "trig_guarded"),
        (
            "{system({=({sin({2*x})+cos({x})+2*sin({x})},{-1})},{<({0},{x})},{<({x},{5})})}",
            "trig_restricted",
        ),
        (
            "{system({=({1-5*sin({x})+2*(cos({x}))^2},{0})},{>=({cos({x})},{0})})}",
            "trig_restricted",
        ),
        ("{sin({5*acot({x})})=1}", "trig_inverse_acot"),
    ] {
        for (locale, _) in LOCALES {
            let view = common::render_with(problem, &opts, locale);
            assert_eq!(view.steps[0].explain_key, expected, "{problem}");
            for step in &view.steps {
                assert!(!step.text.contains("ARG"), "{problem} {locale:?}");
                assert!(!common::spans(&step.title_spans).contains("ARG"));
                assert!(step.why_id.is_some(), "{problem} {locale:?}");
                if step.rule_id == "kernel_normalize_sides" {
                    assert_eq!(step.why_id.as_deref(), Some("quad_zero_product"));
                }
            }
            let theory = &view.theory_cards[expected];
            if locale != Locale::En {
                assert_ne!(theory.explanation(locale), theory.explanation(Locale::En));
            }
        }
    }
}
