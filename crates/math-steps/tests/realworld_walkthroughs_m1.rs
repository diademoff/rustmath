//! Golden RU/EN didactic walkthroughs for representative M1 problems.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::display_ast::{DelimKind, DisplayNode, DisplayNodeKind};
use math_core::{Opts, parse_protocol, solve_with_report, to_expr_for_solve};
use math_steps::{
    CaseItemCard, DidacticSolution, Locale, StepCard, StepDetailCard, TextSpan,
    render_solution_with_report,
};

const CASES: &[(&str, &str)] = &[
    ("signed_fraction", "{frac({-6},{8})}"),
    ("fraction_product", "{frac({2},{3})*frac({5},{6})}"),
    ("order_of_operations", "{2+3*4-5}"),
    ("nested_linear", "{3*(2*x-5)+4=2*(x+1)-7}"),
    ("fractional_linear", "{frac({x+1},{3})+frac({x-2},{4})=2}"),
    ("monic_multi_method", "{x^2-5*x+6=0}"),
    ("non_monic_rational", "{2*x^2-3*x-2=0}"),
    ("irrational_roots", "{x^2-6*x+1=0}"),
    ("double_root", "{9*x^2-24*x+16=0}"),
    ("no_real_roots", "{2*x^2+6*x+7=0}"),
];

fn render(body: &str, locale: Locale) -> DidacticSolution {
    let node = parse_protocol(body).expect("protocol");
    let problem = to_expr_for_solve(&node).expect("convert");
    let (solution, report) = solve_with_report(&problem, &Opts::new()).expect("solve");
    render_solution_with_report(&solution, &report, locale).expect("render")
}

fn math_text(node: &DisplayNode) -> String {
    match &node.node {
        DisplayNodeKind::Atom { text, .. } => text.clone(),
        DisplayNodeKind::Sub { base, index } => format!("{}_{}", math_text(base), math_text(index)),
        DisplayNodeKind::Unary { op, arg } => format!("{op:?}({})", math_text(arg)),
        DisplayNodeKind::PlusMinus { left, right } => {
            format!("{}+-{}", math_text(left), math_text(right))
        }
        DisplayNodeKind::Add { terms } => join(terms, "+"),
        DisplayNodeKind::Mul { factors } => join(factors, "*"),
        DisplayNodeKind::Frac { num, den } => {
            format!("{}/{}", math_text(num), math_text(den))
        }
        DisplayNodeKind::Pow { base, exp } => format!("{}^{}", math_text(base), math_text(exp)),
        DisplayNodeKind::Root { degree, radicand } => match degree.as_deref() {
            Some(degree) => format!("root[{}]({})", math_text(degree), math_text(radicand)),
            None => format!("sqrt({})", math_text(radicand)),
        },
        DisplayNodeKind::Delimited { kind, inner } => match kind {
            DelimKind::Paren => format!("({})", math_text(inner)),
            DelimKind::Abs => format!("|{}|", math_text(inner)),
        },
        DisplayNodeKind::Rel { op, left, right } => {
            format!("{op:?}({},{})", math_text(left), math_text(right))
        }
        DisplayNodeKind::Func { name, args, .. } => {
            format!("{name}({})", join(args, ","))
        }
        _ => serde_json::to_string(node).expect("display node"),
    }
}

fn join(nodes: &[DisplayNode], separator: &str) -> String {
    nodes
        .iter()
        .map(math_text)
        .collect::<Vec<_>>()
        .join(separator)
}

fn spans(spans: &[TextSpan]) -> String {
    spans
        .iter()
        .map(|span| match span {
            TextSpan::Text { text } => text.clone(),
            TextSpan::Math { display } => math_text(display),
        })
        .collect::<Vec<_>>()
        .join("")
}

fn detail(out: &mut String, detail: &StepDetailCard) {
    match detail {
        StepDetailCard::Calculations { lines } => {
            for line in lines {
                let lhs = line.lhs.as_ref().map(math_text).unwrap_or_default();
                let chain = join(&line.chain, " = ");
                if lhs.is_empty() {
                    out.push_str(&format!("  calc: {chain}\n"));
                } else {
                    out.push_str(&format!("  calc: {lhs} = {chain}\n"));
                }
            }
        }
        StepDetailCard::SubProof { proof } => {
            out.push_str(&format!(
                "  subproof: {} | {} | {}\n",
                math_text(&proof.problem_display),
                proof.method_label,
                spans(&proof.answer_spans)
            ));
            for step in &proof.steps {
                step_card(out, step, "    ");
            }
        }
        StepDetailCard::CaseSplit { items, .. } => {
            out.push_str("  case split:\n");
            for item in items {
                match item {
                    CaseItemCard::Branch { subproof, .. } => {
                        out.push_str(&format!(
                            "    branch: {} | {} | {}\n",
                            math_text(&subproof.problem_display),
                            subproof.method_label,
                            spans(&subproof.answer_spans)
                        ));
                        for step in &subproof.steps {
                            step_card(out, step, "      ");
                        }
                    }
                    _ => out.push_str("    group\n"),
                }
            }
        }
        _ => out.push_str("  detail\n"),
    }
}

fn step_card(out: &mut String, step: &StepCard, indent: &str) {
    assert!(!step.text.is_empty(), "empty step text");
    assert!(!step.title_spans.is_empty(), "empty step title");
    out.push_str(&format!(
        "{indent}step {} [{:?}]: {} | {} -> {}\n",
        step.index,
        step.kind,
        spans(&step.title_spans),
        step.before,
        step.after
    ));
    out.push_str(&format!("{indent}  text: {}\n", step.text));
    if !step.summary_spans.is_empty() {
        out.push_str(&format!(
            "{indent}  summary: {}\n",
            spans(&step.summary_spans)
        ));
    }
    if let Some(detail_card) = &step.detail {
        detail(out, detail_card);
    }
    for substep in &step.substeps {
        step_card(out, substep, &format!("{indent}  "));
    }
}

fn walkthrough(card: &DidacticSolution) -> String {
    assert!(!card.method_label.is_empty(), "empty method label");
    assert!(!card.answer.is_empty(), "empty answer");
    let mut out = format!(
        "problem: {}\nmethod: {}\nanswer: {}\ndomain: {}\nstatus: {}\n",
        card.problem, card.method_label, card.answer, card.domain, card.confidence_label
    );
    for step in &card.steps {
        step_card(&mut out, step, "");
    }
    for alternative in &card.alternatives {
        assert!(
            !alternative.method_label.is_empty(),
            "empty alternative label"
        );
        assert!(!alternative.answer.is_empty(), "empty alternative answer");
        out.push_str(&format!(
            "\nalternative: {}\nanswer: {}\n",
            alternative.method_label, alternative.answer
        ));
        for step in &alternative.steps {
            step_card(&mut out, step, "");
        }
    }
    out
}

fn assert_clean(text: &str) {
    assert!(!text.contains("rule_id"), "snapshot leaks rule ids");
    assert!(!text.contains("TODO"), "snapshot leaks a TODO");
    assert!(
        !text.contains("placeholder"),
        "snapshot leaks a placeholder"
    );
    assert!(!text.contains("ARG"), "snapshot leaks a placeholder");
    assert!(!text.contains("{}\n"), "snapshot leaks an empty fragment");
    assert!(
        !text.lines().any(|line| line.ends_with(": ")),
        "snapshot contains an empty field"
    );
}

#[test]
fn m1_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render(body, locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}
