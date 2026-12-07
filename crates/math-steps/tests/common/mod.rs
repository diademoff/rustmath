//! Shared golden-walkthrough formatter for RU/EN snapshot suites.
#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod detail;

use math_core::display_ast::{DelimKind, DisplayNode, DisplayNodeKind};
use math_core::{Opts, parse_protocol, solve_with_report, to_expr_for_solve};
use math_steps::{DidacticSolution, Locale, StepCard, TextSpan, render_solution_with_report};

/// Renders one protocol body with the default solver options.
pub fn render(body: &str, locale: Locale) -> DidacticSolution {
    render_with(body, &Opts::new(), locale)
}

/// Renders one protocol body with explicit solver options.
pub fn render_with(body: &str, opts: &Opts, locale: Locale) -> DidacticSolution {
    let node = parse_protocol(body).expect("protocol");
    let problem = to_expr_for_solve(&node).expect("convert");
    let (solution, report) = solve_with_report(&problem, opts).expect("solve");
    render_solution_with_report(&solution, &report, locale).expect("render")
}

fn math_text(node: &DisplayNode) -> String {
    use DisplayNodeKind as K;
    match &node.node {
        K::Atom { text, .. } => text.clone(),
        K::Sub { base, index } => format!("{}_{}", math_text(base), math_text(index)),
        K::Unary { op, arg } => format!("{op:?}({})", math_text(arg)),
        K::PlusMinus { left, right } => format!("{}+-{}", math_text(left), math_text(right)),
        K::Add { terms } => join(terms, "+"),
        K::Mul { factors } => join(factors, "*"),
        K::Frac { num, den } => format!("{}/{}", math_text(num), math_text(den)),
        K::Pow { base, exp } => format!("{}^{}", math_text(base), math_text(exp)),
        K::Root { degree, radicand } => match degree.as_deref() {
            Some(degree) => format!("root[{}]({})", math_text(degree), math_text(radicand)),
            None => format!("sqrt({})", math_text(radicand)),
        },
        K::Delimited { kind, inner } => match kind {
            DelimKind::Paren => format!("({})", math_text(inner)),
            DelimKind::Abs => format!("|{}|", math_text(inner)),
        },
        K::Rel { op, left, right } => format!("{op:?}({},{})", math_text(left), math_text(right)),
        K::Func { name, args, .. } => format!("{name}({})", join(args, ",")),
        K::Matrix { rows, .. } => format!(
            "[{}]",
            rows.iter()
                .map(|row| join(row, " "))
                .collect::<Vec<_>>()
                .join("; ")
        ),
        K::IntervalSet { items } => detail::interval_set(items),
        K::Stack { rows, .. } => detail::stack(rows),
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
        detail::card(out, detail_card);
    }
    for substep in &step.substeps {
        step_card(out, substep, &format!("{indent}  "));
    }
}

/// Renders one didactic solution into the stable golden text format.
pub fn walkthrough(card: &DidacticSolution) -> String {
    assert!(!card.method_label.is_empty(), "empty method label");
    assert!(!card.answer.is_empty(), "empty answer");
    let mut out = format!(
        "problem: {}\nmethod: {}\nanswer: {}\ndomain: {}\nstatus: {}\n",
        card.problem, card.method_label, card.answer, card.domain, card.confidence_label
    );
    for step in &card.steps {
        step_card(&mut out, step, "");
    }
    for branch in &card.branches {
        detail::conditional(&mut out, branch);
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
        for branch in &alternative.branches {
            detail::conditional(&mut out, branch);
        }
    }
    out
}

/// Rejects placeholder leaks and empty fields in a rendered snapshot.
pub fn assert_clean(text: &str) {
    assert!(!text.contains("rule_id"), "snapshot leaks rule ids");
    assert!(!text.contains("TODO"), "snapshot leaks a TODO");
    assert!(
        !text.contains("placeholder"),
        "snapshot leaks a placeholder"
    );
    assert!(!text.contains("ARG"), "snapshot leaks a placeholder");
    assert!(
        !text
            .lines()
            .any(|line| line.contains("{0}") && !line.contains("mat(")),
        "snapshot leaks a template slot"
    );
    assert!(!text.contains("{}\n"), "snapshot leaks an empty fragment");
    assert!(
        !text.contains("\"node\""),
        "snapshot leaks raw display json"
    );
    assert!(
        !text.lines().any(|line| line.ends_with(": ")),
        "snapshot contains an empty field"
    );
}
