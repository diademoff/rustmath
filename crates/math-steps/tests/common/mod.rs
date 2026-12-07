//! Shared golden-walkthrough formatter for RU/EN snapshot suites.
#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod detail;

use math_core::display_ast::{DelimKind, DisplayNode, DisplayNodeKind, LimitDirDto};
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
        K::Func {
            name,
            order,
            base,
            exp,
            args,
        } => func_text(name, *order, base.as_deref(), exp.as_deref(), args),
        K::Matrix { rows, .. } => format!(
            "[{}]",
            rows.iter()
                .map(|row| join(row, " "))
                .collect::<Vec<_>>()
                .join("; ")
        ),
        K::Deriv { order, var, body } => deriv_text(*order, var.as_deref(), body),
        K::Prime { order, base } => {
            format!("{}{}", math_text(base), "'".repeat(usize::from(*order)))
        }
        K::Limit {
            var,
            point,
            dir,
            body,
        } => limit_text(var.as_deref(), point, *dir, body),
        K::Integral {
            lower,
            upper,
            body,
            var,
        } => integral_text(lower.as_deref(), upper.as_deref(), body, var.as_deref()),
        K::EvalBar {
            body,
            var,
            lower,
            upper,
        } => eval_bar_text(body, var.as_deref(), lower, upper),
        K::IntervalSet { items } => detail::interval_set(items),
        K::Stack { rows, .. } => detail::stack(rows),
        _ => serde_json::to_string(node).expect("display node"),
    }
}

fn func_text(
    name: &str,
    order: u8,
    base: Option<&DisplayNode>,
    exp: Option<&DisplayNode>,
    args: &[DisplayNode],
) -> String {
    let primes = "'".repeat(usize::from(order));
    let sub = base
        .map(|b| format!("_{}", math_text(b)))
        .unwrap_or_default();
    let sup = exp
        .map(|e| format!("^{}", math_text(e)))
        .unwrap_or_default();
    format!("{name}{primes}{sub}{sup}({})", join(args, ","))
}

fn deriv_text(order: u8, var: Option<&str>, body: &DisplayNode) -> String {
    let var = var.unwrap_or("x");
    if order == 1 {
        format!("d/d{var}({})", math_text(body))
    } else {
        format!("d^{order}/d{var}^{order}({})", math_text(body))
    }
}

fn limit_text(
    var: Option<&str>,
    point: &DisplayNode,
    dir: LimitDirDto,
    body: &DisplayNode,
) -> String {
    let var = var.unwrap_or("x");
    let arrow = match dir {
        LimitDirDto::Both => "",
        LimitDirDto::Left => "-",
        LimitDirDto::Right => "+",
    };
    format!(
        "lim_{{{var}->{}{arrow}}}({})",
        math_text(point),
        math_text(body)
    )
}

fn integral_text(
    lower: Option<&DisplayNode>,
    upper: Option<&DisplayNode>,
    body: &DisplayNode,
    var: Option<&str>,
) -> String {
    let var = var.unwrap_or("x");
    match (lower, upper) {
        (Some(lower), Some(upper)) => format!(
            "integral[{}, {}]({}) d{var}",
            math_text(lower),
            math_text(upper),
            math_text(body)
        ),
        (None, None) => format!("integral({}) d{var}", math_text(body)),
        (lower, upper) => format!(
            "integral[{}, {}]({}) d{var}",
            lower.map(math_text).unwrap_or_else(|| "?".to_owned()),
            upper.map(math_text).unwrap_or_else(|| "?".to_owned()),
            math_text(body)
        ),
    }
}

fn eval_bar_text(
    body: &DisplayNode,
    var: Option<&str>,
    lower: &DisplayNode,
    upper: &DisplayNode,
) -> String {
    let var = var.unwrap_or("x");
    format!(
        "[{}][{var}={}..{}]",
        math_text(body),
        math_text(lower),
        math_text(upper)
    )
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
    reject_empty_conclusions(text);
    reject_noop_transforms(text);
}

/// Rejects a `Conclusion` step that carries no summary spans.
fn reject_empty_conclusions(text: &str) {
    let lines: Vec<&str> = text.lines().collect();
    for (index, line) in lines.iter().enumerate() {
        if !line.trim_start().starts_with("step ") || !line.contains("[Conclusion]") {
            continue;
        }
        let indent = line.len() - line.trim_start().len();
        let has_summary = lines[index + 1..]
            .iter()
            .take_while(|next| {
                let next_indent = next.len() - next.trim_start().len();
                !next.trim_start().starts_with("step ") || next_indent > indent
            })
            .any(|next| next.trim_start().starts_with("summary:"));
        assert!(has_summary, "conclusion step without a summary: {line}");
    }
}

/// Rejects a `Transform` step whose before and after displays are identical.
fn reject_noop_transforms(text: &str) {
    for line in text.lines() {
        let Some(rest) = line.split("[Transform]:").nth(1) else {
            continue;
        };
        let (_, change) = rest
            .split_once(" | ")
            .unwrap_or_else(|| panic!("malformed transform line missing separator: {line}"));
        let (before, after) = change
            .rsplit_once(" -> ")
            .unwrap_or_else(|| panic!("malformed transform line missing arrow: {line}"));
        assert!(before != after, "transform step is a no-op: {line}");
    }
}
