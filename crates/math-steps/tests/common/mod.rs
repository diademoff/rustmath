//! Shared golden-walkthrough formatter for RU/EN snapshot suites.
#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#![allow(clippy::too_many_lines)]

mod detail;

use math_core::display_ast::{BinomKindDto, DelimKind, DisplayNode, DisplayNodeKind, LimitDirDto};
use math_core::{Opts, parse_protocol, solve_with_report, to_expr_for_solve};
use math_steps::{DidacticSolution, Locale, StepCard, TextSpan, render_solution_with_report};

pub fn render(body: &str, locale: Locale) -> DidacticSolution {
    render_with(body, &Opts::new(), locale)
}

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
        K::Sigma {
            var,
            lower,
            upper,
            body,
        } => format!(
            "sum_{{{var}={}}}^{{{}}}({})",
            math_text(lower),
            math_text(upper),
            math_text(body)
        ),
        K::Binom { kind, n, r } => {
            let name = if *kind == BinomKindDto::Choose {
                "choose"
            } else {
                "perm"
            };
            format!("{name}({},{})", math_text(n), math_text(r))
        }
        K::IntervalSet { items } => detail::interval_set(items),
        K::Stack { rows, .. } => detail::stack(rows),
        K::Mixed { whole, num, den } => {
            format!("{} {}/{}", math_text(whole), math_text(num), math_text(den))
        }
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
    let sub = base.map_or_else(String::new, |b| format!("_{}", math_text(b)));
    let sup = exp.map_or_else(String::new, |e| format!("^{}", math_text(e)));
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
        (None, None) => format!("integral({}) d{var}", math_text(body)),
        (lower, upper) => format!(
            "integral[{}, {}]({}) d{var}",
            lower.map_or_else(|| "?".to_owned(), math_text),
            upper.map_or_else(|| "?".to_owned(), math_text),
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

fn math_text_matrix(node: &DisplayNode) -> String {
    let DisplayNodeKind::Matrix {
        rows,
        augmented_col: Some(col),
        ..
    } = &node.node
    else {
        return math_text(node);
    };
    let col = usize::from(*col);
    let rows = rows
        .iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .map(|(index, cell)| {
                    let divider = if index == col { "| " } else { "" };
                    format!("{divider}{}", math_text(cell))
                })
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!("[{rows}]")
}

fn step_card(out: &mut String, step: &StepCard, indent: &str) {
    step_card_with(out, step, indent, false);
}

fn step_card_with(out: &mut String, step: &StepCard, indent: &str, use_display: bool) {
    assert!(!step.text.is_empty(), "empty step text");
    assert!(!step.title_spans.is_empty(), "empty step title");
    let side = |display: Option<&DisplayNode>, fallback: &str| match display {
        Some(node) if use_display => math_text_matrix(node),
        _ => fallback.to_owned(),
    };
    let before = side(step.before_display.as_ref(), &step.before);
    let after = side(step.after_display.as_ref(), &step.after);
    out.push_str(&format!(
        "{indent}step {} [{:?}]: {} | {} -> {}\n",
        step.index,
        step.kind,
        spans(&step.title_spans),
        before,
        after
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
        step_card_with(out, substep, &format!("{indent}  "), use_display);
    }
}

pub fn walkthrough(card: &DidacticSolution) -> String {
    walkthrough_inner(card, false)
}

pub fn walkthrough_with_display(card: &DidacticSolution) -> String {
    walkthrough_inner(card, true)
}

fn walkthrough_inner(card: &DidacticSolution, use_display: bool) -> String {
    assert!(!card.method_label.is_empty(), "empty method label");
    assert!(!card.answer.is_empty(), "empty answer");
    let mut out = format!(
        "problem: {}\nmethod: {}\nanswer: {}\ndomain: {}\nstatus: {}\n",
        card.problem, card.method_label, card.answer, card.domain, card.confidence_label
    );
    for step in &card.steps {
        step_card_with(&mut out, step, "", use_display);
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
            step_card_with(&mut out, step, "", use_display);
        }
        for branch in &alternative.branches {
            detail::conditional(&mut out, branch);
        }
    }
    out
}

pub fn assert_clean(text: &str) {
    for leak in ["rule_id", "TODO", "placeholder", "ARG", "\"node\""] {
        assert!(!text.contains(leak), "snapshot leaks {leak}");
    }
    assert!(!text.contains("{}\n"), "snapshot leaks an empty fragment");
    assert!(
        !text
            .lines()
            .any(|line| line.contains("{0}") && !line.contains("mat(")),
        "snapshot leaks a template slot"
    );
    assert!(
        !text.lines().any(|line| line.ends_with(": ")),
        "snapshot contains an empty field"
    );
    reject_empty_conclusions(text);
    reject_noop_transforms(text);
}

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
