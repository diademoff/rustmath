//! Span-level didactic rendering shared by cards and detail sections.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, DisplayOpts, RelOpDto, UnaryOp, expr_to_display,
    expr_to_display_with_opts, interval_set_to_display, sort_roots_for_display,
};
use math_core::{
    Answer, Condition, ConditionalBranch, Confidence, Constraint, DivergenceKind, Endpoint, Expr,
    Interval, RelOp, Root, RootCheckItem, RootVerdict, Step, StepDetail, StepKind, SymbolId,
};

use crate::StepsError;
use crate::card::{Locale, TextSpan};
use crate::catalog::Catalog;
pub(crate) use crate::render_answer_text::render_answer_text;
use crate::render_answer_text::render_divergence;
use crate::render_labels::Label;

/// Splits one template into prose and mathematics fragments, supporting `ARGn` and `[[proto]]`.
///
/// # Errors
///
/// Returns [`StepsError::MissingKey`] when the key is not in the catalog.
pub(crate) fn render_template_spans(
    catalog: &Catalog,
    key: &str,
    args: &[Expr],
    locale: Locale,
) -> Result<Vec<TextSpan>, StepsError> {
    let (arity, template) = catalog.template(key, locale)?;
    let bytes = template.as_bytes();
    let mut spans = Vec::new();
    let mut cursor = 0;
    let mut index = 0;
    while index + 3 <= bytes.len() {
        if &bytes[index..index + 3] != b"ARG" {
            index += 1;
            continue;
        }
        let start = index + 3;
        let mut end = start;
        while end < bytes.len() && bytes[end].is_ascii_digit() {
            end += 1;
        }
        if end == start {
            index = start;
            continue;
        }
        let position = template[start..end]
            .parse::<usize>()
            .ok()
            .filter(|position| *position > 0 && *position <= arity);
        push_inline_text_and_math(&mut spans, &template[cursor..index]);
        if let Some(argument) = position.and_then(|position| args.get(position - 1)) {
            spans.push(TextSpan::math(expr_to_display(argument)));
        }
        cursor = end;
        index = end;
    }
    push_inline_text_and_math(&mut spans, &template[cursor..]);
    Ok(spans)
}

fn push_inline_text_and_math(spans: &mut Vec<TextSpan>, chunk: &str) {
    if !chunk.contains("[[") {
        push_text(spans, chunk);
        return;
    }
    let mut rest = chunk;
    while let Some(start) = rest.find("[[") {
        push_text(spans, &rest[..start]);
        let after = &rest[start + 2..];
        let Some(end) = after.find("]]") else {
            push_text(spans, &rest[start..]);
            return;
        };
        let proto = &after[..end];
        if let Some(display) = math_core::parse_protocol(proto)
            .ok()
            .and_then(|node| math_core::to_expr(&node).ok())
            .map(|expr| expr_to_display(&expr))
        {
            spans.push(TextSpan::math(display));
        } else {
            push_text(spans, proto);
        }
        rest = &after[end + 2..];
    }
    push_text(spans, rest);
}

fn push_text(spans: &mut Vec<TextSpan>, text: &str) {
    if !text.is_empty() {
        spans.push(TextSpan::text(text));
    }
}

/// Renders one branch condition as localized fragments.
pub(crate) fn condition_spans(condition: &Condition, locale: Locale) -> Vec<TextSpan> {
    if condition.is_empty() {
        return vec![TextSpan::text(Label::OTHERWISE.get(locale))];
    }
    let mut spans = vec![TextSpan::text(Label::IF.get(locale))];
    for (index, guard) in condition.guards().iter().enumerate() {
        if index > 0 {
            spans.push(TextSpan::text(Label::AND.get(locale)));
        }
        let rel = Expr::rel(guard.op(), guard.lhs().clone(), Expr::int(0));
        spans.push(TextSpan::math(expr_to_display(&rel)));
    }
    spans
}

/// Renders every answer shape as localized prose and 2D TeX math fragments.
pub(crate) fn render_answer_spans(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
    mixed: bool,
) -> Vec<TextSpan> {
    match answer {
        Answer::Expr(expr) => vec![TextSpan::math(answer_expr_display(expr, mixed))],
        Answer::RootSet { roots, .. } => root_spans(roots, locale, mixed),
        Answer::NoSolution { .. } => vec![TextSpan::math(DisplayNode::atom(AtomKind::Const, "∅"))],
        Answer::PeriodicSet { var, families, .. } => {
            crate::render_periodic::family_spans(var, families, locale)
        }
        Answer::PeriodicIntervalSet { var, intervals } => {
            crate::render_periodic::interval_spans(var, intervals)
        }
        Answer::Identity(domain) => crate::render_detail::render_domain_spans(domain, locale),
        Answer::IntervalSet { var, intervals } => interval_answer_spans(var, intervals),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => system_spans(assignments, free_vars, locale),
        Answer::SolutionTuples { vars, tuples, .. } => {
            crate::render_tuples::tuple_spans(vars, tuples, locale, mixed)
        }
        Answer::Conditional { branches } => {
            render_conditional_spans(branches, catalog, locale, mixed)
        }
        Answer::Antiderivative { expr, constant, .. } => {
            vec![TextSpan::math(DisplayNode::new(DisplayNodeKind::Add {
                terms: vec![
                    expr_to_display(expr),
                    DisplayNode::atom(AtomKind::Symbol, constant.as_str()),
                ],
            }))]
        }
        Answer::Diverges { kind } => divergence_spans(*kind, locale),
        other => crate::render_m4_spans::render_answer_m4_spans(other, catalog, locale, confidence)
            .unwrap_or_else(|| vec![TextSpan::text(Label::VERIFIED_ANSWER.get(locale))]),
    }
}

fn render_conditional_spans(
    branches: &[ConditionalBranch],
    catalog: &Catalog,
    locale: Locale,
    mixed: bool,
) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (idx, branch) in branches.iter().enumerate() {
        if idx > 0 {
            spans.push(TextSpan::text("; "));
        }
        spans.extend(condition_spans(&branch.condition, locale));
        spans.push(TextSpan::text(": "));
        spans.extend(render_answer_spans(
            &branch.answer,
            catalog,
            locale,
            branch.confidence,
            mixed,
        ));
    }
    spans
}

fn system_spans(
    assignments: &BTreeMap<SymbolId, Expr>,
    free_vars: &[SymbolId],
    locale: Locale,
) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (index, (var, value)) in assignments.iter().enumerate() {
        if index > 0 {
            push_text(&mut spans, ", ");
        }
        let eq = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), value.clone());
        spans.push(TextSpan::math(expr_to_display(&eq)));
    }
    if !free_vars.is_empty() {
        let label = Label::FREE.get(locale);
        let prefix = if spans.is_empty() {
            format!("{label}: ")
        } else {
            format!(" ({label}: ")
        };
        let had_assigned = !spans.is_empty();
        spans.push(TextSpan::text(prefix));
        for (idx, var) in free_vars.iter().enumerate() {
            if idx > 0 {
                spans.push(TextSpan::text(", "));
            }
            spans.push(TextSpan::math(DisplayNode::atom(
                AtomKind::Symbol,
                var.as_str(),
            )));
        }
        if had_assigned {
            spans.push(TextSpan::text(")"));
        }
    }
    if spans.is_empty() {
        spans.push(TextSpan::text(Label::VERIFIED_SOLUTION.get(locale)));
    }
    spans
}

fn root_spans(roots: &[Root], locale: Locale, mixed: bool) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for (index, root) in sort_roots_for_display(roots).iter().enumerate() {
        if index > 0 {
            push_text(&mut spans, ", ");
        }
        spans.push(TextSpan::math(answer_expr_display(&root.expr, mixed)));
        if root.multiplicity > 1 {
            let suffix = format!(
                " ({} {})",
                Label::MULTIPLICITY.get(locale),
                root.multiplicity
            );
            spans.push(TextSpan::text(suffix));
        }
    }
    spans
}

/// Renders the collapsed summary of one step.
pub(crate) fn render_step_summary_spans(
    step: &Step,
    final_answer: Option<&Answer>,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> Vec<TextSpan> {
    if step.kind != StepKind::Conclusion {
        return Vec::new();
    }
    if let Some(answer) = final_answer {
        let spans = render_answer_spans(answer, catalog, locale, confidence, false);
        if !spans.is_empty() {
            return spans;
        }
    } else if let Some(spans) = derived_summary(step, locale)
        && !spans.is_empty()
    {
        return spans;
    }
    vec![TextSpan::math(expr_to_display(&step.after))]
}

fn derived_summary(step: &Step, locale: Locale) -> Option<Vec<TextSpan>> {
    match step.detail.as_ref()? {
        StepDetail::Calculations(lines) => Some(calculation_summary(step, lines, locale)),
        StepDetail::DomainGuards(items) => Some(domain_guard_summary(items)),
        StepDetail::RootChecks(checks) => Some(root_check_summary(checks)),
        StepDetail::SubProof(proof) if step.rule.as_str() == "system_nonlinear_solve_reduced" => {
            crate::render_tuples::reduced_roots(proof)
        }
        _ => None,
    }
}

fn calculation_summary(
    step: &Step,
    lines: &[math_core::CalcLine],
    locale: Locale,
) -> Vec<TextSpan> {
    if step.rule.as_str() == "func_deriv_extrema"
        && let [guard @ Expr::Rel(RelOp::Neq, var, point)] = step.args.as_slice()
        && let [line] = lines
        && let (Some(formula), Some(value)) = (&line.formula, line.chain.last())
    {
        let derivative = Expr::rel(RelOp::Eq, formula.clone(), value.clone());
        let corner = Expr::rel(RelOp::Eq, *var.clone(), *point.clone());
        return vec![
            TextSpan::math(expr_to_display(&derivative)),
            TextSpan::text(", "),
            TextSpan::math(expr_to_display(guard)),
            TextSpan::text("; "),
            TextSpan::math(expr_to_display(&corner)),
            TextSpan::text(format!(": {}", Label::NOT_DIFFERENTIABLE.get(locale))),
        ];
    }
    if matches!(
        step.rule.as_str(),
        "quad_discriminant" | "quad_discriminant_complex"
    ) && let Some(line) = lines.first()
        && line.lhs.is_some()
        && let Some(value) = line.chain.last()
        && let Some(spans) = discriminant_summary(
            value,
            step.rule.as_str() == "quad_discriminant_complex",
            locale,
        )
    {
        return spans;
    }
    let mut spans = Vec::new();
    for line in lines {
        let (Some(lhs), Some(last)) = (line.lhs.as_ref(), line.chain.last()) else {
            continue;
        };
        if !spans.is_empty() {
            spans.push(TextSpan::text(", "));
        }
        let eq = Expr::rel(RelOp::Eq, lhs.clone(), last.clone());
        spans.push(TextSpan::math(expr_to_display(&eq)));
    }
    spans
}

fn discriminant_summary(value: &Expr, complex: bool, locale: Locale) -> Option<Vec<TextSpan>> {
    let sign = constant_sign(value)?;
    let d_eq = expr_to_display(&Expr::rel(
        RelOp::Eq,
        Expr::Symbol(SymbolId::new("D")),
        value.clone(),
    ));
    let zero = DisplayNode::atom(AtomKind::Number, "0");
    let rel = |op| {
        DisplayNode::new(DisplayNodeKind::Rel {
            op,
            left: Box::new(d_eq.clone()),
            right: Box::new(zero.clone()),
        })
    };
    let sym = |s| TextSpan::math(DisplayNode::atom(AtomKind::Const, s));
    let spans = match sign {
        Ordering::Greater => vec![
            TextSpan::math(rel(RelOpDto::Gt)),
            TextSpan::text(Label::TWO_ROOTS.get(locale)),
            sym("ℝ"),
            TextSpan::text(")"),
        ],
        Ordering::Equal => vec![
            TextSpan::math(d_eq),
            TextSpan::text(Label::REPEATED_ROOT.get(locale)),
        ],
        Ordering::Less if complex => vec![
            TextSpan::math(rel(RelOpDto::Lt)),
            TextSpan::text(Label::TWO_ROOTS.get(locale)),
            sym("ℂ"),
            TextSpan::text(")"),
        ],
        Ordering::Less => vec![
            TextSpan::math(rel(RelOpDto::Lt)),
            TextSpan::text(Label::NO_ROOTS.get(locale)),
            sym("ℝ"),
            TextSpan::text(")"),
        ],
    };
    Some(spans)
}

fn constant_sign(expr: &Expr) -> Option<Ordering> {
    match expr {
        Expr::Int(value) => Some(sign(value.is_negative(), value.is_positive())),
        Expr::Rat(value) => Some(sign(value.is_negative(), value.is_positive())),
        _ => None,
    }
}

fn sign(negative: bool, positive: bool) -> Ordering {
    match (negative, positive) {
        (true, _) => Ordering::Less,
        (_, true) => Ordering::Greater,
        _ => Ordering::Equal,
    }
}

fn domain_guard_summary(items: &[math_core::DomainGuardItem]) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for item in items {
        let conditions: Vec<Expr> = if item.simplified.is_empty() {
            constraint_rel(&item.constraint).into_iter().collect()
        } else {
            item.simplified.clone()
        };
        for condition in conditions {
            append_condition(&mut spans, &condition);
        }
    }
    spans
}

fn constraint_rel(constraint: &Constraint) -> Option<Expr> {
    let (op, expr) = match constraint {
        Constraint::NonZero(expr) => (RelOp::Neq, expr),
        Constraint::NonNegative(expr) => (RelOp::Ge, expr),
        Constraint::Positive(expr) => (RelOp::Gt, expr),
        Constraint::Negative(expr) => (RelOp::Lt, expr),
        Constraint::Zero(expr) => (RelOp::Eq, expr),
        _ => return None,
    };
    Some(Expr::rel(op, expr.clone(), Expr::int(0)))
}

fn append_condition(spans: &mut Vec<TextSpan>, condition: &Expr) {
    let span = TextSpan::math(expr_to_display(condition));
    if spans.contains(&span) {
        return;
    }
    if !spans.is_empty() {
        spans.push(TextSpan::text(", "));
    }
    spans.push(span);
}

fn root_check_summary(checks: &[RootCheckItem]) -> Vec<TextSpan> {
    let mut spans = Vec::new();
    for check in checks {
        if check.verdict != RootVerdict::Valid {
            continue;
        }
        if !spans.is_empty() {
            spans.push(TextSpan::text(", "));
        }
        spans.push(TextSpan::math(expr_to_display(&check.candidate)));
    }
    if spans.is_empty() {
        spans.push(TextSpan::math(DisplayNode::atom(AtomKind::Const, "∅")));
    }
    spans
}

fn interval_answer_spans(var: &SymbolId, intervals: &[Interval]) -> Vec<TextSpan> {
    let rhs = match intervals {
        [only]
            if matches!(only.lower().endpoint(), Endpoint::NegInf)
                && matches!(only.upper().endpoint(), Endpoint::PosInf) =>
        {
            DisplayNode::atom(AtomKind::Const, "ℝ")
        }
        [] => DisplayNode::atom(AtomKind::Const, "∅"),
        _ => interval_set_to_display(intervals),
    };
    vec![
        TextSpan::math(DisplayNode::atom(AtomKind::Symbol, var.as_str())),
        TextSpan::math(DisplayNode::atom(AtomKind::Const, "∈")),
        TextSpan::math(rhs),
    ]
}

fn divergence_spans(kind: DivergenceKind, locale: Locale) -> Vec<TextSpan> {
    match kind {
        DivergenceKind::PosInfinity => {
            vec![TextSpan::math(DisplayNode::atom(AtomKind::Const, "+∞"))]
        }
        DivergenceKind::NegInfinity => {
            vec![TextSpan::math(DisplayNode::new(DisplayNodeKind::Unary {
                op: UnaryOp::Neg,
                arg: Box::new(DisplayNode::atom(AtomKind::Const, "∞")),
            }))]
        }
        _ => vec![TextSpan::text(render_divergence(kind, locale))],
    }
}

fn answer_expr_display(expr: &Expr, mixed: bool) -> DisplayNode {
    if mixed {
        expr_to_display_with_opts(
            expr,
            DisplayOpts {
                mixed_answers: true,
                ..DisplayOpts::default()
            },
        )
    } else {
        expr_to_display(expr)
    }
}

/// Renders the localized verification status label.
pub(crate) fn render_confidence(confidence: Confidence, locale: Locale) -> String {
    match confidence {
        Confidence::Proved => Label::PROVED.get(locale).to_owned(),
        // Numeric confidence must never claim symbolic proof in either locale.
        Confidence::Numeric => Label::TITLE_NUMERIC.get(locale).to_owned(),
        _ => Label::UNVERIFIED.get(locale).to_owned(),
    }
}
