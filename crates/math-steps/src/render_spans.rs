//! Span-level didactic rendering shared by cards and detail sections.
use crate::StepsError;
use crate::card::{Locale, TextSpan};
use crate::catalog::Catalog;
use crate::render_answer_text::answer_expr_text;
use math_core::display_ast::{
    DisplayOpts, expr_to_display, expr_to_display_with_opts, interval_set_to_display,
    sort_roots_for_display,
};
use math_core::{
    Answer, Condition, Confidence, Constraint, DivergenceKind, Expr, RelOp, Root, RootCheckItem,
    RootVerdict, Step, StepDetail, StepKind, SymbolId,
};
use std::cmp::Ordering;
use std::collections::BTreeMap;
/// Splits one template into prose and mathematics fragments.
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
        push_text(&mut spans, &template[cursor..index]);
        if let Some(argument) = position.and_then(|position| args.get(position - 1)) {
            spans.push(TextSpan::math(expr_to_display(argument)));
        }
        cursor = end;
        index = end;
    }
    push_text(&mut spans, &template[cursor..]);
    Ok(spans)
}
fn push_text(spans: &mut Vec<TextSpan>, text: &str) {
    if !text.is_empty() {
        spans.push(TextSpan::text(text));
    }
}

/// Renders one branch condition as localized fragments.
pub(crate) fn condition_spans(condition: &Condition, locale: Locale) -> Vec<TextSpan> {
    if condition.is_empty() {
        return vec![TextSpan::text(localized(locale, "otherwise", "иначе"))];
    }
    let mut spans = vec![TextSpan::text(localized(locale, "if ", "если "))];
    for (index, guard) in condition.guards().iter().enumerate() {
        if index > 0 {
            spans.push(TextSpan::text(localized(locale, " and ", " и ")));
        }
        let rel = Expr::rel(guard.op(), guard.lhs().clone(), Expr::int(0));
        spans.push(TextSpan::math(expr_to_display(&rel)));
    }
    spans
}

/// Renders every answer shape as localized fragments.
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
        Answer::NoSolution { .. } => vec![TextSpan::text(localized(
            locale,
            "No real solution",
            "Действительных корней нет",
        ))],
        Answer::PeriodicSet { var, families, .. } => {
            crate::render_periodic::family_spans(var, families, locale)
        }
        Answer::PeriodicIntervalSet { var, intervals } => {
            crate::render_periodic::interval_spans(var, intervals)
        }
        Answer::Identity(_) => vec![TextSpan::text(localized(
            locale,
            "True for every value in the domain",
            "Верно при всех значениях из области определения",
        ))],
        Answer::IntervalSet { var, intervals } => vec![
            TextSpan::text(format!("{var} ∈ ")),
            TextSpan::math(interval_set_to_display(intervals)),
        ],
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => system_spans(assignments, free_vars, locale),
        Answer::SolutionTuples { vars, tuples, .. } => {
            crate::render_tuples::tuple_spans(vars, tuples, mixed)
        }
        Answer::Conditional { branches } => vec![TextSpan::text(render_conditional(
            branches, catalog, locale, mixed,
        ))],
        Answer::Antiderivative { expr, constant, .. } => vec![
            TextSpan::math(expr_to_display(expr)),
            TextSpan::text(format!(" + {constant}")),
        ],
        Answer::Diverges { kind } => vec![TextSpan::text(render_divergence(*kind, locale))],
        other => {
            let text = crate::render_m4::render_answer_m4(other, catalog, locale, confidence)
                .unwrap_or_else(|| localized(locale, "Verified answer", "Проверенный ответ"));
            vec![TextSpan::text(text)]
        }
    }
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
        let label = localized(locale, "free", "свободные");
        let list = free_vars
            .iter()
            .map(SymbolId::as_str)
            .collect::<Vec<_>>()
            .join(", ");
        let text = if spans.is_empty() {
            format!("{label}: {list}")
        } else {
            format!(" ({label}: {list})")
        };
        spans.push(TextSpan::text(text));
    }
    if spans.is_empty() {
        spans.push(TextSpan::text(localized(
            locale,
            "Verified solution",
            "Проверенное решение",
        )));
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
            let suffix = match locale {
                Locale::En => format!(" (multiplicity {})", root.multiplicity),
                Locale::Ru => format!(" (кратность {})", root.multiplicity),
            };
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
        StepDetail::RootChecks(checks) => Some(root_check_summary(checks, locale)),
        _ => None,
    }
}

fn calculation_summary(
    step: &Step,
    lines: &[math_core::CalcLine],
    locale: Locale,
) -> Vec<TextSpan> {
    if step.rule.as_str() == "quad_discriminant"
        && let Some(line) = lines.first()
        && line.lhs.is_some()
        && let Some(value) = line.chain.last()
        && let Some(spans) = discriminant_summary(value, locale)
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
        spans.push(TextSpan::math(expr_to_display(lhs)));
        spans.push(TextSpan::text(" = "));
        spans.push(TextSpan::math(expr_to_display(last)));
    }
    spans
}

fn discriminant_summary(value: &Expr, locale: Locale) -> Option<Vec<TextSpan>> {
    let sign = constant_sign(value)?;
    let suffix = match sign {
        Ordering::Greater => localized(
            locale,
            " > 0 (2 real roots)",
            " > 0 (2 действительных корня)",
        ),
        Ordering::Equal => localized(locale, " (1 repeated root)", " (1 кратный корень)"),
        Ordering::Less => localized(
            locale,
            " < 0 (no real roots)",
            " < 0 (нет действительных корней)",
        ),
    };
    Some(vec![
        TextSpan::text("D = "),
        TextSpan::math(expr_to_display(value)),
        TextSpan::text(suffix),
    ])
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
    if !spans.is_empty() {
        spans.push(TextSpan::text(", "));
    }
    spans.push(TextSpan::math(expr_to_display(condition)));
}

fn root_check_summary(checks: &[RootCheckItem], locale: Locale) -> Vec<TextSpan> {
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
        spans.push(TextSpan::text(localized(
            locale,
            "no valid roots",
            "подходящих корней нет",
        )));
    }
    spans
}

/// Renders the plain-text final answer.
pub(crate) fn render_answer_text(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
    mixed: bool,
) -> String {
    match answer {
        Answer::Expr(expr) => answer_expr_text(expr, mixed),
        Answer::RootSet { roots, .. } => sort_roots_for_display(roots)
            .iter()
            .map(|root| {
                let suffix = match (root.multiplicity > 1, locale) {
                    (false, _) => String::new(),
                    (true, Locale::En) => format!(" (multiplicity {})", root.multiplicity),
                    (true, Locale::Ru) => format!(" (кратность {})", root.multiplicity),
                };
                format!("{}{suffix}", answer_expr_text(&root.expr, mixed))
            })
            .collect::<Vec<_>>()
            .join(", "),
        Answer::NoSolution { .. } => {
            localized(locale, "No real solution", "Действительных корней нет")
        }
        Answer::PeriodicSet { var, families, .. } => {
            crate::render_periodic::family_text(var, families, locale)
        }
        Answer::PeriodicIntervalSet { var, intervals } => {
            crate::render_periodic::interval_text(var, intervals)
        }
        Answer::Identity(_) => localized(
            locale,
            "True for every value in the domain",
            "Верно при всех значениях из области определения",
        ),
        Answer::IntervalSet { var, intervals } => format!(
            "{} ∈ {}",
            var,
            intervals
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ∪ ")
        ),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => render_system(assignments, free_vars, locale),
        Answer::SolutionTuples { vars, tuples, .. } => {
            crate::render_tuples::tuple_text(vars, tuples, mixed)
        }
        Answer::Conditional { branches } => render_conditional(branches, catalog, locale, mixed),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => render_divergence(*kind, locale),
        other => crate::render_m4::render_answer_m4(other, catalog, locale, confidence)
            .unwrap_or_else(|| "Unsupported answer".to_owned()),
    }
}

fn render_divergence(kind: DivergenceKind, locale: Locale) -> String {
    match kind {
        DivergenceKind::PosInfinity => "+∞".to_owned(),
        DivergenceKind::NegInfinity => "-∞".to_owned(),
        DivergenceKind::DoesNotExist => localized(locale, "Does not exist", "Не существует"),
        _ => localized(locale, "Diverges", "Расходится"),
    }
}

fn render_conditional(
    branches: &[math_core::ConditionalBranch],
    catalog: &Catalog,
    locale: Locale,
    mixed: bool,
) -> String {
    let (when, otherwise) = match locale {
        Locale::En => ("if", "otherwise"),
        Locale::Ru => ("если", "иначе"),
    };
    branches
        .iter()
        .map(|branch| {
            let answer =
                render_answer_text(&branch.answer, catalog, locale, branch.confidence, mixed);
            if branch.condition.is_empty() {
                format!("{otherwise}: {answer}")
            } else {
                format!("{when} {}: {answer}", branch.condition)
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

/// Renders one answer expression, honoring the mixed-number presentation flag.
fn answer_expr_display(expr: &Expr, mixed: bool) -> math_core::display_ast::DisplayNode {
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

fn render_system(
    assignments: &BTreeMap<SymbolId, Expr>,
    free_vars: &[SymbolId],
    locale: Locale,
) -> String {
    let assigned = assignments
        .iter()
        .map(|(var, value)| format!("{var} = {value}"))
        .collect::<Vec<_>>();
    if free_vars.is_empty() {
        return assigned.join(", ");
    }
    let label = localized(locale, "free", "свободные");
    let free = format!(
        "{label}: {}",
        free_vars
            .iter()
            .map(SymbolId::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    );
    if assigned.is_empty() {
        free
    } else {
        format!("{} ({free})", assigned.join(", "))
    }
}

/// Renders the localized verification status label.
pub(crate) fn render_confidence(confidence: Confidence, locale: Locale) -> String {
    match confidence {
        Confidence::Proved => localized(locale, "Symbolically proved", "Символически доказано"),
        // Numeric confidence must never claim symbolic proof in either locale.
        Confidence::Numeric => localized(locale, "Numerically checked", "Проверено численно"),
        _ => localized(locale, "Unverified", "Не проверено"),
    }
}

/// Picks one of two localized strings.
pub(crate) fn localized(locale: Locale, en: &str, ru: &str) -> String {
    match locale {
        Locale::En => en.to_owned(),
        Locale::Ru => ru.to_owned(),
    }
}
