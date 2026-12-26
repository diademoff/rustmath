//! Detail rendering: domain formatting, parametric branches, and alternative methods.

use std::collections::BTreeMap;

use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, RelOpDto, UnaryOp, expr_to_display,
};
use math_core::rules::RuleRegistry;
use math_core::{
    AlternativeReport, AlternativeSolution, Answer, BaseSet, BranchReport, ConditionalBranch,
    Confidence, Constraint, Domain, Expr, RelOp, StepReport,
};

use crate::card::{AlternativeCard, ConditionalBranchCard, Locale, TextSpan};
use crate::catalog::Catalog;
use crate::render::render_step_cards;
pub(crate) use crate::render_sections::render_structured_sections;
use crate::render_spans::{
    condition_spans, render_answer_spans, render_answer_text, render_confidence,
};
use crate::render_step_detail::substep_count;
use crate::{StepsError, TheoryCard};

/// Renders the active domain as compact mathematical notation (`ℝ`, `ℤ`, `ℂ`).
pub(crate) fn render_domain(domain: &Domain, _locale: Locale) -> String {
    let base = domain_base_symbol(domain.base_set);
    let constraints: Vec<_> = domain.constraints.iter().map(render_constraint).collect();
    if constraints.is_empty() {
        return base.to_owned();
    }
    format!("{base}; {}", constraints.join("; "))
}

/// Renders the active domain as 2D TeX set symbols (`ℝ`, `ℤ`, `ℂ`) plus constraints.
pub(crate) fn render_domain_spans(domain: &Domain, _locale: Locale) -> Vec<TextSpan> {
    let mut spans = vec![TextSpan::math(DisplayNode::atom(
        AtomKind::Const,
        domain_base_symbol(domain.base_set),
    ))];
    let mut seen = Vec::new();
    if let Some((x, a)) = symmetric_poles(domain) {
        spans.push(TextSpan::text(", "));
        spans.push(TextSpan::math(DisplayNode::new(DisplayNodeKind::Rel {
            op: RelOpDto::Neq,
            left: Box::new(expr_to_display(&x)),
            right: Box::new(DisplayNode::new(DisplayNodeKind::Unary {
                op: UnaryOp::PlusMinus,
                arg: Box::new(expr_to_display(&a)),
            })),
        })));
        return spans;
    }
    for constraint in &domain.constraints {
        if domain.base_set == BaseSet::Real && is_tautological_real_constraint(constraint) {
            continue;
        }
        if let Some(rel) = constraint_expr(constraint) {
            let disp = expr_to_display(&rel);
            if !seen.contains(&disp) {
                seen.push(disp.clone());
                spans.push(TextSpan::text(", "));
                spans.push(TextSpan::math(disp));
            }
        }
    }
    spans
}

// Collapse only the full triple x-a, x+a, x²-a²; keep every other guard intact.
fn symmetric_poles(domain: &Domain) -> Option<(Expr, Expr)> {
    if domain.constraints.len() != 3 {
        return None;
    }
    for guard in &domain.constraints {
        if let Expr::Rel(RelOp::Neq, x, a) = constraint_expr(guard)?
            && matches!(x.as_ref(), Expr::Symbol(_))
            && matches!(a.as_ref(), Expr::Int(n) if n.is_positive())
        {
            let plus = Expr::add(vec![*a.clone(), *x.clone()]);
            let square = math_core::canon::canon(&Expr::add(vec![
                Expr::pow(*x.clone(), Expr::int(2)),
                Expr::mul(vec![Expr::int(-1), *a.clone(), *a.clone()]),
            ]))
            .ok()?;
            if domain.constraints.contains(&Constraint::NonZero(plus))
                && domain.constraints.contains(&Constraint::NonZero(square))
            {
                return Some((*x, *a));
            }
        }
    }
    None
}

fn is_tautological_real_constraint(constraint: &Constraint) -> bool {
    match constraint {
        Constraint::Positive(expr) | Constraint::NonNegative(expr) | Constraint::NonZero(expr) => {
            is_strictly_positive_over_reals(expr)
        }
        _ => false,
    }
}

fn is_strictly_positive_over_reals(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => v.is_positive(),
        Expr::Rat(v) => v.is_positive(),
        Expr::Pow(base, exp) => {
            if matches!(exp.as_ref(), Expr::Int(v) if v.to_i64().is_some_and(|n| n > 0)) {
                is_strictly_positive_over_reals(base)
            } else {
                false
            }
        }
        Expr::Add(items) if !items.is_empty() => {
            items
                .iter()
                .all(|t| is_nonnegative_over_reals(t) || is_strictly_positive_over_reals(t))
                && items.iter().any(is_strictly_positive_over_reals)
        }
        _ => false,
    }
}

fn is_nonnegative_over_reals(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => !v.is_negative(),
        Expr::Rat(v) => !v.is_negative(),
        Expr::Pow(_, exp) => matches!(
            exp.as_ref(),
            Expr::Int(v) if v.to_i64().is_some_and(|n| n > 0 && n % 2 == 0)
        ),
        Expr::Mul(items) if !items.is_empty() => items.iter().all(is_nonnegative_over_reals),
        _ => false,
    }
}

fn domain_base_symbol(base_set: BaseSet) -> &'static str {
    match base_set {
        BaseSet::Real => "ℝ",
        BaseSet::Integer => "ℤ",
        _ => "ℂ",
    }
}

fn constraint_expr(constraint: &Constraint) -> Option<Expr> {
    let (op, expr) = match constraint {
        Constraint::NonZero(expr) => (RelOp::Neq, expr),
        Constraint::NonNegative(expr) => (RelOp::Ge, expr),
        Constraint::Positive(expr) => (RelOp::Gt, expr),
        Constraint::Negative(expr) => (RelOp::Lt, expr),
        Constraint::Zero(expr) => (RelOp::Eq, expr),
        _ => return None,
    };
    Some(simplify_simple_constraint(expr, op))
}

fn simplify_simple_constraint(expr: &Expr, op: RelOp) -> Expr {
    if let Expr::Add(items) = expr
        && items.len() == 2
    {
        let pair = match (&items[0], &items[1]) {
            (Expr::Symbol(var), c @ (Expr::Int(_) | Expr::Rat(_)))
            | (c @ (Expr::Int(_) | Expr::Rat(_)), Expr::Symbol(var)) => Some((var, c)),
            _ => None,
        };
        if let Some((var, c)) = pair {
            let rhs = match c {
                Expr::Int(v) => Expr::Int(v.neg_val()),
                Expr::Rat(v) => Expr::Rat(v.neg_val()),
                _ => Expr::int(0),
            };
            return Expr::rel(op, Expr::Symbol(var.clone()), rhs);
        }
    }
    Expr::rel(op, expr.clone(), Expr::int(0))
}

fn render_constraint(constraint: &Constraint) -> String {
    match constraint {
        Constraint::NonZero(expr) => format!("{expr} != 0"),
        Constraint::NonNegative(expr) => format!("{expr} >= 0"),
        Constraint::Positive(expr) => format!("{expr} > 0"),
        Constraint::Negative(expr) => format!("{expr} < 0"),
        Constraint::Zero(expr) => format!("{expr} = 0"),
        _ => "constraint".to_owned(),
    }
}

/// Renders every parametric branch with its own step reports.
///
/// # Errors
///
/// Propagates catalog failures from branch step rendering.
pub(crate) fn render_branches(
    branches: &[ConditionalBranch],
    reports: &[BranchReport],
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<Vec<ConditionalBranchCard>, StepsError> {
    branches
        .iter()
        .enumerate()
        .map(|(index, branch)| {
            let domain = crate::render_parameters::additional_domain(branch);
            let step_reports: &[StepReport] = reports
                .iter()
                .find(|report| report.branch_index == index)
                .map_or(&[], |report| report.step_reports.as_slice());
            Ok(ConditionalBranchCard {
                condition_spans: condition_spans(&branch.condition, locale),
                steps: render_step_cards(
                    catalog,
                    registry,
                    locale,
                    &branch.steps,
                    step_reports,
                    Some(&branch.answer),
                    theory_cards,
                )?,
                answer_spans: render_answer_spans(
                    &branch.answer,
                    catalog,
                    locale,
                    branch.confidence,
                    false,
                ),
                domain: render_domain(&domain, locale),
                domain_spans: render_domain_spans(&domain, locale),
                confidence: branch.confidence,
                confidence_label: render_confidence(branch.confidence, locale),
            })
        })
        .collect()
}

pub(crate) fn method_label(
    method: &str,
    steps: &[math_core::Step],
    catalog: &Catalog,
    locale: Locale,
) -> Result<String, StepsError> {
    if matches!(method, "inequality_parametric" | "parametric_standard")
        && steps
            .first()
            .is_some_and(crate::render_parameters::is_query)
    {
        return catalog.render("method_quantified_parameter", &[], locale);
    }
    if method == "system_nonlinear"
        && steps
            .iter()
            .any(|step| step.rule.as_str() == "sys_nonlinear_symmetric")
    {
        return catalog.render("sys_nonlinear_symmetric", &[], locale);
    }
    if method == "inequality_transcendental"
        && steps
            .iter()
            .any(|step| step.rule.as_str() == "ineq_radical_domain")
    {
        return catalog.render("method_inequality_sign_chart", &[], locale);
    }
    catalog.render(&format!("method_{method}"), &[], locale)
}

/// Renders one alternative method, including its branches and substeps.
///
/// # Errors
///
/// Propagates catalog failures from step, branch and answer rendering.
pub(crate) fn render_alternative(
    catalog: &Catalog,
    registry: &RuleRegistry,
    locale: Locale,
    alternative: &AlternativeSolution,
    report: Option<&AlternativeReport>,
    theory_cards: &mut BTreeMap<String, TheoryCard>,
) -> Result<AlternativeCard, StepsError> {
    let reports: &[StepReport] = report.map_or(&[], |report| report.step_reports.as_slice());
    let answer = crate::render_parameters::display_answer(
        &alternative.steps,
        &alternative.target_vars,
        &alternative.answer,
    );
    let steps = render_step_cards(
        catalog,
        registry,
        locale,
        &alternative.steps,
        reports,
        Some(&answer),
        theory_cards,
    )?;
    let branch_reports: &[BranchReport] =
        report.map_or(&[], |report| report.branch_reports.as_slice());
    let branches = match &alternative.answer {
        Answer::Conditional { branches } => render_branches(
            branches,
            branch_reports,
            catalog,
            registry,
            locale,
            theory_cards,
        )?,
        _ => Vec::new(),
    };
    let verified = match report {
        Some(report) => report.passed(),
        None => alternative.confidence == Confidence::Proved,
    };
    let verified_step_count = steps.len()
        + branches
            .iter()
            .map(|branch| branch.steps.len())
            .sum::<usize>();
    let confidence = alternative.confidence;
    let method = alternative.method.as_str();
    Ok(AlternativeCard {
        method_id: alternative.method,
        method_label: method_label(method, &alternative.steps, catalog, locale)?,
        answer: render_answer_text(&answer, catalog, locale, confidence, false),
        answer_spans: render_answer_spans(&answer, catalog, locale, confidence, false),
        steps,
        domain: render_domain(&alternative.domain, locale),
        domain_spans: render_domain_spans(&alternative.domain, locale),
        verified,
        confidence: alternative.confidence,
        confidence_label: render_confidence(alternative.confidence, locale),
        verified_step_count,
        substep_count: substep_count(&alternative.steps),
        branches,
        structured_sections: render_structured_sections(&answer, locale),
    })
}
