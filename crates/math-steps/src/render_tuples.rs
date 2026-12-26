//! Rendering of nonlinear-system solution tuples.

use std::collections::BTreeMap;

use math_core::display_ast::{
    DisplayOpts, expr_to_display, expr_to_display_with_opts, sort_roots_for_display,
};
use math_core::{Answer, Expr, RelOp, SubProof, SymbolId};

use crate::card::{Locale, TextSpan};
use crate::render_answer_text::answer_expr_text;
use crate::render_labels::Label;

pub(super) fn reduced_roots(proof: &SubProof) -> Option<Vec<TextSpan>> {
    let [var] = proof.target_vars.as_slice() else {
        return None;
    };
    let Answer::RootSet { roots, .. } = &proof.answer else {
        return None;
    };
    let mut spans = Vec::new();
    for root in sort_roots_for_display(roots) {
        if !spans.is_empty() {
            spans.push(TextSpan::text(" ∨ "));
        }
        let eq = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.expr);
        spans.push(TextSpan::math(expr_to_display(&eq)));
    }
    Some(spans)
}

/// Renders linear-system assignments and free variables as plain text.
pub(crate) fn render_system_text(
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
    let label = Label::FREE.get(locale);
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

/// Renders ordered tuples as `(x = 3, y = 4) or (x = 4, y = 3)`.
pub(crate) fn tuple_text(
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    locale: Locale,
    mixed: bool,
) -> String {
    tuples
        .iter()
        .map(|tuple| {
            let entries = vars
                .iter()
                .filter_map(|var| {
                    tuple
                        .get(var)
                        .map(|value| format!("{var} = {}", answer_expr_text(value, mixed)))
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("({entries})")
        })
        .collect::<Vec<_>>()
        .join(Label::OR.get(locale))
}

/// Renders ordered tuples as mixed prose/mathematics spans.
pub(crate) fn tuple_spans(
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    locale: Locale,
    mixed: bool,
) -> Vec<TextSpan> {
    let opts = DisplayOpts {
        mixed_answers: mixed,
        ..DisplayOpts::default()
    };
    let mut spans = Vec::new();
    for (index, tuple) in tuples.iter().enumerate() {
        if index > 0 {
            spans.push(TextSpan::text(Label::OR.get(locale)));
        }
        spans.push(TextSpan::text("("));
        for (position, var) in vars.iter().enumerate() {
            let Some(value) = tuple.get(var) else {
                continue;
            };
            if position > 0 {
                spans.push(TextSpan::text(", "));
            }
            let equation = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), value.clone());
            spans.push(TextSpan::math(expr_to_display_with_opts(&equation, opts)));
        }
        spans.push(TextSpan::text(")"));
    }
    spans
}
