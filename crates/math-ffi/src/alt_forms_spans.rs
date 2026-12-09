//! TeX span builder for alternative answer representations (mixed fractions & decimals).

#![forbid(unsafe_code)]

use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, UnaryOp, expr_to_display, sort_roots_for_display,
};
use math_core::num::Rat;
use math_core::{Answer, Expr, Root};

use crate::alt_forms::{eval_f64, format_f64_digits, mixed_fraction, rational_decimal};
use crate::dto_display::TextSpanDto;

/// Derives deduplicated alternative display forms as rich TeX spans.
#[must_use]
pub fn alternative_form_spans(answer: &Answer, rendered_answer: &str) -> Vec<Vec<TextSpanDto>> {
    let keyed = match answer {
        Answer::Expr(expr) => expr_form_spans(expr),
        Answer::RootSet { roots, .. } if roots.len() == 1 => expr_form_spans(&roots[0].expr),
        Answer::RootSet { roots, .. } if (2..=4).contains(&roots.len()) => {
            root_set_form_spans(roots).unwrap_or_default()
        }
        Answer::Complex(form) => match expr_form_spans(&form.rectangular) {
            out if out.is_empty() => expr_form_spans(&form.modulus),
            out => out,
        },
        Answer::Series(value) => value.sum.as_ref().map(expr_form_spans).unwrap_or_default(),
        Answer::Eigen(result) if !result.pairs.is_empty() && result.pairs.len() <= 4 => result
            .pairs
            .iter()
            .map(|pair| {
                expr_form_spans(&pair.eigenvalue)
                    .into_iter()
                    .find(|(key, _)| key.starts_with('≈'))
            })
            .collect::<Option<Vec<_>>>()
            .unwrap_or_default(),
        _ => Vec::new(),
    };
    let mut seen = Vec::new();
    let mut out = Vec::new();
    for (key, spans) in keyed {
        if !key.is_empty() && key != rendered_answer && !seen.contains(&key) && !spans.is_empty() {
            seen.push(key);
            out.push(spans);
        }
    }
    out
}

fn expr_form_spans(expr: &Expr) -> Vec<(String, Vec<TextSpanDto>)> {
    match expr {
        Expr::Int(_) => Vec::new(),
        Expr::Rat(rat) => {
            let mut forms = Vec::new();
            if let (Some(key), Some(node)) = (mixed_fraction(rat), mixed_display(rat)) {
                forms.push((key, vec![TextSpanDto::math(node)]));
            }
            if let Some((dec, approx)) = rational_decimal(rat) {
                let key = if approx {
                    format!("≈ {dec}")
                } else {
                    dec.clone()
                };
                forms.push((key, decimal_spans(&dec, approx)));
            }
            forms
        }
        _ => eval_f64(expr)
            .and_then(format_f64_digits)
            .map(|dec| vec![(format!("≈ {dec}"), decimal_spans(&dec, true))])
            .unwrap_or_default(),
    }
}

fn root_set_form_spans(roots: &[Root]) -> Option<Vec<(String, Vec<TextSpanDto>)>> {
    let sorted = sort_roots_for_display(roots);
    let (mut mixed_keys, mut mixed_spans) = (Vec::new(), Vec::new());
    let (mut dec_keys, mut dec_spans) = (Vec::new(), Vec::new());
    let (mut has_mixed, mut has_non_int, mut any_approx) = (false, false, false);

    for (idx, root) in sorted.iter().enumerate() {
        if idx > 0 {
            mixed_spans.push(TextSpanDto::text(", "));
            dec_spans.push(TextSpanDto::text(", "));
        }
        match &root.expr {
            Expr::Int(n) => {
                let s = n.to_string();
                mixed_keys.push(s.clone());
                dec_keys.push(s);
                let node = expr_to_display(&root.expr);
                mixed_spans.push(TextSpanDto::math(node.clone()));
                dec_spans.push(TextSpanDto::math(node));
            }
            Expr::Rat(rat) => {
                has_non_int = true;
                let (dec, approx) = rational_decimal(rat)?;
                any_approx |= approx;
                if let (Some(m_key), Some(m_node)) = (mixed_fraction(rat), mixed_display(rat)) {
                    has_mixed = true;
                    mixed_keys.push(m_key);
                    mixed_spans.push(TextSpanDto::math(m_node));
                } else {
                    mixed_keys.push(rat.to_string());
                    mixed_spans.push(TextSpanDto::math(expr_to_display(&root.expr)));
                }
                dec_keys.push(dec.clone());
                dec_spans.push(TextSpanDto::math(number_display(&dec)));
            }
            other => {
                let dec = eval_f64(other).and_then(format_f64_digits)?;
                (has_non_int, any_approx) = (true, true);
                mixed_keys.push(other.to_string());
                mixed_spans.push(TextSpanDto::math(expr_to_display(other)));
                dec_keys.push(dec.clone());
                dec_spans.push(TextSpanDto::math(number_display(&dec)));
            }
        }
    }
    if !has_non_int {
        return None;
    }
    let mut out = Vec::new();
    if has_mixed {
        out.push((mixed_keys.join(", "), mixed_spans));
    }
    let joined = dec_keys.join(", ");
    if any_approx {
        let mut full = vec![TextSpanDto::text("≈ ")];
        full.extend(dec_spans);
        out.push((format!("≈ {joined}"), full));
    } else {
        out.push((joined, dec_spans));
    }
    Some(out)
}

fn mixed_display(rat: &Rat) -> Option<DisplayNode> {
    let (q, abs_p) = (rat.denom(), rat.numer().abs());
    if q.is_one() || abs_p <= q {
        return None;
    }
    let whole = abs_p.checked_div_euclid(&q).ok()?;
    let rem = abs_p.checked_rem_euclid(&q).ok()?;
    if whole.is_zero() || rem.is_zero() {
        return None;
    }
    let mixed = DisplayNode::new(DisplayNodeKind::Mixed {
        whole: Box::new(DisplayNode::atom(AtomKind::Number, whole.to_string())),
        num: Box::new(DisplayNode::atom(AtomKind::Number, rem.to_string())),
        den: Box::new(DisplayNode::atom(AtomKind::Number, q.to_string())),
    });
    if rat.is_negative() {
        Some(DisplayNode::new(DisplayNodeKind::Unary {
            op: UnaryOp::Neg,
            arg: Box::new(mixed),
        }))
    } else {
        Some(mixed)
    }
}

fn decimal_spans(dec: &str, approx: bool) -> Vec<TextSpanDto> {
    if approx {
        vec![
            TextSpanDto::text("≈ "),
            TextSpanDto::math(number_display(dec)),
        ]
    } else {
        vec![TextSpanDto::math(number_display(dec))]
    }
}

fn number_display(text: &str) -> DisplayNode {
    if let Some(unsigned) = text.strip_prefix('-') {
        DisplayNode::new(DisplayNodeKind::Unary {
            op: UnaryOp::Neg,
            arg: Box::new(DisplayNode::atom(AtomKind::Number, unsigned)),
        })
    } else {
        DisplayNode::atom(AtomKind::Number, text)
    }
}
