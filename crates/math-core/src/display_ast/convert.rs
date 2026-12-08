//! Conversion from the canonical `Expr` IR into the presentation tree.

use super::convert_ext::{calculus_kind, func_kind, func_name, structured_kind, tail_kind};
use super::order;
use super::{AtomKind, DelimKind, DisplayNode, DisplayNodeKind, DisplayOpts, UnaryOp};
use crate::ast::{Expr, FuncKind, MathConst, SymbolId};

/// Converts an expression using default display options.
#[must_use]
pub fn expr_to_display(expr: &Expr) -> DisplayNode {
    expr_to_display_with_opts(expr, DisplayOpts::default())
}

/// Converts an expression using explicit display options.
#[must_use]
pub fn expr_to_display_with_opts(expr: &Expr, opts: DisplayOpts) -> DisplayNode {
    DisplayNode::new(convert(expr, opts))
}

fn convert(expr: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) => scalar_kind(expr, opts),
        Expr::Pow(_, _) | Expr::Mul(_) | Expr::Add(_) => algebra_kind(expr, opts),
        Expr::Func(kind, list) => func_kind(*kind, list, opts),
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } => {
            calculus_kind(expr, opts)
        }
        Expr::EvalBar { .. } | Expr::Sum { .. } => tail_kind(expr, opts),
        _ => structured_kind(expr, opts),
    }
}

fn symbol_kind(symbol: &SymbolId) -> DisplayNodeKind {
    let text = symbol.as_str();
    let mut parts = text.split('_');
    if let (Some(base), Some(index), None) = (parts.next(), parts.next(), parts.next())
        && !base.is_empty()
        && !index.is_empty()
    {
        let kind = if index.chars().all(|ch| ch.is_ascii_digit()) {
            AtomKind::Number
        } else {
            AtomKind::Symbol
        };
        return DisplayNodeKind::Sub {
            base: Box::new(DisplayNode::atom(AtomKind::Symbol, base)),
            index: Box::new(DisplayNode::atom(kind, index)),
        };
    }
    DisplayNodeKind::Atom {
        kind: AtomKind::Symbol,
        text: text.to_owned(),
    }
}

fn algebra_kind(expr: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    match expr {
        Expr::Pow(base, exponent) => pow_kind(base, exponent, opts),
        Expr::Mul(factors) => mul_kind(factors, opts),
        Expr::Add(terms) => {
            let terms = order::ordered_add_terms(terms)
                .into_iter()
                .map(|term| expr_to_display_with_opts(term, opts))
                .collect();
            DisplayNodeKind::Add { terms }
        }
        _ => DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: expr.to_string(),
        },
    }
}

fn pow_kind(base: &Expr, exponent: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    if let Expr::Int(value) = exponent {
        if value.is_negative() {
            return reciprocal_kind(base, value, opts);
        }
        if is_direct_function(base)
            && let Some(order) = value.to_i64().and_then(|power| u8::try_from(power).ok())
            && order >= 2
            && let Expr::Func(kind, list) = base
        {
            return DisplayNodeKind::Func {
                name: func_name(*kind),
                order: 0,
                base: None,
                exp: Some(Box::new(DisplayNode::atom(
                    AtomKind::Number,
                    order.to_string(),
                ))),
                args: list
                    .iter()
                    .map(|arg| expr_to_display_with_opts(arg, opts))
                    .collect(),
            };
        }
    }
    DisplayNodeKind::Pow {
        base: Box::new(power_base(base, opts)),
        exp: boxed(exponent, opts),
    }
}

fn reciprocal_kind(base: &Expr, exponent: &crate::num::Int, opts: DisplayOpts) -> DisplayNodeKind {
    let magnitude = exponent.abs();
    let den = if magnitude.is_one() {
        // Fraction bar visually groups a sole denominator expression in 2D math.
        expr_to_display_with_opts(base, opts)
    } else {
        DisplayNode::new(DisplayNodeKind::Pow {
            base: Box::new(power_base(base, opts)),
            exp: Box::new(DisplayNode::atom(AtomKind::Number, magnitude.to_string())),
        })
    };
    DisplayNodeKind::Frac {
        num: Box::new(DisplayNode::atom(AtomKind::Number, "1")),
        den: Box::new(den),
    }
}

fn is_direct_function(expr: &Expr) -> bool {
    let Expr::Func(kind, list) = expr else {
        return false;
    };
    list.len() == 1
        && matches!(
            kind,
            FuncKind::Sin
                | FuncKind::Cos
                | FuncKind::Tan
                | FuncKind::Cot
                | FuncKind::Sec
                | FuncKind::Csc
                | FuncKind::Sinh
                | FuncKind::Cosh
                | FuncKind::Tanh
                | FuncKind::Coth
                | FuncKind::Sech
                | FuncKind::Csch
        )
}

fn power_base(base: &Expr, opts: DisplayOpts) -> DisplayNode {
    let node = expr_to_display_with_opts(base, opts);
    let parens = matches!(
        base,
        Expr::Add(_) | Expr::Mul(_) | Expr::Rat(_) | Expr::Pow(_, _) | Expr::Func(_, _)
    ) || matches!(base, Expr::Int(value) if value.is_negative());
    if parens {
        DisplayNode::new(DisplayNodeKind::Delimited {
            kind: DelimKind::Paren,
            inner: Box::new(node),
        })
    } else {
        node
    }
}

fn mul_kind(factors: &[Expr], opts: DisplayOpts) -> DisplayNodeKind {
    // Keep products of multiple explicit fractions visually separate (`a/b · c/d`).
    let rat_count = factors
        .iter()
        .filter(|factor| matches!(factor, Expr::Rat(_)))
        .count();
    let has_recip = factors
        .iter()
        .any(|factor| matches!(factor, Expr::Pow(_, exp) if matches!(exp.as_ref(), Expr::Int(v) if v.is_negative())));
    if rat_count >= 2 && !has_recip {
        return DisplayNodeKind::Mul {
            factors: factors
                .iter()
                .map(|factor| expr_to_display_with_opts(factor, opts))
                .collect(),
        };
    }
    let (negative, mut numerator, mut denominator) = order::split_product(factors);
    order::sort_product_factors(&mut numerator);
    order::sort_product_factors(&mut denominator);
    let unit = denominator
        .iter()
        .all(|factor| matches!(factor, Expr::Int(value) if value.is_one()));
    let num = product_node(&numerator, opts, !unit);
    let kind = if unit {
        num.node
    } else {
        let den = product_node(&denominator, opts, true);
        DisplayNodeKind::Frac {
            num: Box::new(num),
            den: Box::new(den),
        }
    };
    apply_sign(kind, negative)
}

fn product_node(factors: &[Expr], opts: DisplayOpts, in_fraction: bool) -> DisplayNode {
    let non_unit: Vec<&Expr> = factors
        .iter()
        .filter(|factor| !matches!(factor, Expr::Int(value) if value.is_one()))
        .collect();
    if non_unit.is_empty() {
        return DisplayNode::atom(AtomKind::Number, "1");
    }
    if non_unit.len() == 1 {
        let sole = non_unit[0];
        let node = expr_to_display_with_opts(sole, opts);
        if matches!(sole, Expr::Add(_)) && !in_fraction {
            return DisplayNode::new(DisplayNodeKind::Delimited {
                kind: DelimKind::Paren,
                inner: Box::new(node),
            });
        }
        return node;
    }
    let nodes = non_unit
        .into_iter()
        .map(|factor| {
            let node = expr_to_display_with_opts(factor, opts);
            if matches!(factor, Expr::Add(_)) {
                DisplayNode::new(DisplayNodeKind::Delimited {
                    kind: DelimKind::Paren,
                    inner: Box::new(node),
                })
            } else {
                node
            }
        })
        .collect();
    DisplayNode::new(DisplayNodeKind::Mul { factors: nodes })
}

pub(super) fn boxed(expr: &Expr, opts: DisplayOpts) -> Box<DisplayNode> {
    Box::new(expr_to_display_with_opts(expr, opts))
}

fn apply_sign(kind: DisplayNodeKind, negative: bool) -> DisplayNodeKind {
    if negative {
        DisplayNodeKind::Unary {
            op: UnaryOp::Neg,
            arg: Box::new(DisplayNode::new(kind)),
        }
    } else {
        kind
    }
}

fn scalar_kind(expr: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    match expr {
        Expr::Int(value) => {
            let kind = DisplayNodeKind::Atom {
                kind: AtomKind::Number,
                text: value.abs().to_string(),
            };
            apply_sign(kind, value.is_negative())
        }
        Expr::Rat(value) if opts.mixed_answers => mixed_rat_kind(value),
        Expr::Rat(value) => {
            let num = DisplayNode::atom(AtomKind::Number, value.numer().abs().to_string());
            let den = DisplayNode::atom(AtomKind::Number, value.denom().to_string());
            let kind = DisplayNodeKind::Frac {
                num: Box::new(num),
                den: Box::new(den),
            };
            apply_sign(kind, value.is_negative())
        }
        Expr::Const(value) => {
            let text = match value {
                MathConst::Pi => "pi",
                MathConst::E => "e",
                MathConst::I => "i",
                MathConst::Infinity => "inf",
            };
            DisplayNodeKind::Atom {
                kind: AtomKind::Const,
                text: text.to_owned(),
            }
        }
        Expr::Symbol(symbol) => symbol_kind(symbol),
        _ => DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: expr.to_string(),
        },
    }
}

/// Renders an improper rational answer as `whole num/den` when eligible.
fn mixed_rat_kind(value: &crate::num::Rat) -> DisplayNodeKind {
    let numer = value.numer().abs();
    let denom = value.denom();
    if denom.to_i64().is_none_or(|den| den <= 1) {
        return improper_kind(value);
    }
    let Ok(whole) = numer.checked_div_euclid(&denom) else {
        return improper_kind(value);
    };
    if numer <= denom {
        return improper_kind(value);
    }
    let Ok(remainder) = numer.checked_rem_euclid(&denom) else {
        return improper_kind(value);
    };
    if remainder.is_zero() {
        return improper_kind(value);
    }
    let kind = DisplayNodeKind::Mixed {
        whole: Box::new(DisplayNode::atom(AtomKind::Number, whole.to_string())),
        num: Box::new(DisplayNode::atom(AtomKind::Number, remainder.to_string())),
        den: Box::new(DisplayNode::atom(AtomKind::Number, denom.to_string())),
    };
    apply_sign(kind, value.is_negative())
}

fn improper_kind(value: &crate::num::Rat) -> DisplayNodeKind {
    let num = DisplayNode::atom(AtomKind::Number, value.numer().abs().to_string());
    let den = DisplayNode::atom(AtomKind::Number, value.denom().to_string());
    let kind = DisplayNodeKind::Frac {
        num: Box::new(num),
        den: Box::new(den),
    };
    apply_sign(kind, value.is_negative())
}
