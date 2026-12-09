//! Textbook presentation ordering and deterministic root sorting.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, Root};

/// Key used to order summands for display.
struct TermKey {
    bucket: u8,
    derivative: u8,
    degree: u32,
    negative: bool,
    const_class: u8,
    name: Option<String>,
}

/// Returns summands in textbook presentation order.
pub(crate) fn ordered_add_terms(terms: &[Expr]) -> Vec<&Expr> {
    let mut flat = Vec::with_capacity(terms.len());
    collect_add_terms(terms, &mut flat);
    let mut keyed: Vec<(TermKey, &Expr)> = flat
        .into_iter()
        .map(|term| (term_key(term), term))
        .collect();
    keyed.sort_by(|(left_key, left), (right_key, right)| {
        key_cmp(left_key, right_key).then_with(|| {
            if left_key.bucket == 1 && right_key.bucket == 1 {
                Ordering::Equal
            } else {
                left.cmp(right)
            }
        })
    });
    keyed.into_iter().map(|(_, term)| term).collect()
}

fn collect_add_terms<'a>(terms: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for term in terms {
        if let Expr::Add(inner) = term {
            collect_add_terms(inner, out);
        } else {
            out.push(term);
        }
    }
}

/// Sorts product factors into coefficients, constants, symbols, then compounds.
pub(crate) fn sort_product_factors(factors: &mut [Expr]) {
    factors.sort_by(|left, right| {
        factor_class(left)
            .cmp(&factor_class(right))
            .then_with(|| left.cmp(right))
    });
}

fn term_key(term: &Expr) -> TermKey {
    let b = bucket(term);
    TermKey {
        bucket: b,
        derivative: derivative_order(term),
        degree: degree(term),
        negative: term_is_negative(term),
        const_class: if b == 1 { const_class(term) } else { 0 },
        name: first_symbol(term),
    }
}

fn key_cmp(left: &TermKey, right: &TermKey) -> Ordering {
    left.bucket
        .cmp(&right.bucket)
        .then_with(|| right.derivative.cmp(&left.derivative))
        .then_with(|| right.degree.cmp(&left.degree))
        .then_with(|| left.negative.cmp(&right.negative))
        .then_with(|| left.const_class.cmp(&right.const_class))
        .then_with(|| left.name.cmp(&right.name))
}

fn const_class(term: &Expr) -> u8 {
    match term {
        Expr::Int(_) | Expr::Rat(_) => 0,
        Expr::Mul(items)
            if items
                .iter()
                .all(|item| matches!(item, Expr::Int(_) | Expr::Rat(_))) =>
        {
            let non_unit = items.iter().filter(|item| !is_signed_unit(item)).count();
            if non_unit <= 1 { 0 } else { 1 }
        }
        _ => 2,
    }
}

fn is_signed_unit(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.abs().is_one(),
        Expr::Rat(value) => value.abs().is_one(),
        _ => false,
    }
}

/// True when a summand carries a leading minus sign.
fn term_is_negative(term: &Expr) -> bool {
    match term {
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative(),
        Expr::Mul(items) => items.iter().filter(|item| leading_negative(item)).count() % 2 == 1,
        _ => false,
    }
}

fn leading_negative(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative(),
        _ => false,
    }
}

fn bucket(term: &Expr) -> u8 {
    if contains_imaginary(term) {
        2
    } else if !term.free_symbols().is_empty() {
        0
    } else {
        1
    }
}

fn contains_imaginary(expr: &Expr) -> bool {
    match expr {
        Expr::Const(MathConst::I) => true,
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(contains_imaginary)
        }
        Expr::Pow(base, exponent) => contains_imaginary(base) || contains_imaginary(exponent),
        Expr::Func(_, args) | Expr::FuncCall { args, .. } => args.iter().any(contains_imaginary),
        Expr::Rel(_, left, right) => contains_imaginary(left) || contains_imaginary(right),
        Expr::Det(inner) | Expr::Deriv { body: inner, .. } => contains_imaginary(inner),
        Expr::Limit { body, point, .. } => contains_imaginary(body) || contains_imaginary(point),
        Expr::Integral { body, bounds, .. } => {
            contains_imaginary(body)
                || bounds
                    .as_ref()
                    .is_some_and(|(lo, hi)| contains_imaginary(lo) || contains_imaginary(hi))
        }
        Expr::EvalBar {
            body, lower, upper, ..
        }
        | Expr::Sum {
            body, lower, upper, ..
        } => contains_imaginary(body) || contains_imaginary(lower) || contains_imaginary(upper),
        Expr::Matrix(rows) => rows.iter().any(|row| row.iter().any(contains_imaginary)),
        _ => false,
    }
}

fn first_symbol(expr: &Expr) -> Option<String> {
    expr.free_symbols()
        .into_iter()
        .next()
        .map(|symbol| symbol.as_str().to_owned())
}

fn derivative_order(expr: &Expr) -> u8 {
    match expr {
        Expr::Deriv { order, .. } | Expr::FuncCall { order, .. } => *order,
        Expr::Mul(items) => items.iter().map(derivative_order).max().unwrap_or(0),
        _ => 0,
    }
}

fn degree(expr: &Expr) -> u32 {
    match expr {
        Expr::Symbol(_) => 1,
        Expr::Pow(base, exponent) => {
            let base_degree = degree(base);
            match exponent.as_ref() {
                Expr::Int(value) if value.is_positive() && base_degree > 0 => value
                    .to_i64()
                    .and_then(|power| u32::try_from(power).ok())
                    .map_or(base_degree, |power| base_degree.saturating_mul(power)),
                _ => base_degree,
            }
        }
        Expr::Mul(items) => items
            .iter()
            .fold(0u32, |total, item| total.saturating_add(degree(item))),
        _ => 0,
    }
}

fn factor_class(expr: &Expr) -> u8 {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => 0,
        Expr::Const(_) => 1,
        Expr::Symbol(_) => 2,
        Expr::Pow(base, _) if matches!(base.as_ref(), Expr::Symbol(_)) => 2,
        _ => 3,
    }
}

/// Splits product factors into an overall sign, numerator and denominator.
pub(crate) fn split_product(factors: &[Expr]) -> (bool, Vec<Expr>, Vec<Expr>) {
    let mut negative = false;
    let mut numerator = Vec::new();
    let mut denominator = Vec::new();
    collect_product_factors(factors, &mut negative, &mut numerator, &mut denominator);
    (negative, numerator, denominator)
}

fn is_fraction_product(factors: &[Expr]) -> bool {
    factors.iter().any(|item| {
        matches!(item, Expr::Rat(_))
            || matches!(item, Expr::Pow(_, exp) if matches!(exp.as_ref(), Expr::Int(v) if v.is_negative())
                || matches!(exp.as_ref(), Expr::Rat(v) if v.is_negative()))
    })
}

fn collect_product_factors(
    factors: &[Expr],
    negative: &mut bool,
    numerator: &mut Vec<Expr>,
    denominator: &mut Vec<Expr>,
) {
    for factor in factors {
        match factor {
            Expr::Mul(inner) if !is_fraction_product(inner) => {
                collect_product_factors(inner, negative, numerator, denominator);
            }
            Expr::Int(value) if value.is_negative() => {
                *negative = !*negative;
                numerator.push(Expr::Int(value.abs()));
            }
            Expr::Int(_) => numerator.push(factor.clone()),
            Expr::Rat(value) if value.is_negative() => {
                *negative = !*negative;
                push_rat(&value.abs(), numerator, denominator);
            }
            Expr::Rat(value) => push_rat(value, numerator, denominator),
            Expr::Pow(base, exponent) => split_pow(base, exponent, numerator, denominator),
            _ => numerator.push(factor.clone()),
        }
    }
}

fn push_rat(value: &crate::num::Rat, numerator: &mut Vec<Expr>, denominator: &mut Vec<Expr>) {
    numerator.push(Expr::Int(value.numer()));
    denominator.push(Expr::Int(value.denom()));
}

fn split_pow(base: &Expr, exponent: &Expr, numerator: &mut Vec<Expr>, denominator: &mut Vec<Expr>) {
    match exponent {
        Expr::Int(value) if value.is_negative() => {
            let magnitude = value.abs();
            denominator.push(if magnitude.is_one() {
                base.clone()
            } else {
                Expr::pow(base.clone(), Expr::Int(magnitude))
            });
        }
        Expr::Rat(value) if value.is_negative() => {
            denominator.push(Expr::pow(base.clone(), Expr::Rat(value.abs())));
        }
        _ => numerator.push(Expr::pow(base.clone(), exponent.clone())),
    }
}

/// Orders roots by constant real value, then by the canonical expression order.
#[must_use]
pub fn sort_roots_for_display(roots: &[Root]) -> Vec<Root> {
    let mut keyed: Vec<(Option<f64>, &Root)> = roots
        .iter()
        .map(|root| (eval_real(&root.expr), root))
        .collect();
    keyed.sort_by(
        |(left_value, left), (right_value, right)| match (left_value, right_value) {
            (Some(left_value), Some(right_value)) => left_value
                .total_cmp(right_value)
                .then_with(|| root_cmp(left, right)),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => root_cmp(left, right),
        },
    );
    keyed.into_iter().map(|(_, root)| root.clone()).collect()
}

fn root_cmp(left: &Root, right: &Root) -> Ordering {
    left.expr
        .cmp(&right.expr)
        .then_with(|| left.multiplicity.cmp(&right.multiplicity))
}

fn int_to_f64(value: &crate::num::Int) -> Option<f64> {
    value
        .to_i64()
        .map(|n| n as f64)
        .or_else(|| value.to_string().parse::<f64>().ok())
        .filter(|v| v.is_finite())
}

/// Evaluates a constant real expression, rejecting non-real or non-finite values.
fn eval_real(expr: &Expr) -> Option<f64> {
    let value = match expr {
        Expr::Int(value) => int_to_f64(value)?,
        Expr::Rat(value) => int_to_f64(&value.numer())? / int_to_f64(&value.denom())?,
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Const(MathConst::I | MathConst::Infinity) => return None,
        Expr::Add(items) => items
            .iter()
            .try_fold(0.0, |total, item| Some(total + eval_real(item)?))?,
        Expr::Mul(items) => items
            .iter()
            .try_fold(1.0, |product, item| Some(product * eval_real(item)?))?,
        Expr::Pow(base, exponent) => eval_pow(eval_real(base)?, eval_real(exponent)?)?,
        Expr::Func(kind, args) => eval_func(*kind, args)?,
        _ => return None,
    };
    value.is_finite().then_some(value)
}

fn eval_pow(base: f64, exponent: f64) -> Option<f64> {
    if base == 0.0 && exponent < 0.0 {
        return None;
    }
    if base < 0.0 && exponent.fract() != 0.0 {
        return None;
    }
    Some(base.powf(exponent))
}

fn eval_func(kind: FuncKind, args: &[Expr]) -> Option<f64> {
    let first = eval_real(args.first()?)?;
    let value = match kind {
        FuncKind::Sqrt => first.sqrt(),
        FuncKind::Root => eval_root(first, eval_real(args.get(1)?)?)?,
        FuncKind::Abs => first.abs(),
        FuncKind::Ln if first > 0.0 => first.ln(),
        FuncKind::Log10 if first > 0.0 => first.log10(),
        FuncKind::Log => eval_log(first, eval_real(args.get(1)?)?)?,
        FuncKind::Sin => first.sin(),
        FuncKind::Cos => first.cos(),
        FuncKind::Tan => first.tan(),
        FuncKind::Cot => 1.0 / first.tan(),
        FuncKind::Sec => 1.0 / first.cos(),
        FuncKind::Csc => 1.0 / first.sin(),
        FuncKind::Asin if (-1.0..=1.0).contains(&first) => first.asin(),
        FuncKind::Acos if (-1.0..=1.0).contains(&first) => first.acos(),
        FuncKind::Atan => first.atan(),
        FuncKind::Acot => core::f64::consts::FRAC_PI_2 - first.atan(),
        FuncKind::Sinh => first.sinh(),
        FuncKind::Cosh => first.cosh(),
        FuncKind::Tanh => first.tanh(),
        FuncKind::Coth => 1.0 / first.tanh(),
        FuncKind::Sech => 1.0 / first.cosh(),
        FuncKind::Csch => 1.0 / first.sinh(),
        _ => return None,
    };
    value.is_finite().then_some(value)
}

fn eval_root(degree: f64, radicand: f64) -> Option<f64> {
    if degree == 0.0 {
        return None;
    }
    if radicand < 0.0 {
        return (degree.fract() == 0.0 && degree % 2.0 != 0.0)
            .then(|| -(-radicand).powf(1.0 / degree));
    }
    Some(radicand.powf(1.0 / degree))
}

fn eval_log(argument: f64, base: f64) -> Option<f64> {
    if argument > 0.0 && base > 0.0 && base != 1.0 {
        Some(argument.ln() / base.ln())
    } else {
        None
    }
}
