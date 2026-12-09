//! Stepwise school number theory: percentages, GCD, LCM, mod and prime factors.
//!
//! Every terminal step carries [`Obligation::NumberTheoryCheck`], which the
//! verifier recomputes from exact integers without calling this module.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, StepDetail, StepKind,
};
use crate::num::Int;

use super::steps_m1_arith::{ChainStep, chain, integer_value};

const MAX_PRIME_FACTOR: i64 = 1_000_000_000_000;

/// Builds the verified arithmetic chain for one number-theory call.
pub(crate) fn number_theory_chain(problem: &Expr) -> Option<Vec<ChainStep>> {
    match problem {
        Expr::Func(FuncKind::Gcd, args) => gcd_chain(problem, args),
        Expr::Func(FuncKind::Lcm, args) => lcm_chain(problem, args),
        Expr::Func(FuncKind::Mod, args) => mod_chain(problem, args),
        Expr::Func(FuncKind::PrimeFactor, args) => prime_factor_chain(args),
        _ => None,
    }
}

/// Rewrites every `p%` into `p/100`, returning `None` when nothing changed.
pub(crate) fn percent_rewrite(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Percent, args) => {
            let [argument] = args.as_slice() else {
                return None;
            };
            Some(Expr::mul(vec![
                argument.clone(),
                Expr::pow(Expr::int(100), Expr::int(-1)),
            ]))
        }
        Expr::Add(items) => map_sequence(items, Expr::add),
        Expr::Mul(items) => map_sequence(items, Expr::mul),
        Expr::Pow(base, exponent) => percent_rewrite(base)
            .map(|next| Expr::pow(next, exponent.as_ref().clone()))
            .or_else(|| {
                percent_rewrite(exponent).map(|next| Expr::pow(base.as_ref().clone(), next))
            }),
        Expr::Func(kind, args) => map_sequence(args, |next| Expr::Func(*kind, next)),
        Expr::Rel(op, left, right) => percent_rewrite(left)
            .map(|next| Expr::rel(*op, next, right.as_ref().clone()))
            .or_else(|| {
                percent_rewrite(right).map(|next| Expr::rel(*op, left.as_ref().clone(), next))
            }),
        _ => None,
    }
}

fn map_sequence(items: &[Expr], rebuild: impl Fn(Vec<Expr>) -> Expr) -> Option<Expr> {
    items.iter().enumerate().find_map(|(index, item)| {
        percent_rewrite(item).map(|next| {
            let mut updated = items.to_vec();
            updated[index] = next;
            rebuild(updated)
        })
    })
}

/// Builds the explicit `p% -> p/100` transform step.
pub(crate) fn percent_step(problem: &Expr) -> Option<ChainStep> {
    let after = percent_rewrite(problem)?;
    let mut step = chain("arith_percent_to_frac", after, Vec::new());
    step.detail = Some(StepDetail::Calculations(vec![line(
        problem.clone(),
        step.after.clone(),
    )]));
    if matches!(problem, Expr::Rel(_, _, _)) {
        step.obligation = Obligation::EqAddSub;
    }
    Some(step)
}

fn gcd_chain(problem: &Expr, args: &[Expr]) -> Option<Vec<ChainStep>> {
    let (left, right) = integer_pair(args)?;
    if left == 0 && right == 0 {
        return None;
    }
    let divisions = euclid_divisions(left, right)?;
    let value = divisions
        .last()
        .map_or_else(|| i128::from(left).abs(), |(_, y, _, _)| *y);
    let value = i64::try_from(value).ok()?;
    let mut forms = vec![problem.clone()];
    for (_, y, _, remainder) in &divisions {
        forms.push(gcd_form(*y, *remainder));
    }
    forms.push(Expr::int(value));
    let mut lines = vec![line_chain(forms)];
    for (x, y, quotient, remainder) in &divisions {
        let (x, y, quotient, remainder) = (
            i64::try_from(*x).ok()?,
            i64::try_from(*y).ok()?,
            i64::try_from(*quotient).ok()?,
            i64::try_from(*remainder).ok()?,
        );
        let subtraction = Expr::add(vec![
            Expr::int(x),
            Expr::mul(vec![Expr::int(-1), Expr::int(quotient), Expr::int(y)]),
        ]);
        lines.push(line(subtraction, Expr::int(remainder)));
    }
    Some(vec![terminal(
        "arith_gcd_euclid",
        Expr::int(value),
        Vec::new(),
        lines,
    )])
}

fn euclid_divisions(left: i64, right: i64) -> Option<Vec<(i128, i128, i128, i128)>> {
    let mut x = i128::from(left).abs();
    let mut y = i128::from(right).abs();
    let mut divisions = Vec::new();
    while y != 0 {
        let quotient = x / y;
        let remainder = x % y;
        divisions.push((x, y, quotient, remainder));
        x = y;
        y = remainder;
    }
    Some(divisions)
}

fn gcd_form(left: i128, right: i128) -> Expr {
    let left = i64::try_from(left).map_or(Expr::int(0), Expr::int);
    let right = i64::try_from(right).map_or(Expr::int(0), Expr::int);
    Expr::func(FuncKind::Gcd, vec![left, right])
}

fn lcm_chain(problem: &Expr, args: &[Expr]) -> Option<Vec<ChainStep>> {
    let (left, right) = integer_pair(args)?;
    if left == 0 || right == 0 {
        return None;
    }
    let divisor = Int::from_i64(left).gcd(&Int::from_i64(right)).to_i64()?;
    let product = Int::from_i64(left)
        .abs()
        .checked_mul(&Int::from_i64(right).abs())
        .ok()?
        .to_i64()?;
    let value = product.checked_div(divisor)?;
    let ratio = Expr::mul(vec![
        Expr::int(product),
        Expr::pow(Expr::int(divisor), Expr::int(-1)),
    ]);
    let lines = vec![line_chain(vec![problem.clone(), ratio, Expr::int(value)])];
    Some(vec![terminal(
        "arith_lcm_from_gcd",
        Expr::int(value),
        vec![Expr::int(divisor)],
        lines,
    )])
}

fn mod_chain(problem: &Expr, args: &[Expr]) -> Option<Vec<ChainStep>> {
    let (dividend, divisor) = integer_pair(args)?;
    if divisor <= 0 {
        return None;
    }
    let quotient = dividend.checked_div_euclid(divisor)?;
    let remainder = dividend.checked_rem_euclid(divisor)?;
    let subtraction = Expr::add(vec![
        Expr::int(dividend),
        Expr::mul(vec![Expr::int(-1), Expr::int(quotient), Expr::int(divisor)]),
    ]);
    let lines = vec![line_chain(vec![
        problem.clone(),
        subtraction,
        Expr::int(remainder),
    ])];
    Some(vec![terminal(
        "arith_mod_eval",
        Expr::int(remainder),
        vec![Expr::int(quotient), Expr::int(remainder)],
        lines,
    )])
}

fn prime_factor_chain(args: &[Expr]) -> Option<Vec<ChainStep>> {
    let value = args.first().and_then(integer_value)?;
    if !(2..=MAX_PRIME_FACTOR).contains(&value) {
        return None;
    }
    let factors = factorize(value)?;
    let final_form = prime_power_product(&factors);
    let forms = trial_division_forms(value, &factors, &final_form);
    let lines = vec![line_chain(forms)];
    Some(vec![terminal(
        "arith_prime_factor",
        final_form,
        Vec::new(),
        lines,
    )])
}

fn factorize(value: i64) -> Option<Vec<(i64, u32)>> {
    let mut remaining = value;
    let mut factors = Vec::new();
    let mut divisor = 2i64;
    while divisor.checked_mul(divisor)? <= remaining {
        let mut power = 0u32;
        while remaining % divisor == 0 {
            remaining /= divisor;
            power += 1;
        }
        if power > 0 {
            factors.push((divisor, power));
        }
        divisor = if divisor == 2 { 3 } else { divisor + 2 };
    }
    if remaining > 1 {
        factors.push((remaining, 1));
    }
    Some(factors)
}

fn prime_power_product(factors: &[(i64, u32)]) -> Expr {
    let mut items = Vec::with_capacity(factors.len());
    for (prime, power) in factors {
        items.push(if *power == 1 {
            Expr::int(*prime)
        } else {
            Expr::pow(Expr::int(*prime), Expr::int(i64::from(*power)))
        });
    }
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

/// Records `n = p^k * remaining` after each extracted prime.
fn trial_division_forms(value: i64, factors: &[(i64, u32)], final_form: &Expr) -> Vec<Expr> {
    let mut forms = vec![Expr::int(value)];
    let mut collected: Vec<Expr> = Vec::new();
    let mut remaining = value;
    for (prime, power) in factors {
        for _ in 0..*power {
            remaining /= prime;
            collected.push(Expr::int(*prime));
            forms.push(Expr::mul(vec![
                product_of(collected.clone()),
                Expr::int(remaining),
            ]));
        }
    }
    let last = forms.last().cloned().unwrap_or_else(|| Expr::int(value));
    if crate::display_ast::expr_to_display(final_form) != crate::display_ast::expr_to_display(&last)
    {
        forms.push(final_form.clone());
    }
    forms
}

fn product_of(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

fn integer_pair(args: &[Expr]) -> Option<(i64, i64)> {
    let [left, right] = args else {
        return None;
    };
    Some((integer_value(left)?, integer_value(right)?))
}

fn terminal(rule: &'static str, after: Expr, args: Vec<Expr>, lines: Vec<CalcLine>) -> ChainStep {
    let mut step = chain(rule, after.clone(), args);
    step.obligation = Obligation::NumberTheoryCheck;
    step.kind = StepKind::Conclusion;
    step.answer = Some(Answer::Expr(after));
    step.detail = Some(StepDetail::Calculations(lines));
    step
}

fn line(left: Expr, right: Expr) -> CalcLine {
    line_chain(vec![left, right])
}

fn line_chain(forms: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: forms,
        confidence: Confidence::Proved,
    }
}
