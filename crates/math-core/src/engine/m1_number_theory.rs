//! Stepwise school number theory: percentages, GCD, LCM, mod and prime factors.
//!
//! Every terminal step carries [`Obligation::NumberTheoryCheck`], which the
//! verifier recomputes from exact integers without calling this module.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, StepDetail, StepKind,
};
use crate::num::Int;

use super::steps_m1_arith::{ChainStep, chain, numeric};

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
    let values = arguments(args)?;
    let value = gcd_of(args)?;
    if values.len() == 2 {
        let divisions = euclid_divisions(&values[0], &values[1])?;
        if divisions.is_empty() {
            return Some(vec![terminal(
                "arith_gcd_euclid",
                Expr::Int(value.clone()),
                Vec::new(),
                vec![line_chain(vec![problem.clone(), Expr::Int(value)])],
            )]);
        }
        let calcs: Vec<CalcLine> = divisions
            .iter()
            .map(|(x, y, quotient, remainder)| {
                let subtraction = Expr::add(vec![
                    Expr::Int(x.clone()),
                    Expr::mul(vec![
                        Expr::int(-1),
                        Expr::Int(quotient.clone()),
                        Expr::Int(y.clone()),
                    ]),
                ]);
                line(subtraction, Expr::Int(remainder.clone()))
            })
            .collect();
        return Some(vec![terminal(
            "arith_gcd_euclid",
            Expr::Int(value),
            Vec::new(),
            calcs,
        )]);
    }
    let mut acc = values[0].abs();
    let mut lines = Vec::with_capacity(values.len() - 1);
    for next in &values[1..] {
        let rhs = next.abs();
        let g = acc.gcd(&rhs);
        lines.push(line(gcd_form(&acc, &rhs), Expr::Int(g.clone())));
        acc = g;
    }
    Some(vec![terminal(
        "arith_gcd_euclid",
        Expr::Int(value),
        Vec::new(),
        lines,
    )])
}

fn euclid_divisions(left: &Int, right: &Int) -> Option<Vec<(Int, Int, Int, Int)>> {
    let mut x = left.abs();
    let mut y = right.abs();
    let mut divisions = Vec::new();
    while !y.is_zero() {
        let quotient = x.checked_div_euclid(&y).ok()?;
        let remainder = x.checked_rem_euclid(&y).ok()?;
        divisions.push((x.clone(), y.clone(), quotient, remainder.clone()));
        x = y;
        y = remainder;
    }
    Some(divisions)
}

fn gcd_form(left: &Int, right: &Int) -> Expr {
    Expr::func(
        FuncKind::Gcd,
        vec![Expr::Int(left.clone()), Expr::Int(right.clone())],
    )
}

fn lcm_chain(problem: &Expr, args: &[Expr]) -> Option<Vec<ChainStep>> {
    let values = arguments(args)?;
    let value = lcm_of(args)?;
    if values.len() < 2 {
        return None;
    }
    let mut steps = Vec::new();
    let mut acc = values[0].abs();
    for (idx, next) in values[1..].iter().enumerate() {
        let rhs = next.abs();
        let g = acc.gcd(&rhs);
        let lhs = Expr::func(
            FuncKind::Lcm,
            vec![Expr::Int(acc.clone()), Expr::Int(rhs.clone())],
        );
        let (step_lcm, step_lines) = if !g.is_zero() {
            let out = acc.checked_div_exact(&g).ok()??.checked_mul(&rhs).ok()?;
            let ratio = Expr::mul(vec![
                Expr::Int(acc.clone()),
                Expr::Int(rhs.clone()),
                Expr::pow(Expr::Int(g.clone()), Expr::int(-1)),
            ]);
            let gcd_line = line(gcd_form(&acc, &rhs), Expr::Int(g));
            let lcm_line = line_chain(vec![lhs, ratio, Expr::Int(out.clone())]);
            (out, vec![gcd_line, lcm_line])
        } else {
            (Int::zero(), vec![line_chain(vec![lhs, Expr::int(0)])])
        };
        acc = step_lcm;
        let remaining = &values[idx + 2..];
        if remaining.is_empty() {
            steps.push(terminal(
                "arith_lcm_from_gcd",
                Expr::Int(value.clone()),
                Vec::new(),
                step_lines,
            ));
        } else {
            let mut next_args = vec![Expr::Int(acc.clone())];
            next_args.extend(remaining.iter().map(|v| Expr::Int(v.abs())));
            let mut step = chain(
                "arith_lcm_from_gcd",
                Expr::func(FuncKind::Lcm, next_args),
                Vec::new(),
            );
            step.obligation = Obligation::NumberTheoryCheck;
            step.detail = Some(StepDetail::Calculations(step_lines));
            steps.push(step);
        }
    }
    if steps.is_empty() {
        steps.push(terminal(
            "arith_lcm_from_gcd",
            Expr::Int(value.clone()),
            Vec::new(),
            vec![line_chain(vec![problem.clone(), Expr::Int(value)])],
        ));
    }
    Some(steps)
}

fn mod_chain(problem: &Expr, args: &[Expr]) -> Option<Vec<ChainStep>> {
    let [dividend_expr, divisor_expr] = args else {
        return None;
    };
    let dividend = closed_int(dividend_expr)?;
    let divisor = closed_int(divisor_expr)?;
    if divisor.is_zero() {
        return None;
    }
    let magnitude = divisor.abs();
    let mut remainder = dividend.checked_rem_euclid(&magnitude).ok()?;
    if divisor.is_negative() && !remainder.is_zero() {
        remainder = remainder.checked_sub(&magnitude).ok()?;
    }
    let quotient = dividend
        .checked_sub(&remainder)
        .ok()?
        .checked_div_exact(&divisor)
        .ok()
        .flatten()?;
    let subtraction = Expr::add(vec![
        Expr::Int(dividend),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::Int(quotient.clone()),
            Expr::Int(divisor),
        ]),
    ]);
    let lines = vec![line_chain(vec![
        problem.clone(),
        subtraction,
        Expr::Int(remainder.clone()),
    ])];
    Some(vec![terminal(
        "arith_mod_eval",
        Expr::Int(remainder.clone()),
        vec![Expr::Int(quotient), Expr::Int(remainder)],
        lines,
    )])
}

fn prime_factor_chain(args: &[Expr]) -> Option<Vec<ChainStep>> {
    let value = args.first().and_then(closed_int)?.to_i64()?;
    let magnitude = value.checked_abs()?;
    if !(2..=MAX_PRIME_FACTOR).contains(&magnitude) {
        return None;
    }
    let factors = factorize(magnitude)?;
    let final_form = prime_power_product(&factors);
    let final_form = if value < 0 {
        match final_form {
            Expr::Mul(mut items) => {
                items.insert(0, Expr::int(-1));
                Expr::mul(items)
            }
            other => Expr::mul(vec![Expr::int(-1), other]),
        }
    } else {
        final_form
    };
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

fn arguments(args: &[Expr]) -> Option<Vec<Int>> {
    args.iter().map(closed_int).collect()
}

/// Evaluates a closed number-theory expression to an exact integer.
fn closed_int(expr: &Expr) -> Option<Int> {
    if let Some(value) = numeric(expr) {
        return value.is_integer().then(|| value.numer());
    }
    match expr {
        Expr::Pow(base, exponent) => {
            let exp = u32::try_from(closed_int(exponent)?.to_i64()?).ok()?;
            let value = closed_int(base)?;
            if value.is_zero() && exp == 0 {
                return None;
            }
            value.checked_pow(exp).ok()
        }
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Int::zero(), |sum, x| sum.checked_add(&closed_int(x)?).ok()),
        Expr::Mul(xs) => xs.iter().try_fold(Int::one(), |product, x| {
            product.checked_mul(&closed_int(x)?).ok()
        }),
        Expr::Func(FuncKind::Gcd, args) => gcd_of(args),
        Expr::Func(FuncKind::Lcm, args) => lcm_of(args),
        Expr::Func(FuncKind::Mod, args) => {
            let [dividend, divisor] = args.as_slice() else {
                return None;
            };
            let dividend = closed_int(dividend)?;
            let divisor = closed_int(divisor)?;
            if divisor.is_zero() {
                return None;
            }
            let magnitude = divisor.abs();
            let mut remainder = dividend.checked_rem_euclid(&magnitude).ok()?;
            if divisor.is_negative() && !remainder.is_zero() {
                remainder = remainder.checked_sub(&magnitude).ok()?;
            }
            Some(remainder)
        }
        _ => None,
    }
}

fn gcd_of(args: &[Expr]) -> Option<Int> {
    let values = arguments(args)?;
    if values.is_empty() {
        return None;
    }
    Some(
        values
            .into_iter()
            .fold(Int::zero(), |total, value| total.gcd(&value)),
    )
}

fn lcm_of(args: &[Expr]) -> Option<Int> {
    let values = arguments(args)?;
    if values.is_empty() {
        return None;
    }
    let mut total = Int::one();
    for value in values {
        if value.is_zero() {
            return Some(Int::zero());
        }
        let divisor = total.gcd(&value);
        total = total
            .checked_div_exact(&divisor)
            .ok()
            .flatten()?
            .checked_mul(&value.abs())
            .ok()?;
    }
    Some(total)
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
