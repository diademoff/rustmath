//! Exact constant evaluation shared by the M1 arithmetic chains.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, StepDetail, StepKind,
    Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::rat_expr;

pub(crate) struct ChainStep {
    pub(crate) rule: &'static str,
    pub(crate) after: Expr,
    pub(crate) obligation: Obligation,
    pub(crate) args: Vec<Expr>,
    pub(crate) answer: Option<Answer>,
    pub(crate) detail: Option<StepDetail>,
    pub(crate) kind: StepKind,
}

pub(crate) fn chain(rule: &'static str, after: Expr, args: Vec<Expr>) -> ChainStep {
    ChainStep {
        rule,
        after,
        obligation: Obligation::ExprIdentity,
        args,
        answer: None,
        detail: None,
        kind: StepKind::Transform,
    }
}

pub(crate) fn numeric(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        Expr::Pow(base, exponent) if integer_value(exponent) == Some(-1) => {
            let value = numeric(base)?;
            (!value.is_zero()).then(|| value.checked_recip().ok())?
        }
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |total, item| {
            total.checked_mul(&numeric(item)?).ok()
        }),
        Expr::Add(items) => items.iter().try_fold(Rat::zero(), |total, item| {
            total.checked_add(&numeric(item)?).ok()
        }),
        _ => None,
    }
}

pub(crate) fn integer_value(expr: &Expr) -> Option<i64> {
    let value = numeric(expr)?;
    value.is_integer().then(|| value.numer().to_i64()).flatten()
}

pub(crate) fn gcd(left: i64, right: i64) -> i64 {
    let (mut a, mut b) = (
        i128::from(left).unsigned_abs(),
        i128::from(right).unsigned_abs(),
    );
    while b != 0 {
        (a, b) = (b, a % b);
    }
    i64::try_from(a).unwrap_or(1)
}

pub(crate) fn lcm(left: i64, right: i64) -> i64 {
    if left == 0 || right == 0 {
        return 0;
    }
    let g = i128::from(gcd(left, right)).max(1);
    let a = i128::from(left).unsigned_abs() / g.unsigned_abs();
    let prod = a.saturating_mul(i128::from(right).unsigned_abs());
    i64::try_from(prod).unwrap_or(0)
}

pub(crate) fn answer_last(steps: &mut Vec<ChainStep>) {
    if let Some(last) = steps.last() {
        let value = canon(&last.after).unwrap_or_else(|_| last.after.clone());
        if value != last.after && !crate::verify::is_no_op(&last.after, &value) {
            steps.push(chain("kernel_eval_exact_arith", value.clone(), Vec::new()));
        }
    }
    if let Some(last) = steps.last_mut() {
        let value = canon(&last.after).unwrap_or_else(|_| last.after.clone());
        last.answer = Some(Answer::Expr(value));
    }
}

pub(crate) fn leaf_number(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Mul(factors) if factors.len() == 2 => {
            (factors[0] == Expr::int(-1) && matches!(factors[1], Expr::Int(_) | Expr::Rat(_)))
                || is_reduced_int_fraction(&factors[0], &factors[1])
        }
        _ => false,
    }
}

fn is_reduced_int_fraction(numer: &Expr, denom_pow: &Expr) -> bool {
    let (Some(n), Expr::Pow(den, exp)) = (integer_value(numer), denom_pow) else {
        return false;
    };
    let (Some(d), Some(-1)) = (integer_value(den), integer_value(exp)) else {
        return false;
    };
    d > 1 && gcd(n, d) == 1
}

fn reducible_int_fraction(items: &[Expr]) -> Option<Expr> {
    let [numer, Expr::Pow(den, exp)] = items else {
        return None;
    };
    let (n, d, -1) = (
        integer_value(numer)?,
        integer_value(den)?,
        integer_value(exp)?,
    ) else {
        return None;
    };
    if d == 0 || (d > 1 && gcd(n, d) == 1) {
        return None;
    }
    let value = Rat::from_i64(n).checked_div(&Rat::from_i64(d)).ok()?;
    Some(rat_expr(&value))
}

pub(crate) fn pow_int(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let base = numeric(base)?;
    let power = integer_value(exponent)?;
    let power = i32::try_from(power).ok()?;
    if base.is_zero() && power <= 0 {
        return None;
    }
    Some(rat_expr(&base.checked_pow(power).ok()?))
}

pub(crate) fn sqrt_perfect_square(value: &Expr) -> Option<Expr> {
    let value = numeric(value)?;
    if value.is_negative() {
        return None;
    }
    Some(rat_expr(&value.checked_exact_sqrt().ok()??))
}

pub(crate) fn eval_exact_arith(expr: &Expr) -> Option<Expr> {
    let after = canon(expr).ok()?;
    (after != *expr && !crate::verify::is_no_op(expr, &after)).then_some(after)
}

pub(crate) fn eval_children(items: &[Expr], whole: &Expr) -> Option<(Expr, &'static str)> {
    if let Expr::Mul(_) = whole
        && let Some(reduced) = reducible_int_fraction(items)
    {
        return Some((reduced, "reduce_fraction"));
    }
    for (index, item) in items.iter().enumerate() {
        if leaf_number(item) {
            continue;
        }
        if let Some((replacement, rule)) = one_eval_step_rule(item) {
            let mut next = items.to_vec();
            next[index] = replacement;
            return Some((
                match whole {
                    Expr::Add(_) => Expr::add(next),
                    _ => Expr::mul(next),
                },
                rule,
            ));
        }
    }
    if items.iter().all(leaf_number)
        && let Some(after) = eval_exact_arith(whole)
    {
        let rule = match whole {
            Expr::Add(_) if items.len() == 2 && numeric(&items[1])?.is_negative() => "sub",
            Expr::Add(_) => "add",
            Expr::Mul(_) => "mul",
            _ => "kernel_eval_exact_arith",
        };
        return Some((after, rule));
    }
    fold_partial_numeric(items, whole)
}

fn fold_partial_numeric(items: &[Expr], whole: &Expr) -> Option<(Expr, &'static str)> {
    let (nums, rest): (Vec<_>, Vec<_>) = items.iter().cloned().partition(leaf_number);
    if nums.len() < 2 || rest.is_empty() {
        return None;
    }
    let (sub, rule) = match whole {
        Expr::Add(_) => (Expr::add(nums), "add"),
        Expr::Mul(_) => (Expr::mul(nums), "mul"),
        _ => return None,
    };
    let folded = eval_exact_arith(&sub)?;
    let mut combined = rest;
    combined.push(folded);
    let rebuilt = match whole {
        Expr::Add(_) => Expr::add(combined),
        _ => Expr::mul(combined),
    };
    Some((rebuilt, rule))
}

fn step_const_rational_power(base: &Expr, exponent: &Expr) -> Option<(Expr, &'static str)> {
    let exp_rat = numeric(exponent)?;
    if exp_rat.is_integer() {
        return None;
    }
    let deg = u32::try_from(exp_rat.denom().to_i64()?).ok()?;
    if deg < 2 {
        return None;
    }
    let base_rat = numeric(base)?;
    if exp_rat.is_negative() && !base_rat.is_zero() {
        let recip = base_rat.checked_recip().ok()?;
        let pos_exp = exp_rat.neg_val();
        return Some((
            Expr::pow(rat_expr(&recip), rat_expr(&pos_exp)),
            "arith_negative_power",
        ));
    }
    let power = i32::try_from(exp_rat.numer().to_i64()?).ok()?;
    let reduced = super::powers_logs_eval::one_const_power_abs_step(&Expr::pow(
        rat_expr(&base_rat),
        Expr::rat(1, i64::from(deg)),
    ))?;
    if power > 1 {
        return Some((
            Expr::pow(reduced, Expr::int(i64::from(power))),
            "root_nth_exact",
        ));
    }
    Some((reduced, "root_nth_exact"))
}

pub(crate) fn one_eval_step_rule(expr: &Expr) -> Option<(Expr, &'static str)> {
    match expr {
        Expr::Add(items) | Expr::Mul(items) => eval_children(items, expr),
        Expr::Pow(base, exponent) => {
            if !leaf_number(base)
                && let Some((next, rule)) = one_eval_step_rule(base)
            {
                return Some((Expr::pow(next, exponent.as_ref().clone()), rule));
            }
            if !leaf_number(exponent)
                && let Some((next, rule)) = one_eval_step_rule(exponent)
            {
                return Some((Expr::pow(base.as_ref().clone(), next), rule));
            }
            if let Some(stepped) = step_const_rational_power(base, exponent) {
                return Some(stepped);
            }
            if let Some(reduced) = super::powers_logs_eval::one_const_power_abs_step(expr) {
                return Some((reduced, "kernel_eval_exact_arith"));
            }
            let value = pow_int(base, exponent)?;
            let rule =
                if exponent.as_ref() == &Expr::int(-1) && matches!(base.as_ref(), Expr::Rat(_)) {
                    "div_fractions"
                } else if integer_value(exponent)? < 0 {
                    "arith_negative_power"
                } else {
                    "pow_int"
                };
            Some((value, rule))
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            super::powers_logs_eval::one_const_power_abs_step(expr)
                .map(|val| (val, "powers_logs_abs"))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if !leaf_number(&args[0])
                && let Some((next, rule)) = one_eval_step_rule(&args[0])
            {
                return Some((Expr::func(FuncKind::Sqrt, vec![next]), rule));
            }
            sqrt_perfect_square(&args[0]).map(|val| (val, "sqrt_perfect_square"))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if args[0] == Expr::int(2) {
                return sqrt_perfect_square(&args[1]).map(|val| (val, "sqrt_perfect_square"));
            }
            eval_exact_arith(expr).map(|val| (val, "root_nth_exact"))
        }
        _ => None,
    }
}

/// The rule applies to the single changed operand, even inside a numerator or denominator.
pub(super) fn reduction_detail(before: &Expr, after: &Expr, rule: &str) -> Option<StepDetail> {
    match (before, after) {
        (Expr::Add(a), Expr::Add(b))
        | (Expr::Mul(a), Expr::Mul(b))
        | (Expr::Func(_, a), Expr::Func(_, b))
            if a.len() == b.len() =>
        {
            let (left, right) = a.iter().zip(b).find(|(l, r)| l != r)?;
            reduction_detail(left, right, rule)
        }
        (Expr::Pow(a, n), Expr::Pow(b, m)) if n == m => reduction_detail(a, b, rule),
        (Expr::Pow(a, n), Expr::Pow(b, m)) if a == b => reduction_detail(n, m, rule),
        (Expr::Pow(base, exponent), Expr::Int(_) | Expr::Rat(_))
            if rule == "arith_negative_power" =>
        {
            let power = integer_value(exponent)?.checked_neg()?;
            if power <= 1 {
                return None;
            }
            let reciprocal = numeric(base)?.checked_recip().ok()?;
            let positive = Expr::pow(rat_expr(&reciprocal), Expr::int(power));
            Some(super::eval_chain::equality(vec![
                before.clone(),
                positive,
                after.clone(),
            ]))
        }
        (Expr::Add(_), _) if matches!(rule, "add" | "sub") => {
            super::eval_chain::fraction_sum(before, after)
        }
        (Expr::Mul(_), _) if rule == "reduce_fraction" => Some(super::eval_chain::equality(vec![
            before.clone(),
            after.clone(),
        ])),
        (Expr::Mul(_), _) if rule == "mul" => {
            let line = super::steps_m1_m2::product_calculation(before, after)?;
            (line.chain.len() > 2).then(|| StepDetail::Calculations(vec![line]))
        }
        _ => None,
    }
}

pub(crate) fn eval_chain(expr: &Expr) -> Result<Vec<ChainStep>, Unsupported> {
    let mut steps = Vec::new();
    let mut current = expr.clone();
    for _ in 0..32 {
        let Some((next, rule)) = one_eval_step_rule(&current) else {
            break;
        };
        if steps.len() >= 16 {
            break;
        }
        if crate::display_ast::expr_to_display(&current)
            == crate::display_ast::expr_to_display(&next)
        {
            current = next;
            continue;
        }
        let mut step = chain(rule, next.clone(), Vec::new());
        step.detail = reduction_detail(&current, &next, rule);
        steps.push(step);
        current = next;
    }
    answer_last(&mut steps);
    Ok(steps)
}

pub(crate) fn arithmetic_final(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let value = canon(current)?;
    let answer = Answer::Expr(value.clone());
    let mut result = outcome(
        value.clone(),
        Obligation::ExprIdentity,
        Some(answer),
        Vec::new(),
    );
    if value == *current
        || crate::display_ast::expr_to_display(&value)
            == crate::display_ast::expr_to_display(current)
        || crate::verify::is_no_op(current, &value)
    {
        result.step.kind = StepKind::Conclusion;
        result.step.detail = Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(problem.clone()),
            var: None,
            formula: None,
            chain: vec![value],
            confidence: Confidence::Proved,
        }]));
    }
    Ok(Some(result))
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn lcm_is_exact() {
        assert_eq!(lcm(3, 6), 6);
        assert_eq!(lcm(4, 6), 12);
        assert_eq!(lcm(7, 21), 21);
    }

    #[test]
    fn power_and_root_evaluate() {
        assert_eq!(pow_int(&Expr::int(-2), &Expr::int(4)), Some(Expr::int(16)));
        assert_eq!(sqrt_perfect_square(&Expr::int(144)), Some(Expr::int(12)));
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod eval_tests {
    use super::*;

    #[test]
    fn eval_chain_reduces_parenthesized_powers() {
        let expr = Expr::add(vec![
            Expr::int(3),
            Expr::mul(vec![
                Expr::int(4),
                Expr::pow(Expr::add(vec![Expr::int(5), Expr::int(-2)]), Expr::int(2)),
            ]),
        ]);
        let steps = eval_chain(&expr).unwrap();
        assert!(steps.len() >= 2);
        assert_eq!(steps.last().unwrap().after, Expr::int(39));
    }

    #[test]
    fn eval_chain_reduces_perfect_square_roots() {
        let expr = Expr::add(vec![
            Expr::func(FuncKind::Sqrt, vec![Expr::int(144)]),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Sqrt, vec![Expr::int(49)]),
            ]),
        ]);
        let steps = eval_chain(&expr).unwrap();
        assert_eq!(steps.last().unwrap().after, Expr::int(5));
    }
}
