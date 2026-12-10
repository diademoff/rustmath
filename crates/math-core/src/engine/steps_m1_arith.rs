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
        Expr::Mul(factors) => {
            factors.len() == 2
                && factors[0] == Expr::int(-1)
                && matches!(factors[1], Expr::Int(_) | Expr::Rat(_))
        }
        _ => false,
    }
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
    (after != *expr).then_some(after)
}

pub(crate) fn eval_children(items: &[Expr], whole: &Expr) -> Option<Expr> {
    for (index, item) in items.iter().enumerate() {
        if leaf_number(item) {
            continue;
        }
        if let Some(replacement) = one_eval_step(item) {
            let mut next = items.to_vec();
            next[index] = replacement;
            return Some(match whole {
                Expr::Add(_) => Expr::add(next),
                _ => Expr::mul(next),
            });
        }
    }
    items
        .iter()
        .all(leaf_number)
        .then(|| eval_exact_arith(whole))
        .flatten()
}

pub(crate) fn one_eval_step(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Add(items) | Expr::Mul(items) => eval_children(items, expr),
        Expr::Pow(base, exponent) => {
            if let Some(reduced) = super::powers_logs_eval::one_const_power_abs_step(expr) {
                return Some(reduced);
            }
            if !leaf_number(base)
                && let Some(next) = one_eval_step(base)
            {
                return Some(Expr::pow(next, exponent.as_ref().clone()));
            }
            if !leaf_number(exponent)
                && let Some(next) = one_eval_step(exponent)
            {
                return Some(Expr::pow(base.as_ref().clone(), next));
            }
            pow_int(base, exponent)
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            super::powers_logs_eval::one_const_power_abs_step(expr)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if !leaf_number(&args[0])
                && let Some(next) = one_eval_step(&args[0])
            {
                return Some(Expr::func(FuncKind::Sqrt, vec![next]));
            }
            sqrt_perfect_square(&args[0])
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if args[0] == Expr::int(2) {
                return sqrt_perfect_square(&args[1]);
            }
            eval_exact_arith(expr)
        }
        _ => None,
    }
}

pub(crate) fn eval_chain(expr: &Expr) -> Result<Vec<ChainStep>, Unsupported> {
    let mut steps = Vec::new();
    let mut current = expr.clone();
    while let Some(next) = one_eval_step(&current) {
        if steps.len() >= 16 {
            break;
        }
        steps.push(chain("kernel_eval_exact_arith", next.clone(), Vec::new()));
        current = next;
    }
    answer_last(&mut steps);
    Ok(steps)
}

pub(crate) fn arithmetic_final(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let value = canon(current)?;
    let answer = Answer::Expr(value.clone());
    let mut result = outcome(
        value.clone(),
        Obligation::ExprIdentity,
        Some(answer),
        Vec::new(),
    );
    if value == *current {
        result.step.kind = StepKind::Conclusion;
    } else if crate::display_ast::expr_to_display(&value)
        == crate::display_ast::expr_to_display(current)
        || crate::verify::is_no_op(current, &value)
    {
        result.step.kind = StepKind::Conclusion;
        result.step.detail = Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![current.clone(), value],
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
