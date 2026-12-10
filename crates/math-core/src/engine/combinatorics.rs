//! Exact combinatorics evaluation and binomial expansion.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Expr, FuncKind, MAX_BINOMIAL_EXP, MAX_FACTORIAL_N, Obligation, StepDetail, StepKind,
    Unsupported,
};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep};
use super::m4_complex_steps::{assemble, calculation_chain, calculations, distinct};
use super::poly_extract::rat_expr;

const BUDGET: &str = "combinatorics_budget";
const MAX_DEPTH: usize = 64;

fn budget() -> Unsupported {
    Unsupported::OutOfScope(BUDGET)
}

/// Returns true when any subterm is a factorial, choose or perm call.
pub(crate) fn contains_comb(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Factorial | FuncKind::Choose | FuncKind::Perm, _)
    ) || expr.any_child(contains_comb)
}

/// Returns true when any subterm is a binomial coefficient or permutation.
fn has_choose_perm(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Choose | FuncKind::Perm, _))
        || expr.any_child(has_choose_perm)
}

fn as_u32(expr: &Expr) -> Result<u32, Unsupported> {
    let value = match expr {
        Expr::Int(number) => number.to_i64().ok_or_else(budget)?,
        Expr::Rat(number) if number.is_integer() => number.numer().to_i64().ok_or_else(budget)?,
        _ => return Err(budget()),
    };
    u32::try_from(value).map_err(|_| budget())
}

fn check_bound(number: u32) -> Result<(), Unsupported> {
    if u64::from(number) > MAX_FACTORIAL_N {
        return Err(budget());
    }
    Ok(())
}

fn func_int(kind: FuncKind, args: &[Expr]) -> Result<Int, Unsupported> {
    match (kind, args) {
        (FuncKind::Factorial, [input]) => {
            let number = as_u32(input)?;
            check_bound(number)?;
            Int::factorial(number).map_err(|_| budget())
        }
        (FuncKind::Choose, [first, second]) => {
            let (n, k) = (as_u32(first)?, as_u32(second)?);
            check_bound(n)?;
            Int::choose(n, k).map_err(|_| budget())
        }
        (FuncKind::Perm, [first, second]) => {
            let (n, k) = (as_u32(first)?, as_u32(second)?);
            check_bound(n)?;
            Int::perm(n, k).map_err(|_| budget())
        }
        _ => Err(budget()),
    }
}

/// Evaluates a closed combinatorial expression to an exact rational number.
fn eval_rat(expr: &Expr, depth: usize) -> Result<Rat, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(Rat::from_int(value.clone())),
        Expr::Rat(value) => Ok(value.clone()),
        Expr::Add(items) => {
            let mut total = Rat::zero();
            for item in items {
                total = total
                    .checked_add(&eval_rat(item, next)?)
                    .map_err(|_| budget())?;
            }
            Ok(total)
        }
        Expr::Mul(items) => {
            let mut total = Rat::one();
            for item in items {
                total = total
                    .checked_mul(&eval_rat(item, next)?)
                    .map_err(|_| budget())?;
            }
            Ok(total)
        }
        Expr::Pow(base, exponent) => {
            let power = as_i32(exponent)?;
            let value = eval_rat(base, next)?;
            if value.is_zero() && power <= 0 {
                return Err(Unsupported::OutOfScope("division_by_zero"));
            }
            value.checked_pow(power).map_err(|_| budget())
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let value = eval_rat(&args[0], next)?;
            value
                .checked_exact_sqrt()
                .map_err(|_| budget())?
                .ok_or_else(budget)
        }
        Expr::Func(kind, args) => Ok(Rat::from_int(func_int(*kind, args)?)),
        _ => Err(budget()),
    }
}

fn as_i32(expr: &Expr) -> Result<i32, Unsupported> {
    let value = match expr {
        Expr::Int(number) => number.to_i64().ok_or_else(budget)?,
        Expr::Rat(number) if number.is_integer() => number.numer().to_i64().ok_or_else(budget)?,
        _ => return Err(budget()),
    };
    i32::try_from(value).map_err(|_| budget())
}

/// Evaluates a closed combinatorial expression to an exact integer.
fn eval_int(expr: &Expr, depth: usize) -> Result<Int, Unsupported> {
    let value = eval_rat(expr, depth)?;
    value.is_integer().then(|| value.numer()).ok_or_else(budget)
}

fn step(after: Expr, detail: Option<StepDetail>, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::CombinatoricsCheck,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

fn product(values: &[Int]) -> Option<Expr> {
    let mut factors = Vec::new();
    for value in values {
        if value.is_one() {
            continue;
        }
        factors.push(Expr::Int(value.clone()));
    }
    Some(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}

/// Expanded product `2 * 3 * ... * n` for a bare factorial.
fn factorial_product(problem: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Func(FuncKind::Factorial, args) = problem else {
        return Ok(None);
    };
    let Some(n) = args.first().map(as_u32).transpose()? else {
        return Ok(None);
    };
    if n < 2 {
        return Ok(None);
    }
    let mut values = Vec::new();
    for factor in 2..=n {
        values.push(Int::from_u64(u64::from(factor)));
    }
    Ok(product(&values))
}

/// Cancels the denominator of a factorial ratio, keeping only integer factors.
fn cancelled(mut factors: Vec<Int>, denominator: Vec<Int>) -> Option<Vec<Int>> {
    for mut divisor in denominator {
        for factor in &mut factors {
            if divisor.is_one() {
                break;
            }
            let shared = factor.gcd(&divisor);
            if !shared.is_one() {
                *factor = factor.checked_div_exact(&shared).ok()??;
                divisor = divisor.checked_div_exact(&shared).ok()??;
            }
        }
        if !divisor.is_one() {
            return None;
        }
    }
    Some(factors)
}

fn descending(n: u32, count: u32) -> Vec<Int> {
    (0..count)
        .map(|index| Int::from_u64(u64::from(n - index)))
        .collect()
}

fn factorial_ratio(n: u32, denominator: &[u32]) -> Expr {
    let mut factors = vec![Expr::func(
        FuncKind::Factorial,
        vec![Expr::int(i64::from(n))],
    )];
    for value in denominator {
        factors.push(Expr::pow(
            Expr::func(FuncKind::Factorial, vec![Expr::int(i64::from(*value))]),
            Expr::int(-1),
        ));
    }
    Expr::mul(factors)
}

/// Expanded product `k+1 * ... * n` for a pure factorial ratio `n! / k!`.
fn factorial_ratio_product(problem: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = problem else {
        return Ok(None);
    };
    if items.len() != 2 {
        return Ok(None);
    }
    let extract_num = |e: &Expr| match e {
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => as_u32(&args[0]).ok(),
        _ => None,
    };
    let extract_den = |e: &Expr| match e {
        Expr::Pow(base, exp) if matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1)) => {
            extract_num(base)
        }
        _ => None,
    };
    let pair = match (
        extract_num(&items[0]),
        extract_den(&items[1]),
        extract_den(&items[0]),
        extract_num(&items[1]),
    ) {
        (Some(n), Some(k), _, _) | (_, _, Some(k), Some(n)) if n > k && n - k <= 12 => Some((n, k)),
        _ => None,
    };
    let Some((n, k)) = pair else {
        return Ok(None);
    };
    let values: Vec<Int> = ((k + 1)..=n)
        .map(|factor| Int::from_u64(u64::from(factor)))
        .collect();
    Ok(product(&values))
}

/// Emits the expansion of a bare factorial or rational factorial expression.
pub(crate) fn factorial_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !contains_comb(problem) || has_choose_perm(problem) {
        return Ok(None);
    }
    let after = rat_expr(&eval_rat(current, 0)?);
    let mut steps = Vec::new();
    let mut detail = None;
    let intermediate = match factorial_product(problem)? {
        Some(expr) => Some(expr),
        None => factorial_ratio_product(problem)?,
    };
    if let Some(expanded) = intermediate
        && distinct(&expanded, &after)
    {
        detail = Some(calculation_chain(eval_chain::arith_eval_chain(
            &expanded, &after,
        )));
        steps.push(step(expanded, None, "comb_factorial_eval"));
    }
    steps.push(step(after.clone(), detail, "comb_factorial_eval"));
    Ok(assemble(steps, Some(Answer::Expr(after))))
}

/// Emits the factorial ratio and the integer value of choose/perm.
pub(crate) fn choose_perm_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !has_choose_perm(problem) {
        return Ok(None);
    }
    let after = Expr::Int(eval_int(current, 0)?);
    let mut steps = Vec::new();
    let mut detail = None;
    if let Some(expansion) = ratio_expansion(problem)?
        && distinct(&expansion.0, &after)
    {
        let chain = match expanded_ratio(problem)? {
            Some(expanded) => eval_chain::arith_eval_chain(&expanded, &after),
            None => vec![expansion.1],
        };
        detail = Some(calculation_chain(chain));
        steps.push(step(expansion.0, None, "comb_choose_perm_eval"));
    }
    steps.push(step(after.clone(), detail, "comb_choose_perm_eval"));
    Ok(assemble(steps, Some(Answer::Expr(after))))
}

/// Returns the cancelled integer product and its factorial-ratio shape.
fn ratio_expansion(problem: &Expr) -> Result<Option<(Expr, Expr)>, Unsupported> {
    match problem {
        Expr::Func(FuncKind::Choose, args) if args.len() == 2 => {
            let (n, k) = (as_u32(&args[0])?, as_u32(&args[1])?);
            check_bound(n)?;
            if k == 0 || k > n {
                return Ok(None);
            }
            let k = k.min(n - k);
            let numerator = descending(n, k).into_iter().rev().collect::<Vec<_>>();
            let denominator = (1..=k)
                .rev()
                .map(|value| Int::from_u64(u64::from(value)))
                .collect::<Vec<_>>();
            let reduced = cancelled(numerator, denominator).ok_or_else(budget)?;
            let ratio = factorial_ratio(n, &[k, n - k]);
            Ok(product(&reduced).map(|expr| (expr, ratio)))
        }
        Expr::Func(FuncKind::Perm, args) if args.len() == 2 => {
            let (n, k) = (as_u32(&args[0])?, as_u32(&args[1])?);
            check_bound(n)?;
            if k == 0 || k > n {
                return Ok(None);
            }
            let ratio = factorial_ratio(n, &[n - k]);
            Ok(product(&descending(n, k)).map(|expr| (expr, ratio)))
        }
        _ => Ok(None),
    }
}

/// Unreduced `n! / (k! (n-k)!)` or `n! / (n-k)!` product for `n <= 8`.
fn expanded_ratio(problem: &Expr) -> Result<Option<Expr>, Unsupported> {
    let (choose, n, k) = match problem {
        Expr::Func(FuncKind::Choose, args) if args.len() == 2 => {
            (true, as_u32(&args[0])?, as_u32(&args[1])?)
        }
        Expr::Func(FuncKind::Perm, args) if args.len() == 2 => {
            (false, as_u32(&args[0])?, as_u32(&args[1])?)
        }
        _ => return Ok(None),
    };
    check_bound(n)?;
    if n > 8 || k == 0 || k > n {
        return Ok(None);
    }
    let numerator = (0..k)
        .map(|index| Expr::int(i64::from(n - index)))
        .collect::<Vec<_>>();
    let mut expanded = Expr::mul(numerator);
    if choose {
        let denominator = (1..=k).try_fold(Int::one(), |total, value| {
            total.checked_mul(&Int::from_u64(u64::from(value)))
        });
        let denominator = denominator.map_err(|_| budget())?;
        if !denominator.is_one() {
            expanded = Expr::mul(vec![
                expanded,
                Expr::pow(Expr::Int(denominator), Expr::int(-1)),
            ]);
        }
    }
    Ok(Some(expanded))
}

/// Returns the exponent when `expr` is an exact non-negative integer.
fn binomial_exponent(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => value.to_i64().and_then(|n| u32::try_from(n).ok()),
        Expr::Rat(value) if value.is_integer() => {
            value.numer().to_i64().and_then(|n| u32::try_from(n).ok())
        }
        _ => None,
    }
}

fn power_factor(base: &Expr, exponent: u32) -> Option<Expr> {
    match exponent {
        0 => None,
        1 => Some(base.clone()),
        _ => Some(Expr::pow(
            base.clone(),
            Expr::Int(Int::from_u64(u64::from(exponent))),
        )),
    }
}

/// Expands `(a + b)^n` with exact binomial coefficients.
pub(crate) fn expand_kernel(
    problem: &Expr,
    _current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Pow(base, exponent) = problem else {
        return Ok(None);
    };
    let Expr::Add(terms) = base.as_ref() else {
        return Ok(None);
    };
    let [first, second] = terms.as_slice() else {
        return Ok(None);
    };
    let Some(number) = binomial_exponent(exponent) else {
        return Ok(None);
    };
    if number > MAX_BINOMIAL_EXP {
        return Err(budget());
    }
    let mut parts = Vec::new();
    for k in 0..=number {
        let coefficient = Int::choose(number, k).map_err(|_| budget())?;
        let mut factors = vec![Expr::Int(coefficient)];
        if let Some(left) = power_factor(first, number - k) {
            factors.push(left);
        }
        if let Some(right) = power_factor(second, k) {
            factors.push(right);
        }
        parts.push(Expr::mul(factors));
    }
    let expansion = Expr::add(parts);
    let after = canon(&expansion)?;
    let mut steps = Vec::new();
    if distinct(&expansion, &after) {
        let detail = Some(calculations(vec![expansion.clone()]));
        steps.push(step(expansion.clone(), detail, "comb_binomial_expand"));
        steps.push(geometry_step(after.clone()));
    } else {
        steps.push(step(after.clone(), None, "comb_binomial_expand"));
    }
    Ok(assemble(steps, Some(Answer::Expr(after))))
}

/// Simplification step from the raw binomial sum to the collected polynomial.
fn geometry_step(after: Expr) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::ExprIdentity,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("comb_binomial_expand"),
        detail: None,
        substeps: Vec::new(),
    }
}
