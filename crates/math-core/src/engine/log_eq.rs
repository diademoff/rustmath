//! Logarithmic equation solving for the M2 engine.

use super::alg_eq::{self, equation_parts};
use super::transcendental_eq::{
    PolyRoots, TransSolution, const_rational, is_valid_base, linear_target_root, log_target,
    roots_of_expression,
};
use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, Root, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LogStep {
    Lift(Expr),
    SameBase(Expr),
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) => {
            args.first().map(|arg| (arg, Expr::constant(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, args) => args.first().map(|arg| (arg, Expr::int(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        _ => None,
    }
}

fn collect_log_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    if let Some((argument, _)) = log_parts(expr)
        && argument.free_symbols().contains(var)
        && !out.contains(&Constraint::positive(argument.clone()))
    {
        out.push(Constraint::positive(argument.clone()));
    }
    match expr {
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => {
            items
                .iter()
                .for_each(|item| collect_log_guards(item, var, out));
        }
        Expr::Pow(base, exponent) => {
            collect_log_guards(base, var, out);
            collect_log_guards(exponent, var, out);
        }
        Expr::Rel(_, left, right) => {
            collect_log_guards(left, var, out);
            collect_log_guards(right, var, out);
        }
        _ => {}
    }
}

pub(crate) fn log_guards(problem: &Expr, var: &SymbolId) -> Vec<Constraint> {
    let mut guards = Vec::new();
    collect_log_guards(problem, var, &mut guards);
    guards
}

pub(crate) fn powers_logs_guards(
    problem: &Expr,
    current: &Expr,
    var: &SymbolId,
) -> Vec<Constraint> {
    let mut guards = log_guards(problem, var);
    for g in log_guards(current, var) {
        if !guards.contains(&g) {
            guards.push(g);
        }
    }
    for g in super::radical_eq::radical_guards(problem, var)
        .into_iter()
        .chain(super::radical_eq::radical_guards(current, var))
    {
        if !guards.contains(&g) {
            guards.push(g);
        }
    }
    guards
}

fn first_log_base(expr: &Expr) -> Option<Expr> {
    if let Some((_, base)) = log_parts(expr) {
        return Some(base);
    }
    match expr {
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => {
            items.iter().find_map(first_log_base)
        }
        Expr::Pow(base, exponent) => first_log_base(base).or_else(|| first_log_base(exponent)),
        Expr::Rel(_, left, right) => first_log_base(left).or_else(|| first_log_base(right)),
        _ => None,
    }
}

fn single_log<'a>(expr: &'a Expr, base: &Expr) -> Option<&'a Expr> {
    let (argument, found) = log_parts(expr)?;
    (found == *base).then_some(argument)
}

/// Reads `log_b(u)` in the common base, returning its coefficient and argument.
fn signed_log(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    match term {
        Expr::Mul(items) => {
            let mut coefficient = Rat::one();
            let mut log = None;
            for item in items {
                if let Some(value) = const_rational(item) {
                    coefficient = coefficient.checked_mul(&value).ok()?;
                } else if log.is_none() {
                    log = Some(item.clone());
                } else {
                    return None;
                }
            }
            let (base_coefficient, argument) = log_term(&log?, common)?;
            Some((coefficient.checked_mul(&base_coefficient).ok()?, argument))
        }
        _ => log_term(term, common),
    }
}

fn log_term(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    let (argument, base) = log_parts(term)?;
    if base == *common {
        return Some((Rat::one(), argument.clone()));
    }
    let ratio = canon(&log_target(&base, common)).ok()?;
    let power = const_rational(&ratio)?;
    if power.is_zero() {
        return None;
    }
    let coefficient = Rat::one().checked_div(&power).ok()?;
    Some((coefficient, argument.clone()))
}

enum Side {
    Log(Vec<(Rat, Expr)>),
    Constant(Expr),
}

fn side(expr: &Expr, base: &Expr) -> Option<Side> {
    if let Some(term) = signed_log(expr, base) {
        return Some(Side::Log(vec![term]));
    }
    if expr.free_symbols().is_empty() {
        return Some(Side::Constant(expr.clone()));
    }
    let Expr::Add(items) = expr else {
        return None;
    };
    let mut terms = Vec::with_capacity(items.len());
    for item in items {
        terms.push(signed_log(item, base)?);
    }
    Some(Side::Log(terms))
}

fn combine_terms(mut left: Vec<(Rat, Expr)>, right: &[(Rat, Expr)]) -> Vec<(Rat, Expr)> {
    for (coefficient, argument) in right {
        let negated = Rat::zero()
            .checked_sub(coefficient)
            .unwrap_or_else(|_| Rat::zero());
        match left.iter().position(|(_, existing)| existing == argument) {
            Some(index) => {
                let sum = left[index]
                    .0
                    .checked_add(&negated)
                    .unwrap_or_else(|_| Rat::zero());
                if sum.is_zero() {
                    left.remove(index);
                } else {
                    left[index].0 = sum;
                }
            }
            None if !negated.is_zero() => left.push((negated, argument.clone())),
            None => {}
        }
    }
    left
}

fn common_denominator(terms: &[(Rat, Expr)]) -> Int {
    let mut common = Int::one();
    for (coefficient, _) in terms {
        let denom = coefficient.denom();
        let gcd = common.gcd(&denom);
        let reduced = common
            .checked_div_exact(&gcd)
            .ok()
            .flatten()
            .unwrap_or_else(|| common.clone());
        common = reduced.checked_mul(&denom).unwrap_or(common);
    }
    common
}

fn power_product(terms: &[(Rat, Expr)], positive: bool) -> Option<Expr> {
    let mut factors = Vec::new();
    for (coefficient, argument) in terms {
        if coefficient.is_zero() || coefficient.is_negative() == positive {
            continue;
        }
        let power = coefficient.numer().to_i64()?;
        let magnitude = power.unsigned_abs();
        factors.push(Expr::pow(
            argument.clone(),
            Expr::int(i64::try_from(magnitude).ok()?),
        ));
    }
    Some(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}

fn product_residual(terms: &[(Rat, Expr)], constant: Option<&Expr>, base: &Expr) -> Option<Expr> {
    let denominator = common_denominator(terms);
    let scale = Rat::from_int(denominator);
    let mut scaled = Vec::with_capacity(terms.len());
    for (coefficient, argument) in terms {
        let value = coefficient.checked_mul(&scale).ok()?;
        if !value.is_integer() {
            return None;
        }
        scaled.push((value, argument.clone()));
    }
    let positive = power_product(&scaled, true)?;
    let negative = power_product(&scaled, false)?;
    let right = match constant {
        Some(value) => {
            let exponent = Expr::mul(vec![rat_expr(&scale), value.clone()]);
            Expr::pow(base.clone(), exponent)
        }
        None => Expr::int(1),
    };
    Some(Expr::add(vec![
        positive,
        Expr::mul(vec![Expr::int(-1), right, negative]),
    ]))
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn log_residual(problem: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let Some(base) = first_log_base(problem) else {
        return Ok(None);
    };
    if !is_valid_base(&base) {
        return Ok(None);
    }
    let (Some(left), Some(right)) = (side(left, &base), side(right, &base)) else {
        return Ok(None);
    };
    Ok(match (left, right) {
        (Side::Log(left), Side::Log(right)) => {
            let terms = combine_terms(left, &right);
            product_residual(&terms, None, &base)
        }
        (Side::Log(terms), Side::Constant(value)) | (Side::Constant(value), Side::Log(terms)) => {
            product_residual(&terms, Some(&value), &base)
        }
        (Side::Constant(_), Side::Constant(_)) => None,
    })
}

fn log_apply(problem: &Expr) -> Option<LogStep> {
    let (left, right) = equation_parts(problem)?;
    let base = first_log_base(problem)?;
    if let Some(first) = single_log(left, &base) {
        if let Some(second) = single_log(right, &base) {
            return Some(LogStep::SameBase(Expr::rel(
                RelOp::Eq,
                first.clone(),
                second.clone(),
            )));
        }
        if right.free_symbols().is_empty() {
            return Some(LogStep::Lift(Expr::rel(
                RelOp::Eq,
                first.clone(),
                Expr::pow(base, right.clone()),
            )));
        }
    }
    if let Some(second) = single_log(right, &base)
        && left.free_symbols().is_empty()
    {
        return Some(LogStep::Lift(Expr::rel(
            RelOp::Eq,
            second.clone(),
            Expr::pow(base, left.clone()),
        )));
    }
    None
}

pub(crate) fn log_apply_step(problem: &Expr, _var: &SymbolId) -> Option<LogStep> {
    log_apply(problem)
}

fn log_root_valid(guards: &[Constraint], var: &SymbolId, root: &Expr) -> Result<bool, Unsupported> {
    for guard in guards {
        if let Constraint::Positive(argument) = guard {
            let Some(value) = alg_eq::value_at(argument, var, root)? else {
                return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
            };
            if let Some(surd) = QuadSurd::try_from_expr(&value)? {
                let sign = surd
                    .sign_real()
                    .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
                if sign != core::cmp::Ordering::Greater {
                    return Ok(false);
                }
                continue;
            }
            if is_positive_exp_const(&value) {
                continue;
            }
            return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
        }
    }
    Ok(true)
}

fn is_positive_exp_const(expr: &Expr) -> bool {
    match expr {
        Expr::Const(MathConst::E) => true,
        Expr::Pow(base, exponent) => is_valid_base(base) && exponent.free_symbols().is_empty(),
        _ => false,
    }
}

fn single_log_symbolic(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let Some(base) = first_log_base(problem) else {
        return Ok(None);
    };
    if !is_valid_base(&base) {
        return Ok(None);
    }
    let (arg, rhs) = if let Some(arg) = single_log(left, &base)
        && right.free_symbols().is_empty()
    {
        (arg, right)
    } else if let Some(arg) = single_log(right, &base)
        && left.free_symbols().is_empty()
    {
        (arg, left)
    } else {
        return Ok(None);
    };
    let target = crate::canon::canon(&Expr::pow(base.clone(), rhs.clone()))?;
    if let Some(root) = linear_target_root(arg, &target, var)? {
        return Ok(Some(TransSolution::Roots {
            kept: vec![Root {
                expr: root,
                multiplicity: 1,
            }],
            discarded: Vec::new(),
        }));
    }
    super::log_eq_ext::quad_target_roots(arg, &target, &base, rhs, var)
}

fn combined_single_log_symbolic(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let Some(base) = first_log_base(problem) else {
        return Ok(None);
    };
    if !is_valid_base(&base) {
        return Ok(None);
    }
    let (terms, rhs) = match (side(left, &base), side(right, &base)) {
        (Some(Side::Log(terms)), Some(Side::Constant(rhs)))
        | (Some(Side::Constant(rhs)), Some(Side::Log(terms))) => (terms, rhs),
        _ => return Ok(None),
    };
    let merged = combine_terms(Vec::new(), &terms);
    let [(neg_coeff, arg)] = merged.as_slice() else {
        return Ok(None);
    };
    let coeff = neg_coeff.neg_val();
    if coeff.is_zero() {
        return Ok(None);
    }
    let exponent = canon(&Expr::mul(vec![
        rhs,
        rat_expr(
            &Rat::one()
                .checked_div(&coeff)
                .map_err(super::poly_extract::num_error)?,
        ),
    ]))?;
    let target = canon(&Expr::pow(base, exponent))?;
    let Some(root) = linear_target_root(arg, &target, var)? else {
        return Ok(None);
    };
    Ok(Some(TransSolution::Roots {
        kept: vec![Root {
            expr: root,
            multiplicity: 1,
        }],
        discarded: Vec::new(),
    }))
}

pub(crate) fn log_solution(problem: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    if let Some(solution) = combined_single_log_symbolic(problem, var)? {
        return Ok(solution);
    }
    if let Some(solution) = super::log_eq_ext::diff_linear_log_solution(problem, var)? {
        return Ok(solution);
    }
    if let Some(solution) = super::log_eq_ext::quadratic_log_solution(problem, var)? {
        return Ok(solution);
    }
    let Some(residual) = log_residual(problem)? else {
        return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
    };
    let candidates = match roots_of_expression(&residual, var)? {
        PolyRoots::Roots(candidates) => candidates,
        PolyRoots::ZeroPoly => return Err(Unsupported::OutOfScope("transcendental_identity")),
        PolyRoots::NonPoly => {
            if let Some(solution) = single_log_symbolic(problem, var)? {
                return Ok(solution);
            }
            return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
        }
    };
    let guards = log_guards(problem, var);
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for root in candidates {
        if log_root_valid(&guards, var, &root.expr)? {
            kept.push(root);
        } else {
            discarded.push(root.expr);
        }
    }
    discarded.sort();
    discarded.dedup();
    if kept.is_empty() {
        return Ok(TransSolution::NoSolution);
    }
    Ok(TransSolution::Roots { kept, discarded })
}
