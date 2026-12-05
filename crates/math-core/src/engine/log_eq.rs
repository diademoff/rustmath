//! Logarithmic equation solving for the M2 engine.

use super::alg_eq::{self, equation_parts};
use super::transcendental_eq::{
    PolyRoots, TransSolution, is_valid_base, linear_target_root, roots_of_expression,
};
use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, Root, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;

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

fn negative_log<'a>(term: &'a Expr, base: &Expr) -> Option<&'a Expr> {
    let Expr::Mul(items) = term else {
        return None;
    };
    let [coefficient, rest] = items.as_slice() else {
        return None;
    };
    matches!(coefficient, Expr::Int(value) if value.to_i64() == Some(-1))
        .then(|| single_log(rest, base))?
}

enum Side {
    Log(Vec<Expr>, Vec<Expr>),
    Constant(Expr),
}

fn side(expr: &Expr, base: &Expr) -> Option<Side> {
    if let Some(argument) = single_log(expr, base) {
        return Some(Side::Log(vec![argument.clone()], Vec::new()));
    }
    if expr.free_symbols().is_empty() {
        return Some(Side::Constant(expr.clone()));
    }
    let Expr::Add(items) = expr else {
        return None;
    };
    let mut plus = Vec::new();
    let mut minus = Vec::new();
    for item in items {
        if let Some(argument) = single_log(item, base) {
            plus.push(argument.clone());
        } else {
            minus.push(negative_log(item, base)?.clone());
        }
    }
    Some(Side::Log(plus, minus))
}

fn product(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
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
    Ok(Some(match (left, right) {
        (Side::Log(ln, ld), Side::Log(rn, rd)) => Expr::add(vec![
            Expr::mul(vec![product(ln), product(rd)]),
            Expr::mul(vec![Expr::int(-1), product(rn), product(ld)]),
        ]),
        (Side::Log(n, d), Side::Constant(c)) | (Side::Constant(c), Side::Log(n, d)) => {
            Expr::add(vec![
                product(n),
                Expr::mul(vec![Expr::int(-1), Expr::pow(base, c), product(d)]),
            ])
        }
        _ => return Ok(None),
    }))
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
    let target = crate::canon::canon(&Expr::pow(base, rhs.clone()))?;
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
