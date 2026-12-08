//! Constant domain-guard rejection for the compositional M3 checkers.

use std::cmp::Ordering;

use crate::ast::{BaseSet, Constraint, Expr, FuncKind, VerifyFailure};

use super::{eval, exact_eval, trig_equiv_angles};

/// Rejects a step whose constant subterms violate a hard domain guard.
pub(crate) fn reject_unsatisfiable_const(
    before: &Expr,
    base_set: BaseSet,
) -> Result<(), VerifyFailure> {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return Ok(());
    }
    walk(before)
}

fn walk(expr: &Expr) -> Result<(), VerifyFailure> {
    match expr {
        Expr::Pow(base, exponent) => {
            if let (Some(value), Some(power)) = (
                exact_eval::constant_expr_value(base),
                exact_eval::constant_rational(exponent),
            ) && value.is_zero()
                && power.is_negative()
            {
                return Err(VerifyFailure::MissingDomainGuard(Constraint::NonZero(
                    base.as_ref().clone(),
                )));
            }
            walk(base)?;
            walk(exponent)
        }
        Expr::Func(kind, args) => {
            check_call(*kind, args)?;
            args.iter().try_for_each(walk)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().try_for_each(walk)
        }
        Expr::Rel(_, left, right) => {
            walk(left)?;
            walk(right)
        }
        Expr::Deriv { body, .. } => walk(body),
        Expr::Limit { body, point, .. } => {
            walk(body)?;
            walk(point)
        }
        Expr::Integral { body, bounds, .. } => {
            walk(body)?;
            if let Some((lower, upper)) = bounds {
                walk(lower)?;
                walk(upper)?;
            }
            Ok(())
        }
        Expr::EvalBar {
            body, lower, upper, ..
        } => {
            walk(body)?;
            walk(lower)?;
            walk(upper)
        }
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(_)
        | Expr::Symbol(_)
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. }
        | Expr::Opaque(_) => Ok(()),
    }
}

fn check_call(kind: FuncKind, args: &[Expr]) -> Result<(), VerifyFailure> {
    if kind == FuncKind::Log {
        if let Some(constraint) = check_log(args) {
            return Err(VerifyFailure::MissingDomainGuard(constraint));
        }
        return Ok(());
    }
    if kind == FuncKind::Root {
        if let Some(constraint) = check_root(args) {
            return Err(VerifyFailure::MissingDomainGuard(constraint));
        }
        return Ok(());
    }
    if kind == FuncKind::Mixed {
        if let [_, _, den] = args
            && exact_eval::constant_expr_value(den).is_some_and(|value| value.is_zero())
        {
            return Err(VerifyFailure::MissingDomainGuard(Constraint::NonZero(
                den.clone(),
            )));
        }
        return Ok(());
    }
    let Some(argument) = args.first() else {
        return Ok(());
    };
    if !argument.free_symbols().is_empty() {
        return Ok(());
    }
    if trig_equiv_angles::is_closed_pole(kind, argument) {
        return Err(VerifyFailure::MissingDomainGuard(Constraint::NonZero(
            Expr::int(0),
        )));
    }
    let Some(value) = exact_eval::constant_expr_value(argument) else {
        return Ok(());
    };
    let sign = value.sign_real().ok();
    let guard = match kind {
        FuncKind::Ln | FuncKind::Log10 => {
            (sign != Some(Ordering::Greater)).then(|| Constraint::Positive(argument.clone()))
        }
        FuncKind::Sqrt => {
            (sign == Some(Ordering::Less)).then(|| Constraint::NonNegative(argument.clone()))
        }
        _ => None,
    };
    match guard {
        Some(constraint) => Err(VerifyFailure::MissingDomainGuard(constraint)),
        None => Ok(()),
    }
}

fn check_log(args: &[Expr]) -> Option<Constraint> {
    let argument = args.first()?;
    if argument.free_symbols().is_empty()
        && let Some(value) = exact_eval::constant_expr_value(argument)
        && value.sign_real().ok() != Some(Ordering::Greater)
    {
        return Some(Constraint::Positive(argument.clone()));
    }
    let base = args.get(1)?;
    if !base.free_symbols().is_empty() {
        return None;
    }
    let base_value = exact_eval::constant_expr_value(base)?;
    let sign = base_value.sign_real().ok();
    if sign != Some(Ordering::Greater) || base_value == eval::one_surd() {
        return Some(Constraint::NonZero(Expr::add(vec![
            base.clone(),
            Expr::int(-1),
        ])));
    }
    None
}

fn check_root(args: &[Expr]) -> Option<Constraint> {
    let degree = args.first()?;
    let radicand = args.get(1)?;
    if !radicand.free_symbols().is_empty() {
        return None;
    }
    let even = exact_eval::constant_rational(degree)
        .and_then(|value| value.is_integer().then(|| value.numer().to_i64()).flatten())
        .is_none_or(|value| value < 2 || value % 2 == 0);
    let radicand_value = exact_eval::constant_expr_value(radicand)?;
    (even && radicand_value.sign_real().ok() == Some(Ordering::Less))
        .then(|| Constraint::NonNegative(radicand.clone()))
}
