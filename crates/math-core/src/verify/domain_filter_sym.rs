//! Symbolic exponential and logarithm domain transformations.

use super::domain_check;
use super::domain_filter::{after_is, rel_parts, require};
use super::eval;
use super::exact_eval;
use super::obligations::VerificationContext;
use crate::ast::{Expr, FuncKind, InjectiveKind, RelOp, VerifyFailure};
use crate::num::Int;

pub(crate) fn check_apply_injective(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    kind: InjectiveKind,
) -> Option<VerifyFailure> {
    match kind {
        InjectiveKind::ExpSameBase => exp_same_base(ctx, step),
        InjectiveKind::ExpTakeLog => exp_take_log(ctx, step),
        InjectiveKind::LogSameBase => log_same_base(ctx, step),
        InjectiveKind::LogLift => log_lift(ctx, step),
        InjectiveKind::OddRoot => odd_root(step),
    }
}
fn exp_same_base(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Some((coefficient, base, first)) = scaled_power(left) {
        if !exact_eval::valid_exp_base(base) {
            return super::exp_log_ext_verify::check_exp_log_cancel_step(ctx, step)
                .map(|_| VerifyFailure::FactorNotProvablyNonZero(base.clone()));
        }
        if coefficient == eval::one_surd()
            && let Expr::Pow(other, second) = right
        {
            exp_both_powers(base, first, other, second, &step.after)?;
        } else {
            let rhs = if coefficient == eval::one_surd() {
                right.clone()
            } else {
                Expr::mul(vec![
                    right.clone(),
                    Expr::pow(coefficient.to_expr(), Expr::int(-1)),
                ])
            };
            exp_power_const(base, first, &rhs, &step.after)?;
        }
    }
    super::exp_eq_verify::check_exp_same_base(left, right, &step.after)
        .and_then(|_| super::exp_log_ext_verify::check_exp_log_cancel_step(ctx, step))
}

fn exp_both_powers(
    base: &Expr,
    first: &Expr,
    other: &Expr,
    second: &Expr,
    after: &Expr,
) -> Option<VerifyFailure> {
    if !exact_eval::valid_exp_base(other) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    if eval::equivalent(base, other) {
        return require(after_is(after, first, second));
    }
    let (Some(first_value), Some(second_value)) = (
        exact_eval::constant_expr_value(base),
        exact_eval::constant_expr_value(other),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some(log) = exact_eval::log_value(&second_value, &first_value) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let expected = Expr::mul(vec![log.to_expr(), second.clone()]);
    require(after_is(after, first, &expected))
}

fn exp_power_const(base: &Expr, first: &Expr, rhs: &Expr, after: &Expr) -> Option<VerifyFailure> {
    if matches!(base, Expr::Const(crate::ast::MathConst::E)) {
        let expected = if exact_eval::constant_expr_value(rhs) == Some(eval::one_surd()) {
            Expr::int(0)
        } else if rhs == &Expr::Const(crate::ast::MathConst::E) {
            Expr::int(1)
        } else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        return require(after_is(after, first, &expected));
    }
    let (Some(value), Some(base_value)) = (
        exact_eval::constant_expr_value(rhs),
        exact_eval::constant_expr_value(base),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some(log) = exact_eval::log_value(&value, &base_value) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    require(after_is(after, first, &log.to_expr()))
}

fn exp_take_log(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((coefficient, base, exponent)) = scaled_power(left) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !exact_eval::valid_exp_base(base) {
        return Some(VerifyFailure::FactorNotProvablyNonZero(base.clone()));
    }
    let argument = if coefficient == eval::one_surd() {
        right.clone()
    } else {
        Expr::mul(vec![
            right.clone(),
            Expr::pow(coefficient.to_expr(), Expr::int(-1)),
        ])
    };
    if let Err(failure) = domain_check::require_positive(ctx.active_domain, &argument) {
        return Some(failure);
    }
    let Some((RelOp::Eq, after_left, after_right)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !eval::equivalent(after_left, exponent) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    let candidates: Vec<Expr> = if matches!(base, Expr::Const(crate::ast::MathConst::E)) {
        vec![
            Expr::ln(argument.clone()),
            Expr::log(argument.clone(), base.clone()),
        ]
    } else if matches!(base, Expr::Int(value) if *value == Int::from_u64(10)) {
        vec![
            Expr::log10(argument.clone()),
            Expr::log(argument.clone(), base.clone()),
        ]
    } else {
        vec![Expr::log(argument.clone(), base.clone())]
    };
    if candidates
        .iter()
        .any(|candidate| eval::equivalent(after_right, candidate))
    {
        return None;
    }
    let exact = exact_eval::constant_expr_value(&argument)
        .zip(exact_eval::constant_expr_value(base))
        .zip(exact_eval::constant_expr_value(after_right))
        .and_then(|((argument, base), found)| {
            (exact_eval::log_value(&argument, &base)? == found).then_some(())
        });
    require(exact.is_some())
}

/// Splits `c * b^e` into its non-zero coefficient, base and exponent.
fn scaled_power(expr: &Expr) -> Option<(crate::canon::surd::QuadSurd, &Expr, &Expr)> {
    match expr {
        Expr::Pow(base, exponent) => Some((eval::one_surd(), base.as_ref(), exponent.as_ref())),
        Expr::Mul(items) => {
            let mut coefficient = eval::one_surd();
            let mut power = None;
            for item in items {
                match item {
                    Expr::Int(value) => {
                        let value = crate::canon::surd::QuadSurd::from_rat(
                            &crate::num::Rat::from_int(value.clone()),
                        );
                        coefficient = coefficient.checked_mul(&value).ok()?;
                    }
                    Expr::Rat(value) => {
                        coefficient = coefficient
                            .checked_mul(&crate::canon::surd::QuadSurd::from_rat(value))
                            .ok()?;
                    }
                    Expr::Pow(base, exponent) if power.is_none() => {
                        power = Some((base.as_ref(), exponent.as_ref()));
                    }
                    _ => return None,
                }
            }
            let (base, exponent) = power?;
            if coefficient.is_zero() {
                return None;
            }
            Some((coefficient, base, exponent))
        }
        _ => None,
    }
}
fn log_operands(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Ln, args) => args
            .first()
            .map(|arg| (arg, Expr::constant(crate::ast::MathConst::E))),
        Expr::Func(FuncKind::Log10, args) => args.first().map(|arg| (arg, Expr::int(10))),
        _ => None,
    }
}
fn log_same_base(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let (Some((first_arg, first_base)), Some((second_arg, second_base))) =
        (log_operands(left), log_operands(right))
    else {
        if let Err(failure) = domain_check::check_domain(ctx.active_domain, left, right) {
            return Some(failure);
        }
        return super::log_eq_reduce_verify::check_log_reduce_step(step)
            .and_then(|_| super::log_power_verify::check_log_power_step(step))
            .and_then(|_| super::log_atom_verify::check_log_atom_step(step))
            .and_then(|_| super::log_atom_subst_verify::check_log_atom_subst_step(step));
    };
    if !eval::equivalent(&first_base, &second_base) || !exact_eval::valid_exp_base(&first_base) {
        if domain_check::check_domain(ctx.active_domain, left, right).is_ok()
            && (super::log_power_verify::check_log_power_step(step).is_none()
                || super::log_atom_subst_verify::check_log_atom_subst_step(step).is_none())
        {
            return None;
        }
        return Some(VerifyFailure::NonZeroResidual);
    }
    for argument in [first_arg, second_arg] {
        if let Err(failure) = domain_check::require_positive(ctx.active_domain, argument) {
            return Some(failure);
        }
    }
    require(after_is(&step.after, first_arg, second_arg))
}
fn log_lift(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Some((argument, base)) = log_operands(left)
        && exact_eval::valid_exp_base(&base)
    {
        if let Err(failure) = domain_check::require_positive(ctx.active_domain, argument) {
            return Some(failure);
        }
        let lifted = Expr::pow(base, right.clone());
        if after_is(&step.after, argument, &lifted) {
            return None;
        }
    }
    super::exp_log_ext_verify::check_log_lift_step(ctx, step)
}
fn odd_root(step: &crate::ast::Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Expr::Pow(base, exponent) = left
        && let Some(degree) = exact_eval::as_int(exponent).and_then(|value| value.to_i64())
        && degree >= 3
        && degree % 2 == 1
    {
        let expected = Expr::root(Expr::int(degree), right.clone());
        return require(after_is(&step.after, base, &expected));
    }
    if let Expr::Func(FuncKind::Root, args) = left
        && let [degree, radicand] = args.as_slice()
        && let Some(value) = exact_eval::as_int(degree).and_then(|value| value.to_i64())
        && value >= 3
        && value % 2 == 1
    {
        let expected = Expr::pow(right.clone(), Expr::int(value));
        return require(after_is(&step.after, radicand, &expected));
    }
    Some(VerifyFailure::NonZeroResidual)
}
