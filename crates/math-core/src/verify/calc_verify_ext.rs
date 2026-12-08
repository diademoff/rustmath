//! Independent checkers for implicit differentiation, gradients, and Taylor polynomials.
//!
//! Nothing here calls the solver; `Confidence::Proved` requires exact symbolic
//! equivalence on every obligation.

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};

use super::calc_support::Ctx;
use super::calc_verify::check_derivative;
use super::numeric_eval::numeric_value;
use super::tcb_gates_v3::{implicit_deriv_hy_nonzero_ok, taylor_degree_gate_ok};
use super::{diff, domain_check, eval, trig_equiv};

type Calc = Result<Confidence, VerifyFailure>;

/// Independent implicit-derivative check: verifies `H_x + H_y * y' == 0` with `H_y != 0`.
pub(crate) fn check_implicit_derivative(ctx: &Ctx<'_>, step: &Step) -> Calc {
    let node = match ctx.original_problem {
        Expr::Deriv { .. } => ctx.original_problem,
        _ => &step.before,
    };
    let Expr::Deriv { body, var, order } = node else {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    };
    if *order != 1 {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    }
    let Some(var) = var else {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    };
    let (partial_x, partial_y) = match body.as_ref() {
        Expr::Rel(RelOp::Eq, lhs, rhs) => implicit_partials(lhs, rhs, var)?,
        _ => return Err(VerifyFailure::ImplicitDerivMismatch),
    };
    if !implicit_deriv_hy_nonzero_ok(eval::equivalent(&partial_y, &Expr::int(0))) {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    }
    let residual = Expr::add(vec![
        partial_x,
        Expr::mul(vec![partial_y, step.after.clone()]),
    ]);
    if eval::equivalent(&residual, &Expr::int(0))
        || trig_equiv::equivalent(&residual, &Expr::int(0))
    {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::ImplicitDerivMismatch)
    }
}

fn implicit_partials(
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Result<(Expr, Expr), VerifyFailure> {
    let residual = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let mut others: Vec<SymbolId> = residual
        .free_symbols()
        .into_iter()
        .filter(|symbol| symbol != var)
        .collect();
    if others.len() != 1 {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    }
    let dependent = others.remove(0);
    let partial_x =
        diff::differentiate(&residual, var).map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
    let partial_y = diff::differentiate(&residual, &dependent)
        .map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
    Ok((partial_x, partial_y))
}

/// Componentwise gradient check delegating each cell to `DerivativeCheck`.
pub(crate) fn check_gradient(ctx: &Ctx<'_>, step: &Step) -> Calc {
    let node = match ctx.original_problem {
        Expr::Func(FuncKind::Grad, _) => ctx.original_problem,
        _ => &step.before,
    };
    let Expr::Func(FuncKind::Grad, args) = node else {
        return Err(VerifyFailure::DerivativeMismatch);
    };
    let Some(function) = args.first() else {
        return Err(VerifyFailure::DerivativeMismatch);
    };
    let Expr::Matrix(rows) = &step.after else {
        return Err(VerifyFailure::DerivativeMismatch);
    };
    if rows.len() != args.len().saturating_sub(1) || rows.iter().any(|row| row.len() != 1) {
        return Err(VerifyFailure::DerivativeMismatch);
    }
    let mut confidence = Confidence::Proved;
    for (row, var) in rows.iter().zip(&args[1..]) {
        let Expr::Symbol(var) = var else {
            return Err(VerifyFailure::DerivativeMismatch);
        };
        let Some(cell) = row.first() else {
            return Err(VerifyFailure::DerivativeMismatch);
        };
        let synthetic = Step::transform(
            crate::ast::RuleId::new("gradient_component"),
            Expr::deriv(function.clone(), Some(var.clone()), 1),
            cell.clone(),
            crate::ast::Obligation::DerivativeCheck,
            step.confidence,
            Vec::new(),
        );
        confidence = confidence.combine(check_derivative(ctx, &synthetic)?);
    }
    Ok(confidence)
}

/// Independent Taylor check: `P^(n+1)(x) == 0` and `P^(k)(x0) == f^(k)(x0)` for `k = 0..=n`.
pub(crate) fn check_taylor(ctx: &Ctx<'_>, step: &Step) -> Calc {
    let node = match ctx.original_problem {
        Expr::Func(FuncKind::Taylor, _) => ctx.original_problem,
        _ => &step.before,
    };
    let Expr::Func(FuncKind::Taylor, args) = node else {
        return Err(VerifyFailure::TaylorMismatch);
    };
    let [function, Expr::Symbol(var), point, Expr::Int(order)] = args.as_slice() else {
        return Err(VerifyFailure::TaylorMismatch);
    };
    let order = order
        .to_i64()
        .filter(|value| *value >= 0)
        .and_then(|value| usize::try_from(value).ok())
        .ok_or(VerifyFailure::TaylorMismatch)?;
    let excess_degree = u8::try_from(order + 1).map_err(|_| VerifyFailure::TaylorMismatch)?;
    let excess = differentiate_order(&step.after, var, excess_degree)?;
    let excess_zero =
        eval::equivalent(&excess, &Expr::int(0)) || trig_equiv::equivalent(&excess, &Expr::int(0));
    if !taylor_degree_gate_ok(order, usize::from(u8::MAX - 1), excess_zero) {
        return Err(VerifyFailure::TaylorMismatch);
    }
    let point_value = numeric_value(point);
    let mut proved = true;
    for degree in 0..=order {
        let degree = u8::try_from(degree).map_err(|_| VerifyFailure::TaylorMismatch)?;
        let expected = differentiate_order(function, var, degree)?;
        let actual = differentiate_order(&step.after, var, degree)?;
        let expected = domain_check::substitute_expr(&expected, var, point);
        let actual = domain_check::substitute_expr(&actual, var, point);
        if eval::equivalent(&expected, &actual) || trig_equiv::equivalent(&expected, &actual) {
            continue;
        }
        let (Some(point_value), Some(left), Some(right)) = (
            point_value,
            numeric_value(&expected),
            numeric_value(&actual),
        ) else {
            return Err(VerifyFailure::TaylorMismatch);
        };
        if !point_value.is_finite()
            || (left - right).abs() > 1e-9 * (1.0 + left.abs() + right.abs())
        {
            return Err(VerifyFailure::TaylorMismatch);
        }
        proved = false;
    }
    Ok(if proved {
        Confidence::Proved
    } else {
        Confidence::Numeric
    })
}

fn differentiate_order(expr: &Expr, var: &SymbolId, order: u8) -> Result<Expr, VerifyFailure> {
    let mut current = expr.clone();
    for _ in 0..order {
        current = diff::differentiate(&current, var).map_err(|_| VerifyFailure::TaylorMismatch)?;
    }
    Ok(current)
}
