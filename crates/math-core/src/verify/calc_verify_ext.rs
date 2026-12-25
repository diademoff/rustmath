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

const IMPLICIT_PARAM_NAMES: &[&str] = &["a", "b", "c", "k", "m", "n", "p", "q", "r"];

/// Independent implicit-derivative check: verifies `H_x + H_y * y' == 0` (order 1)
/// or `H_y^3 * y'' + (H_xx * H_y^2 - 2 * H_xy * H_x * H_y + H_yy * H_x^2) == 0` (order 2).
pub(crate) fn check_implicit_derivative(ctx: &Ctx<'_>, step: &Step) -> Calc {
    let node = match ctx.original_problem {
        Expr::Deriv { .. } => ctx.original_problem,
        _ => &step.before,
    };
    let Expr::Deriv { body, var, order } = node else {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    };
    if *order != 1 && *order != 2 {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    }
    let Some(var) = var else {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    };
    let (dependent, partial_x, partial_y) = match body.as_ref() {
        Expr::Rel(RelOp::Eq, lhs, rhs) => implicit_partials(lhs, rhs, var)?,
        _ => return Err(VerifyFailure::ImplicitDerivMismatch),
    };
    if !implicit_deriv_hy_nonzero_ok(eval::equivalent(&partial_y, &Expr::int(0))) {
        return Err(VerifyFailure::ImplicitDerivMismatch);
    }
    let residual = if *order == 1 {
        Expr::add(vec![
            partial_x,
            Expr::mul(vec![partial_y, step.after.clone()]),
        ])
    } else {
        let hxx = diff::differentiate(&partial_x, var)
            .map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
        let hxy = diff::differentiate(&partial_x, &dependent)
            .map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
        let hyy = diff::differentiate(&partial_y, &dependent)
            .map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
        Expr::add(vec![
            Expr::mul(vec![
                Expr::pow(partial_y.clone(), Expr::int(3)),
                step.after.clone(),
            ]),
            Expr::mul(vec![hxx, Expr::pow(partial_y.clone(), Expr::int(2))]),
            Expr::mul(vec![Expr::int(-2), hxy, partial_x.clone(), partial_y]),
            Expr::mul(vec![hyy, Expr::pow(partial_x, Expr::int(2))]),
        ])
    };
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
) -> Result<(SymbolId, Expr, Expr), VerifyFailure> {
    let residual = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let mut others: Vec<SymbolId> = residual
        .free_symbols()
        .into_iter()
        .filter(|symbol| symbol != var)
        .collect();
    let dependent = if others.len() == 1 {
        others.remove(0)
    } else {
        let y_sym = SymbolId::new("y");
        if var != &y_sym
            && others.contains(&y_sym)
            && others
                .iter()
                .all(|s| s == &y_sym || IMPLICIT_PARAM_NAMES.contains(&s.as_str()))
        {
            y_sym
        } else {
            return Err(VerifyFailure::ImplicitDerivMismatch);
        }
    };
    let partial_x =
        diff::differentiate(&residual, var).map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
    let partial_y = diff::differentiate(&residual, &dependent)
        .map_err(|_| VerifyFailure::ImplicitDerivMismatch)?;
    Ok((dependent, partial_x, partial_y))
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
    if order > 8 || ctx.active_domain.base_set != crate::ast::BaseSet::Real {
        return Err(VerifyFailure::TaylorMismatch);
    }
    if contains_integral(function)
        && let Some(valid) = super::taylor_exact::certificate(function, var, point, order, step)
    {
        return valid
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::TaylorMismatch);
    }
    let at_center = domain_check::substitute_expr(function, var, point);
    domain_check::check_domain(ctx.active_domain, &at_center, &Expr::int(0))?;
    if let Some(valid) = super::taylor_exact::certificate(function, var, point, order, step) {
        return valid
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::TaylorMismatch);
    }
    compare_derivatives(function, &step.after, var, point, order)
}

fn contains_integral(expr: &Expr) -> bool {
    matches!(expr, Expr::Integral { .. }) || expr.any_child(contains_integral)
}

fn compare_derivatives(
    function: &Expr,
    polynomial: &Expr,
    var: &SymbolId,
    point: &Expr,
    order: usize,
) -> Calc {
    let excess_degree = u8::try_from(order + 1).map_err(|_| VerifyFailure::TaylorMismatch)?;
    let excess = differentiate_order(polynomial, var, excess_degree)?;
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
        let actual = differentiate_order(polynomial, var, degree)?;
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
