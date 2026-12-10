//! Structural predicates and degree helpers shared by `classifier`.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_rational;

use super::classifier::{Classification, ProblemKind};
use super::poly_extract::{self, degree_of};

pub(crate) fn inequality_residual(input: &Expr) -> Expr {
    match input {
        Expr::Rel(_, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        _ => input.clone(),
    }
}

pub(crate) fn inequality_is_rational(input: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some(form) = extract_rational(&inequality_residual(input), var)? else {
        return Ok(false);
    };
    Ok(form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty())
}

pub(crate) fn inequality_degree(input: &Expr, var: &SymbolId) -> Result<u8, Unsupported> {
    let Some(coefficients) =
        poly_extract::expression_coefficients(&inequality_residual(input), var)?
    else {
        return Err(Unsupported::OutOfScope("inequality_degree_or_form: M2"));
    };
    Ok(degree_of(&coefficients))
}

pub(crate) fn is_rational_equation(input: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(input) else {
        return Ok(false);
    };
    let Some(form) = extract_rational(&residual, var)? else {
        return Ok(false);
    };
    Ok(form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty())
}

pub(crate) fn is_rational(input: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some(form) = extract_rational(input, var)? else {
        return Ok(false);
    };
    Ok(form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty())
}

pub(crate) fn expression_degree(input: &Expr, var: &SymbolId) -> Result<Option<u8>, Unsupported> {
    let coefficients = poly_extract::expression_coefficients(input, var)?;
    Ok(coefficients.as_ref().map(degree_of))
}

pub(crate) fn contains_radical(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => args
            .first()
            .is_some_and(|radicand| radicand.free_symbols().contains(var)),
        Expr::Func(FuncKind::Root, args) => args
            .get(1)
            .is_some_and(|radicand| radicand.free_symbols().contains(var)),
        Expr::Pow(base, exponent) => {
            let fractional = matches!(exponent.as_ref(), Expr::Rat(value)
                if value.denom().to_i64().is_some_and(|denom| denom % 2 == 0));
            (fractional && base.free_symbols().contains(var))
                || contains_radical(base, var)
                || contains_radical(exponent, var)
        }
        other => other.any_child(|child| contains_radical(child, var)),
    }
}

pub(crate) fn transcendental_kind(
    input: &Expr,
    var: &SymbolId,
) -> Result<Option<ProblemKind>, Unsupported> {
    if contains_abs(input, var) {
        return Ok(Some(ProblemKind::AbsoluteEq { var: var.clone() }));
    }
    if contains_log(input, var) {
        if contains_exp(input, var) {
            return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
        }
        return Ok(Some(ProblemKind::LogarithmicEq { var: var.clone() }));
    }
    if contains_exp(input, var) {
        return Ok(Some(ProblemKind::ExponentialEq { var: var.clone() }));
    }
    Ok(None)
}

pub(crate) fn contains_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.iter().any(|arg| arg.free_symbols().contains(var)),
        other => other.any_child(|child| contains_abs(child, var)),
    }
}

pub(crate) fn contains_log(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, args) => {
            args.iter().any(|arg| arg.free_symbols().contains(var))
        }
        other => other.any_child(|child| contains_log(child, var)),
    }
}

pub(crate) fn contains_exp(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(base, exponent) => {
            exponent.free_symbols().contains(var)
                || contains_exp(base, var)
                || contains_exp(exponent, var)
        }
        other => other.any_child(|child| contains_exp(child, var)),
    }
}

pub(crate) fn contains_powers_logs(expr: &Expr) -> bool {
    match expr {
        Expr::Func(
            FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Ln
            | FuncKind::Log10
            | FuncKind::Log
            | FuncKind::Abs,
            _,
        ) => true,
        Expr::Pow(base, exponent) => {
            matches!(base.as_ref(), Expr::Const(MathConst::E))
                || matches!(exponent.as_ref(), Expr::Rat(r) if !r.is_integer())
                || contains_powers_logs(base)
                || contains_powers_logs(exponent)
        }
        other => other.any_child(contains_powers_logs),
    }
}

#[allow(clippy::too_many_lines)]
pub(crate) fn classify_system(
    input: &Expr,
    opts: &crate::ast::Opts,
) -> Result<super::classifier::Classification, Unsupported> {
    let Expr::System(equations) = input else {
        return Err(Unsupported::OutOfScope("invalid_system"));
    };
    let symbols = input.free_symbols();
    if equations.len() >= 2
        && equations.iter().all(|item| {
            matches!(
                item,
                Expr::Rel(
                    crate::ast::RelOp::Lt
                        | crate::ast::RelOp::Le
                        | crate::ast::RelOp::Gt
                        | crate::ast::RelOp::Ge,
                    _,
                    _
                )
            )
        })
    {
        if symbols.len() != 1 {
            return Err(Unsupported::NeedsAssumption {
                reason: "multiple_variables_specify_target",
                symbols: symbols.into_iter().collect(),
            });
        }
        let Some(var) = symbols.into_iter().next() else {
            return Err(Unsupported::OutOfScope("invalid_system"));
        };
        if opts.target_var().is_some_and(|target| target != &var) {
            return Err(Unsupported::OutOfScope("invalid_system"));
        }
        return Ok(super::classifier::Classification {
            problem: input.clone(),
            kind: ProblemKind::IneqSystem { var: var.clone() },
            target: Some(var.clone()),
            target_vars: vec![var],
        });
    }
    if equations.len() < 2
        || !equations
            .iter()
            .all(|equation| matches!(equation, Expr::Rel(crate::ast::RelOp::Eq, _, _)))
    {
        return Err(Unsupported::OutOfScope("invalid_system"));
    }
    let (unknowns, params) = match opts.system_vars() {
        Some(vars) => {
            let mut unknowns = vars.to_vec();
            unknowns.sort();
            unknowns.dedup();
            if unknowns.iter().any(|var| !symbols.contains(var)) {
                return Err(Unsupported::OutOfScope("invalid_system"));
            }
            let params = symbols
                .iter()
                .filter(|symbol| !unknowns.contains(symbol))
                .cloned()
                .collect::<Vec<_>>();
            (unknowns, params)
        }
        None if symbols.len() <= equations.len() => {
            (symbols.iter().cloned().collect::<Vec<_>>(), Vec::new())
        }
        None => {
            return Err(Unsupported::NeedsAssumption {
                reason: "parametric_system_specify_unknowns",
                symbols: symbols.into_iter().collect(),
            });
        }
    };
    if equations.len() > 3 || unknowns.len() > 3 || unknowns.is_empty() {
        return Err(Unsupported::OutOfScope("systems_over_3x3: M4"));
    }
    let all_linear = equations
        .iter()
        .all(|equation| linear_in_unknowns(equation, &unknowns));
    if !all_linear {
        let square = unknowns.len() == equations.len() && (2..=3).contains(&equations.len());
        if square && params.is_empty() {
            return Ok(super::classifier::Classification {
                problem: input.clone(),
                kind: ProblemKind::NonlinearSystem {
                    vars: unknowns.clone(),
                },
                target: None,
                target_vars: unknowns,
            });
        }
        return Err(Unsupported::OutOfScope("nonlinear_systems: M4"));
    }
    match params.len() {
        1 if equations.len() != unknowns.len() => {
            Err(Unsupported::OutOfScope("non_square_parametric_system"))
        }
        0 | 1 => Ok(super::classifier::Classification {
            problem: input.clone(),
            kind: ProblemKind::LinearSystem {
                vars: unknowns.clone(),
            },
            target: None,
            target_vars: unknowns,
        }),
        _ => Err(Unsupported::OutOfScope("multi_param_system")),
    }
}

fn linear_in_unknowns(equation: &Expr, unknowns: &[SymbolId]) -> bool {
    let Some(residual) = poly_extract::equation_residual(equation) else {
        return false;
    };
    let Ok(Some(poly)) = crate::poly::multivar::MultiPoly::from_expr(&residual) else {
        return super::surd_scale::scaled_linear_row(equation, unknowns)
            .ok()
            .flatten()
            .is_some();
    };
    poly.terms().keys().all(|monomial| {
        let mut seen = 0_usize;
        for (var, exponent) in monomial {
            if unknowns.contains(var) {
                if *exponent != 1 {
                    return false;
                }
                seen += 1;
            }
        }
        seen <= 1
    })
}

pub(crate) fn classify_parametric_equation(
    input: &Expr,
    target: &SymbolId,
) -> Result<Classification, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(input) else {
        return Err(Unsupported::OutOfScope("parametric_form_not_supported"));
    };
    let degree = match MultiPoly::from_expr(&residual)? {
        Some(poly) => poly.degree_in(target),
        None => 0,
    };
    let supported = (1..=2).contains(&degree) || super::m2_literal::supported(input, target)?;
    if !supported {
        return Err(Unsupported::OutOfScope("parametric_form_not_supported"));
    }
    Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::ParametricEq {
            var: target.clone(),
        },
        target_vars: vec![target.clone()],
        target: Some(target.clone()),
    })
}

pub(crate) fn classify_parametric_inequality(
    input: &Expr,
    target: &SymbolId,
) -> Result<Classification, Unsupported> {
    let residual = inequality_residual(input);
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Err(Unsupported::OutOfScope(
            "parametric_ineq_form_not_supported",
        ));
    };
    let coefficients = poly.coeffs_in(target);
    let degree = coefficients.keys().next_back().copied().unwrap_or(0);
    let supported = match degree {
        1 => coefficients.get(&1).is_some_and(|value| !value.is_zero()),
        2 => {
            coefficients.get(&1).is_none_or(MultiPoly::is_zero)
                && coefficients
                    .get(&2)
                    .and_then(MultiPoly::as_constant)
                    .is_some_and(|value| !value.is_zero())
        }
        _ => false,
    };
    if !supported {
        return Err(Unsupported::OutOfScope(
            "parametric_ineq_form_not_supported",
        ));
    }
    Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::ParametricIneq {
            var: target.clone(),
        },
        target_vars: vec![target.clone()],
        target: Some(target.clone()),
    })
}

pub(crate) fn check_relation(input: &Expr) -> Result<(), Unsupported> {
    match input {
        Expr::Rel(_, _, _) => Ok(()),
        Expr::System(_) => Err(Unsupported::OutOfScope("systems: M2")),
        _ => Ok(()),
    }
}
