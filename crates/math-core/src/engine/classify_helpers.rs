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
            (fractional && base.free_symbols().contains(var)) || contains_radical(base, var)
        }
        Expr::Func(_, args) => args.iter().any(|arg| contains_radical(arg, var)),
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| contains_radical(item, var))
        }
        Expr::Rel(_, left, right) => contains_radical(left, var) || contains_radical(right, var),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => false,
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
        Expr::Pow(base, exponent) => contains_abs(base, var) || contains_abs(exponent, var),
        Expr::Func(_, args) => args.iter().any(|arg| contains_abs(arg, var)),
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| contains_abs(item, var))
        }
        Expr::Rel(_, left, right) => contains_abs(left, var) || contains_abs(right, var),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => false,
    }
}

pub(crate) fn contains_log(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, args) => {
            args.iter().any(|arg| arg.free_symbols().contains(var))
        }
        Expr::Pow(base, exponent) => contains_log(base, var) || contains_log(exponent, var),
        Expr::Func(_, args) => args.iter().any(|arg| contains_log(arg, var)),
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| contains_log(item, var))
        }
        Expr::Rel(_, left, right) => contains_log(left, var) || contains_log(right, var),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => false,
    }
}

pub(crate) fn contains_exp(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(base, exponent) => {
            exponent.free_symbols().contains(var)
                || contains_exp(base, var)
                || contains_exp(exponent, var)
        }
        Expr::Func(_, args) => args.iter().any(|arg| contains_exp(arg, var)),
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| contains_exp(item, var))
        }
        Expr::Rel(_, left, right) => contains_exp(left, var) || contains_exp(right, var),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => false,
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
                || contains_powers_logs(base)
                || contains_powers_logs(exponent)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(contains_powers_logs)
        }
        Expr::Rel(_, left, right) => contains_powers_logs(left) || contains_powers_logs(right),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => false,
    }
}

pub(crate) fn classify_system(
    input: &Expr,
    opts: &crate::ast::Opts,
) -> Result<super::classifier::Classification, Unsupported> {
    let Expr::System(equations) = input else {
        return Err(Unsupported::OutOfScope("invalid_system"));
    };
    if equations.len() < 2
        || !equations
            .iter()
            .all(|equation| matches!(equation, Expr::Rel(crate::ast::RelOp::Eq, _, _)))
    {
        return Err(Unsupported::OutOfScope("invalid_system"));
    }
    let symbols = input.free_symbols();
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
    if !equations
        .iter()
        .all(|equation| linear_in_unknowns(equation, &unknowns))
    {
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
        return false;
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
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Err(Unsupported::OutOfScope("parametric_form_not_supported"));
    };
    let degree = poly.degree_in(target);
    if !(1..=2).contains(&degree) {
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
