//! Structural predicates and degree helpers shared by `classifier`.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::coordinate;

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
            let fractional = crate::canon::canon(exponent)
                .ok()
                .and_then(|c| crate::canon::eval::as_rat(&c))
                .is_some_and(|value| value.denom().to_i64().is_some_and(|denom| denom >= 2));
            (fractional && base.free_symbols().contains(var))
                || contains_radical(base, var)
                || contains_radical(exponent, var)
        }
        other => other.any_child(|child| contains_radical(child, var)),
    }
}

/// True when the expression contains any square or nth root, regardless of target.
pub(crate) fn contains_any_radical(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
        || expr.any_child(contains_any_radical)
}

pub(crate) fn transcendental_kind(
    input: &Expr,
    var: &SymbolId,
) -> Result<Option<ProblemKind>, Unsupported> {
    let pure_radical_with_abs = contains_radical(input, var)
        && !contains_log(input, var)
        && !contains_exp(input, var)
        && crate::canon::canon(input)
            .ok()
            .is_none_or(|c| contains_radical(&c, var));
    if (contains_abs(input, var) && !pure_radical_with_abs)
        || (contains_radical(input, var)
            && !contains_log(input, var)
            && !contains_exp(input, var)
            && crate::canon::canon(input)
                .ok()
                .is_some_and(|c| contains_abs(&c, var) && !contains_radical(&c, var)))
    {
        return Ok(Some(ProblemKind::AbsoluteEq { var: var.clone() }));
    }
    if coordinate::loses_zero_power_guard(input, var) {
        return Err(Unsupported::OutOfScope("coordinate_zero_power_domain"));
    }
    match coordinate::parse(input, var) {
        Some(coordinate::Shape::Power(..)) => {
            return Ok(Some(ProblemKind::HigherPolyEq { var: var.clone() }));
        }
        Some(coordinate::Shape::Isolated(..) | coordinate::Shape::FracPower { .. }) => {
            return Ok(Some(ProblemKind::RadicalEq { var: var.clone() }));
        }
        _ => {}
    }
    if contains_log(input, var) {
        if contains_exp(input, var)
            && coordinate::parse(input, var).is_none()
            && crate::poly::unipoly::mixed::parse(input, var).is_none()
        {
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
                || crate::canon::eval::as_rat(exponent).is_some_and(|r| !r.is_integer())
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
    let symbols: std::collections::BTreeSet<SymbolId> = equations
        .iter()
        .flat_map(|item| match item {
            Expr::FuncCall { name, args, .. } if name.as_str() == "union_ineq" => {
                args.iter().flat_map(Expr::free_symbols).collect()
            }
            other => other.free_symbols(),
        })
        .collect();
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
            ) || super::ineq_union::is_union_ineq(item)
        })
    {
        if symbols.len() == 2
            && (2..=3).contains(&equations.len())
            && let Some(var) = opts.target_var()
            && symbols.contains(var)
        {
            return Ok(super::classifier::Classification {
                problem: input.clone(),
                kind: ProblemKind::ParametricIneq { var: var.clone() },
                target: Some(var.clone()),
                target_vars: vec![var.clone()],
            });
        }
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
        None if symbols.len() <= equations.len() || all_indexed_unknowns(&symbols) => {
            (symbols.iter().cloned().collect::<Vec<_>>(), Vec::new())
        }
        None if indexed_unknown_subset(&symbols)
            .or_else(|| super::systems_param_cramer::trig_linear_unknowns(input))
            .or_else(|| super::systems_param_cramer::multi_param_unknowns(input, &symbols))
            .is_some() =>
        {
            let unknowns = indexed_unknown_subset(&symbols)
                .or_else(|| super::systems_param_cramer::trig_linear_unknowns(input))
                .or_else(|| super::systems_param_cramer::multi_param_unknowns(input, &symbols))
                .unwrap_or_default();
            let params = symbols
                .iter()
                .filter(|symbol| !unknowns.contains(symbol))
                .cloned()
                .collect::<Vec<_>>();
            (unknowns, params)
        }
        None if opts.target_var().is_some_and(|tv| symbols.contains(tv)) => {
            let Some(tv) = opts.target_var() else {
                return Err(Unsupported::OutOfScope("invalid_system"));
            };
            let others: Vec<SymbolId> = symbols.iter().filter(|s| *s != tv).cloned().collect();
            if others.len() == equations.len()
                && equations.iter().all(|e| linear_in_unknowns(e, &others))
            {
                (others, vec![tv.clone()])
            } else if equations.len() == 2
                && equations
                    .iter()
                    .all(|e| linear_in_unknowns(e, core::slice::from_ref(tv)))
            {
                (vec![tv.clone()], others)
            } else {
                return Err(Unsupported::NeedsAssumption {
                    reason: "parametric_system_specify_unknowns",
                    symbols: symbols.into_iter().collect(),
                });
            }
        }
        None => {
            return Err(Unsupported::NeedsAssumption {
                reason: "parametric_system_specify_unknowns",
                symbols: symbols.into_iter().collect(),
            });
        }
    };
    if equations.len() > 5 || unknowns.len() > 5 || unknowns.is_empty() {
        return Err(Unsupported::OutOfScope("systems_over_5x5"));
    }
    let all_linear = super::systems_param_cramer::trig_linear(input, &unknowns)
        || equations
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
    if (equations.len() > 4 || unknowns.len() > 4) && !params.is_empty() {
        return Err(Unsupported::OutOfScope("systems_over_3x3: M4"));
    }
    match params.len() {
        1.. if equations.len() != unknowns.len()
            && !(params.len() == 2 && equations.len() == 2 && unknowns.len() == 1) =>
        {
            Err(Unsupported::OutOfScope("non_square_parametric_system"))
        }
        _ => Ok(super::classifier::Classification {
            problem: input.clone(),
            kind: ProblemKind::LinearSystem {
                vars: unknowns.clone(),
            },
            target: None,
            target_vars: unknowns,
        }),
    }
}

fn all_indexed_unknowns(symbols: &std::collections::BTreeSet<SymbolId>) -> bool {
    if !(2..=5).contains(&symbols.len()) {
        return false;
    }
    let mut shared_stem: Option<&str> = None;
    for sym in symbols {
        let Some((stem, idx)) = sym.as_str().split_once('_') else {
            return false;
        };
        if !matches!(stem, "x" | "y" | "z" | "u" | "v" | "w")
            || idx.is_empty()
            || !idx.bytes().all(|b| b.is_ascii_digit())
        {
            return false;
        }
        if let Some(prev) = shared_stem {
            if prev != stem {
                return false;
            }
        } else {
            shared_stem = Some(stem);
        }
    }
    shared_stem.is_some()
}

fn indexed_unknown_subset(symbols: &std::collections::BTreeSet<SymbolId>) -> Option<Vec<SymbolId>> {
    let mut by_stem: std::collections::BTreeMap<&str, Vec<SymbolId>> =
        std::collections::BTreeMap::new();
    for sym in symbols {
        if let Some((stem, idx)) = sym.as_str().split_once('_')
            && matches!(stem, "x" | "y" | "z" | "u" | "v" | "w")
            && !idx.is_empty()
            && idx.bytes().all(|b| b.is_ascii_digit())
        {
            by_stem.entry(stem).or_default().push(sym.clone());
        }
    }
    let mut candidates = by_stem
        .into_values()
        .filter(|group| (2..=5).contains(&group.len()));
    let chosen = candidates.next()?;
    if candidates.next().is_some() {
        return None;
    }
    Some(chosen)
}

fn linear_in_unknowns(equation: &Expr, unknowns: &[SymbolId]) -> bool {
    let Some(residual) = poly_extract::equation_residual(equation) else {
        return false;
    };
    let Ok(Some(poly)) = crate::poly::multivar::MultiPoly::from_expr(&residual) else {
        return super::systems_param_cramer::param_rational_linear(equation, unknowns)
            || super::surd_scale::scaled_linear_row(equation, unknowns)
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
    let supported = (1..=2).contains(&degree)
        || super::parametric_higher::supported(input, target)?
        || super::m2_literal::supported(input, target)?;
    if !supported {
        if contains_any_radical(input) {
            return Err(Unsupported::NeedsAssumption {
                reason: "parametric_radical_requires_domain_assumption",
                symbols: input
                    .free_symbols()
                    .into_iter()
                    .filter(|symbol| symbol != target)
                    .collect(),
            });
        }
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
    let supported = match MultiPoly::from_expr(&residual)? {
        Some(poly) => {
            let coefficients = poly.coeffs_in(target);
            let degree = coefficients.keys().next_back().copied().unwrap_or(0);
            match degree {
                1 => coefficients.get(&1).is_some_and(|value| !value.is_zero()),
                2 => super::ineq_param_quad::is_supported_quadratic(&coefficients, target),
                _ => false,
            }
        }
        None => super::ineq_param_abs::is_supported(input, target),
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
