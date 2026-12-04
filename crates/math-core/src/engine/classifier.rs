//! Problem classification, target inference and exact polynomial extraction.

use std::collections::BTreeMap;

use crate::ast::{Expr, Opts, RelOp, SymbolId, Unsupported};
use crate::canon::canon_expand;
use crate::num::{NumError, Rat};

/// The M1 problem families the engine can solve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ProblemKind {
    /// Evaluate or simplify an expression.
    Arithmetic,
    /// Solve a linear equation, optionally without a free variable.
    LinearEq { var: Option<SymbolId> },
    /// Solve a quadratic equation.
    QuadraticEq { var: SymbolId },
}

/// A classified problem together with its resolved target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Classification {
    pub(crate) problem: Expr,
    pub(crate) kind: ProblemKind,
    pub(crate) target: Option<SymbolId>,
}

/// Rejects unsupported inputs and infers the M1 problem family.
///
/// # Errors
///
/// Returns [`Unsupported`] for opaque nodes, complex roots, inequalities,
/// parametric equations, or polynomial degrees outside M1.
pub(crate) fn classify(input: &Expr, opts: &Opts) -> Result<Classification, Unsupported> {
    if input.contains_opaque() {
        return Err(Unsupported::OutOfScope("opaque_node_not_supported_in_m1"));
    }
    if opts.allow_complex() {
        return Err(Unsupported::OutOfScope("complex_roots: M4"));
    }
    check_relation(input)?;
    let symbols = input.free_symbols();
    if let Some(target) = opts.target_var() {
        let extras = symbols
            .iter()
            .filter(|symbol| *symbol != target)
            .cloned()
            .collect::<Vec<_>>();
        if !extras.is_empty() {
            return Err(Unsupported::OutOfScope("parametric_equations: M2"));
        }
        return classify_equation(input, Some(target.clone()));
    }
    match symbols.len() {
        0 => Ok(Classification {
            problem: input.clone(),
            kind: constant_kind(input),
            target: None,
        }),
        1 => {
            let Some(var) = symbols.into_iter().next() else {
                return Ok(Classification {
                    problem: input.clone(),
                    kind: ProblemKind::Arithmetic,
                    target: None,
                });
            };
            let mut classification = classify_equation(input, Some(var.clone()))?;
            if matches!(classification.kind, ProblemKind::Arithmetic) {
                classification.target = Some(var);
            }
            Ok(classification)
        }
        _ => Err(Unsupported::NeedsAssumption {
            reason: "multiple_variables_specify_target",
            symbols: symbols.into_iter().collect(),
        }),
    }
}

fn check_relation(input: &Expr) -> Result<(), Unsupported> {
    match input {
        Expr::Rel(RelOp::Eq, _, _) => Ok(()),
        Expr::Rel(_, _, _) => Err(Unsupported::OutOfScope("inequalities: M2")),
        Expr::System(_) => Err(Unsupported::OutOfScope("systems: M2")),
        _ => Ok(()),
    }
}

fn constant_kind(input: &Expr) -> ProblemKind {
    match input {
        Expr::Rel(RelOp::Eq, _, _) => ProblemKind::LinearEq { var: None },
        _ => ProblemKind::Arithmetic,
    }
}

fn classify_equation(
    input: &Expr,
    target: Option<SymbolId>,
) -> Result<Classification, Unsupported> {
    let Expr::Rel(RelOp::Eq, _, _) = input else {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::Arithmetic,
            target,
        });
    };
    let Some(var) = target else {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::LinearEq { var: None },
            target: None,
        });
    };
    let degree = equation_degree(input, &var)?;
    let kind = match degree {
        0 | 1 => ProblemKind::LinearEq {
            var: Some(var.clone()),
        },
        2 => ProblemKind::QuadraticEq { var: var.clone() },
        _ => {
            return Err(Unsupported::OutOfScope("equation_degree_or_form: M2"));
        }
    };
    Ok(Classification {
        problem: input.clone(),
        kind,
        target: Some(var),
    })
}

/// Returns the polynomial degree of the equation residual in `var`.
///
/// # Errors
///
/// Returns [`Unsupported`] when the residual is not an M1 polynomial.
pub(crate) fn equation_degree(problem: &Expr, var: &SymbolId) -> Result<u8, Unsupported> {
    let Some(coefficients) = polynomial_coefficients(problem, var)? else {
        return Err(Unsupported::OutOfScope("equation_degree_or_form: M2"));
    };
    Ok(degree_of(&coefficients))
}

/// Expands an equation residual into a degree-to-rational-coefficient map.
///
/// # Errors
///
/// Propagates canonicalization and numeric failures.
pub(crate) fn polynomial_coefficients(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let Some(residual) = equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = canon_expand(&residual)?;
    polynomial_map(&expanded, var, 0)
}

fn equation_residual(problem: &Expr) -> Option<Expr> {
    match problem {
        Expr::Rel(RelOp::Eq, left, right) => Some(Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ])),
        _ => None,
    }
}

fn polynomial_map(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    if depth > MAX_POLY_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(Some(constant_map(Rat::from_int(value.clone())))),
        Expr::Rat(value) => Ok(Some(constant_map(value.clone()))),
        Expr::Symbol(name) if name == var => {
            let mut map = BTreeMap::new();
            map.insert(1, Rat::one());
            Ok(Some(map))
        }
        Expr::Symbol(_)
        | Expr::Const(_)
        | Expr::Func(_, _)
        | Expr::Rel(_, _, _)
        | Expr::System(_)
        | Expr::Opaque(_) => Ok(None),
        Expr::Add(items) => fold_sum(items, var, next),
        Expr::Mul(items) => fold_product(items, var, next),
        Expr::Pow(base, exponent) => fold_power(base, exponent, var, next),
    }
}

fn fold_sum(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let mut total = BTreeMap::new();
    for item in items {
        let Some(map) = polynomial_map(item, var, depth)? else {
            return Ok(None);
        };
        add_into(&mut total, &map)?;
    }
    clean(&mut total);
    Ok(Some(total))
}

fn fold_product(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let mut total = constant_map(Rat::one());
    for item in items {
        let Some(map) = polynomial_map(item, var, depth)? else {
            return Ok(None);
        };
        let Some(product) = multiply_maps(&total, &map)? else {
            return Ok(None);
        };
        total = product;
    }
    clean(&mut total);
    Ok(Some(total))
}

fn fold_power(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let Expr::Int(power) = exponent else {
        return Ok(None);
    };
    let Some(power) = power.to_i64().and_then(|value| u32::try_from(value).ok()) else {
        return Ok(None);
    };
    if power > MAX_POLY_DEGREE {
        return Ok(None);
    }
    let Some(base) = polynomial_map(base, var, depth)? else {
        return Ok(None);
    };
    let mut total = constant_map(Rat::one());
    for _ in 0..power {
        let Some(product) = multiply_maps(&total, &base)? else {
            return Ok(None);
        };
        total = product;
    }
    clean(&mut total);
    Ok(Some(total))
}

fn constant_map(value: Rat) -> BTreeMap<u32, Rat> {
    let mut map = BTreeMap::new();
    if !value.is_zero() {
        map.insert(0, value);
    }
    map
}

fn add_into(
    target: &mut BTreeMap<u32, Rat>,
    source: &BTreeMap<u32, Rat>,
) -> Result<(), Unsupported> {
    for (degree, value) in source {
        let entry = target.entry(*degree).or_insert_with(Rat::zero);
        *entry = entry.checked_add(value).map_err(num_error)?;
    }
    Ok(())
}

fn multiply_maps(
    left: &BTreeMap<u32, Rat>,
    right: &BTreeMap<u32, Rat>,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let mut product = BTreeMap::new();
    for (left_degree, left_value) in left {
        for (right_degree, right_value) in right {
            let degree = left_degree
                .checked_add(*right_degree)
                .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
            if degree > MAX_POLY_DEGREE {
                return Ok(None);
            }
            let value = left_value.checked_mul(right_value).map_err(num_error)?;
            let entry = product.entry(degree).or_insert_with(Rat::zero);
            *entry = entry.checked_add(&value).map_err(num_error)?;
        }
    }
    clean(&mut product);
    Ok(Some(product))
}

fn clean(map: &mut BTreeMap<u32, Rat>) {
    map.retain(|_, value| !value.is_zero());
}

fn degree_of(coefficients: &BTreeMap<u32, Rat>) -> u8 {
    coefficients
        .iter()
        .filter(|(_, value)| !value.is_zero())
        .map(|(degree, _)| *degree)
        .max()
        .and_then(|degree| u8::try_from(degree).ok())
        .unwrap_or(0)
}

/// Returns one coefficient, or zero when the degree is absent.
pub(crate) fn coefficient(coefficients: &BTreeMap<u32, Rat>, degree: u32) -> Rat {
    coefficients.get(&degree).cloned().unwrap_or_else(Rat::zero)
}

/// Renders an exact rational as an expression.
pub(crate) fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

/// Maps a numeric budget failure onto the public error type.
pub(crate) fn num_error(_error: NumError) -> Unsupported {
    Unsupported::OutOfScope("integer_bit_budget_exceeded")
}

/// Hard polynomial degree budget for coefficient extraction.
const MAX_POLY_DEGREE: u32 = 8;
/// Maximum structural recursion depth for coefficient extraction.
const MAX_POLY_DEPTH: usize = 8;
