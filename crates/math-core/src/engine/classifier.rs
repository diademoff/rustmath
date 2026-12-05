//! Problem classification, target inference and exact polynomial extraction.

use crate::ast::{Expr, FuncKind, MathConst, Opts, RelOp, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_rational;

use super::poly_extract::{self, degree_of};

/// The M1 and M2 expression problem families the engine can solve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ProblemKind {
    /// Evaluate or simplify an expression.
    Arithmetic,
    /// Solve a linear equation, optionally without a free variable.
    LinearEq { var: Option<SymbolId> },
    /// Solve a quadratic equation.
    QuadraticEq { var: SymbolId },
    /// Solve a higher-degree polynomial equation (degree `3..=8`).
    HigherPolyEq { var: SymbolId },
    /// Solve a rational equation by clearing denominators.
    RationalEq { var: SymbolId },
    /// Solve a radical equation by isolating and raising.
    RadicalEq { var: SymbolId },
    /// Solve an exponential equation.
    ExponentialEq { var: SymbolId },
    /// Solve a logarithmic equation.
    LogarithmicEq { var: SymbolId },
    /// Solve an absolute-value equation.
    AbsoluteEq { var: SymbolId },
    /// Solve a degree-one or degree-two equation with symbolic parameters.
    ParametricEq { var: SymbolId },
    /// Simplify a univariate polynomial expression.
    PolynomialExpr { var: SymbolId },
    /// Combine or cancel a univariate rational expression.
    RationalExpr { var: SymbolId },
    /// Simplify roots, logarithms, exponentials or absolute values.
    PowersLogsExpr,
}

/// A classified problem together with its resolved target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Classification {
    pub(crate) problem: Expr,
    pub(crate) kind: ProblemKind,
    pub(crate) target: Option<SymbolId>,
}

/// Rejects unsupported inputs and infers the problem family.
///
/// # Errors
///
/// Returns [`Unsupported`] for opaque nodes, complex roots, inequalities,
/// parametric equations, or polynomial degrees outside the supported range.
pub(crate) fn classify(input: &Expr, opts: &Opts) -> Result<Classification, Unsupported> {
    if input.contains_opaque() {
        return Err(Unsupported::OutOfScope("opaque_node_not_supported_in_m1"));
    }
    if opts.allow_complex() {
        return Err(Unsupported::OutOfScope("complex_roots: M4"));
    }
    check_relation(input)?;
    let symbols = input.free_symbols();
    let explicit = opts.target_var().cloned();
    if let Some(target) = &explicit {
        let extras = symbols
            .iter()
            .filter(|symbol| *symbol != target)
            .cloned()
            .collect::<Vec<_>>();
        if !extras.is_empty() {
            if !symbols.contains(target) {
                return Err(Unsupported::OutOfScope("parametric_equations: M2"));
            }
            if extras.len() > 6 {
                return Err(Unsupported::OutOfScope("parametric_form_not_supported"));
            }
            if matches!(input, Expr::Rel(RelOp::Eq, _, _)) {
                return classify_parametric_equation(input, target);
            }
            return Err(Unsupported::OutOfScope("parametric_equations: M2"));
        }
    }
    if matches!(input, Expr::Rel(RelOp::Eq, _, _)) {
        return classify_equation_input(input, explicit, symbols.len());
    }
    let target = match (explicit, symbols.len()) {
        (Some(target), _) => Some(target),
        (None, 0) => None,
        (None, 1) => symbols.into_iter().next(),
        (None, _) => {
            return Err(Unsupported::NeedsAssumption {
                reason: "multiple_variables_specify_target",
                symbols: symbols.into_iter().collect(),
            });
        }
    };
    classify_expression(input, target)
}

fn classify_equation_input(
    input: &Expr,
    explicit: Option<SymbolId>,
    symbol_count: usize,
) -> Result<Classification, Unsupported> {
    if let Some(target) = explicit {
        return classify_equation(input, Some(target));
    }
    match symbol_count {
        0 => Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::LinearEq { var: None },
            target: None,
        }),
        1 => {
            let Some(var) = input.free_symbols().into_iter().next() else {
                return Ok(Classification {
                    problem: input.clone(),
                    kind: ProblemKind::Arithmetic,
                    target: None,
                });
            };
            classify_equation(input, Some(var))
        }
        _ => Err(Unsupported::NeedsAssumption {
            reason: "multiple_variables_specify_target",
            symbols: input.free_symbols().into_iter().collect(),
        }),
    }
}

fn classify_parametric_equation(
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
        target: Some(target.clone()),
    })
}

fn check_relation(input: &Expr) -> Result<(), Unsupported> {
    match input {
        Expr::Rel(RelOp::Eq, _, _) => Ok(()),
        Expr::Rel(_, _, _) => Err(Unsupported::OutOfScope("inequalities: M2")),
        Expr::System(_) => Err(Unsupported::OutOfScope("systems: M2")),
        _ => Ok(()),
    }
}

fn classify_equation(
    input: &Expr,
    target: Option<SymbolId>,
) -> Result<Classification, Unsupported> {
    let Some(var) = target else {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::LinearEq { var: None },
            target: None,
        });
    };
    if let Some(kind) = transcendental_kind(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind,
            target: Some(var),
        });
    }
    if contains_radical(input, &var) {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RadicalEq { var: var.clone() },
            target: Some(var),
        });
    }
    if is_rational_equation(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalEq { var: var.clone() },
            target: Some(var),
        });
    }
    let degree = equation_degree(input, &var)?;
    let kind = match degree {
        0 | 1 => ProblemKind::LinearEq {
            var: Some(var.clone()),
        },
        2 => ProblemKind::QuadraticEq { var: var.clone() },
        3..=8 => ProblemKind::HigherPolyEq { var: var.clone() },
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

fn contains_radical(expr: &Expr, var: &SymbolId) -> bool {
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

fn transcendental_kind(input: &Expr, var: &SymbolId) -> Result<Option<ProblemKind>, Unsupported> {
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

fn contains_abs(expr: &Expr, var: &SymbolId) -> bool {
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

fn contains_log(expr: &Expr, var: &SymbolId) -> bool {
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

fn contains_exp(expr: &Expr, var: &SymbolId) -> bool {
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

fn is_rational_equation(input: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(input) else {
        return Ok(false);
    };
    let Some(form) = extract_rational(&residual, var)? else {
        return Ok(false);
    };
    Ok(form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty())
}

fn classify_expression(
    input: &Expr,
    target: Option<SymbolId>,
) -> Result<Classification, Unsupported> {
    let present = target
        .as_ref()
        .filter(|var| input.free_symbols().contains(*var))
        .cloned();
    if contains_powers_logs(input) {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::PowersLogsExpr,
            target: present,
        });
    }
    let Some(var) = present else {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::Arithmetic,
            target: None,
        });
    };
    if is_rational(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalExpr { var: var.clone() },
            target: Some(var),
        });
    }
    let degree = expression_degree(input, &var)?;
    let kind = match degree {
        Some(2..=8) => ProblemKind::PolynomialExpr { var: var.clone() },
        _ => ProblemKind::Arithmetic,
    };
    Ok(Classification {
        problem: input.clone(),
        kind,
        target: Some(var),
    })
}

fn is_rational(input: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some(form) = extract_rational(input, var)? else {
        return Ok(false);
    };
    Ok(form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty())
}

fn expression_degree(input: &Expr, var: &SymbolId) -> Result<Option<u8>, Unsupported> {
    let coefficients = poly_extract::expression_coefficients(input, var)?;
    Ok(coefficients.as_ref().map(degree_of))
}

fn contains_powers_logs(expr: &Expr) -> bool {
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

/// Returns the polynomial degree of the equation residual in `var`.
///
/// # Errors
///
/// Returns [`Unsupported`] when the residual is not a supported polynomial.
pub(crate) fn equation_degree(problem: &Expr, var: &SymbolId) -> Result<u8, Unsupported> {
    let Some(coefficients) = poly_extract::polynomial_coefficients(problem, var)? else {
        return Err(Unsupported::OutOfScope("equation_degree_or_form: M2"));
    };
    Ok(degree_of(&coefficients))
}
