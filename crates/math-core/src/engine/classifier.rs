//! Problem classification, target inference and exact polynomial extraction.

use crate::ast::{Expr, Opts, RelOp, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::classify_helpers::{
    classify_system, contains_abs, contains_exp, contains_log, contains_powers_logs,
    contains_radical, expression_degree, inequality_degree, inequality_is_rational,
    inequality_residual, is_rational, is_rational_equation, transcendental_kind,
};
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
    /// Solve a linear inequality.
    LinearIneq { var: Option<SymbolId> },
    /// Solve a polynomial inequality with a sign chart.
    PolyIneq { var: SymbolId },
    /// Solve a rational inequality with a sign chart.
    RationalIneq { var: SymbolId },
    /// Solve an absolute-value inequality.
    AbsIneq { var: SymbolId },
    /// Solve a single-step radical, exponential or logarithmic inequality.
    TranscendentalIneq { var: SymbolId },
    /// Solve a single-parameter inequality by exact case analysis.
    ParametricIneq { var: SymbolId },
    /// Simplify a univariate polynomial expression.
    PolynomialExpr { var: SymbolId },
    /// Combine or cancel a univariate rational expression.
    RationalExpr { var: SymbolId },
    /// Simplify roots, logarithms, exponentials or absolute values.
    PowersLogsExpr,
    /// Solve a numeric linear system in the given unknowns.
    LinearSystem { vars: Vec<SymbolId> },
}

/// A classified problem together with its resolved target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Classification {
    pub(crate) problem: Expr,
    pub(crate) kind: ProblemKind,
    pub(crate) target: Option<SymbolId>,
    pub(crate) target_vars: Vec<SymbolId>,
}

/// Rejects unsupported inputs and infers the problem family.
///
/// # Errors
///
/// Returns [`Unsupported`] for opaque nodes, complex roots, unsupported
/// inequalities, parametric equations, or polynomial degrees outside the
/// supported range.
pub(crate) fn classify(input: &Expr, opts: &Opts) -> Result<Classification, Unsupported> {
    if input.contains_opaque() {
        return Err(Unsupported::OutOfScope("opaque_node_not_supported_in_m1"));
    }
    if opts.allow_complex() {
        return Err(Unsupported::OutOfScope("complex_roots: M4"));
    }
    if matches!(input, Expr::System(_)) {
        return classify_system(input, opts);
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
            return classify_parametric_inequality(input, target);
        }
    }
    if matches!(input, Expr::Rel(RelOp::Eq, _, _)) {
        return classify_equation_input(input, explicit, symbols.len());
    }
    if matches!(input, Expr::Rel(_, _, _)) {
        return classify_inequality_input(input, explicit, &symbols);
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
            target_vars: Vec::new(),
            target: None,
        }),
        1 => {
            let Some(var) = input.free_symbols().into_iter().next() else {
                return Ok(Classification {
                    problem: input.clone(),
                    kind: ProblemKind::Arithmetic,
                    target_vars: Vec::new(),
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

fn classify_inequality_input(
    input: &Expr,
    explicit: Option<SymbolId>,
    symbols: &std::collections::BTreeSet<SymbolId>,
) -> Result<Classification, Unsupported> {
    let target = match explicit {
        Some(target) => Some(target),
        None => match symbols.len() {
            0 => None,
            1 => symbols.iter().next().cloned(),
            _ => {
                return Err(Unsupported::NeedsAssumption {
                    reason: "multiple_variables_specify_target",
                    symbols: symbols.iter().cloned().collect(),
                });
            }
        },
    };
    let Some(var) = target else {
        return Err(Unsupported::OutOfScope("constant_inequality"));
    };
    if contains_abs(input, &var) {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::AbsIneq { var: var.clone() },
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    if contains_radical(input, &var) || contains_log(input, &var) || contains_exp(input, &var) {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::TranscendentalIneq { var: var.clone() },
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    if contains_powers_logs(input) {
        return Err(Unsupported::OutOfScope("inequality_form_not_supported"));
    }
    if inequality_is_rational(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalIneq { var: var.clone() },
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    let degree = inequality_degree(input, &var)?;
    let kind = match degree {
        0 | 1 => ProblemKind::LinearIneq {
            var: Some(var.clone()),
        },
        2..=8 => ProblemKind::PolyIneq { var: var.clone() },
        _ => return Err(Unsupported::OutOfScope("inequality_degree_or_form: M2")),
    };
    Ok(Classification {
        problem: input.clone(),
        kind,
        target_vars: vec![var.clone()],
        target: Some(var),
    })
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
        target_vars: vec![target.clone()],
        target: Some(target.clone()),
    })
}

fn classify_parametric_inequality(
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

fn check_relation(input: &Expr) -> Result<(), Unsupported> {
    match input {
        Expr::Rel(_, _, _) => Ok(()),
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
            target_vars: Vec::new(),
            target: None,
        });
    };
    if let Some(kind) = transcendental_kind(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind,
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    if contains_radical(input, &var) {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RadicalEq { var: var.clone() },
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    if is_rational_equation(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalEq { var: var.clone() },
            target_vars: vec![var.clone()],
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
        target_vars: vec![var.clone()],
        target: Some(var),
    })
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
            target_vars: present.iter().cloned().collect(),
            target: present,
        });
    }
    let Some(var) = present else {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::Arithmetic,
            target_vars: Vec::new(),
            target: None,
        });
    };
    if is_rational(input, &var)? {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalExpr { var: var.clone() },
            target_vars: vec![var.clone()],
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
        target_vars: vec![var.clone()],
        target: Some(var),
    })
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
