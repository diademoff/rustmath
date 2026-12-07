//! Variable-axis hygiene: detects a leaked default `x` when a family runs on another variable.
//!
//! Uses its own exhaustive walk instead of `Expr::free_symbols()`, which drops variables
//! bound by limits, definite integrals and evaluation bars.

use math_core::ast::{
    Answer, CaseItem, Constraint, Domain, Endpoint, Expr, Solution, Step, StepDetail, SymbolId,
};

use crate::oracle_check::{MismatchCode, OracleMismatch, mismatch};
use crate::truth::BuiltCase;

/// True when `text` contains `x` as a standalone identifier token (`2x` counts).
#[must_use]
pub fn has_x_token(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.iter().enumerate().any(|(i, &b)| {
        let prev_ok = i == 0 || !matches!(bytes[i - 1], b'A'..=b'Z' | b'a'..=b'z' | b'_' | b'\\');
        let next_ok = bytes
            .get(i + 1)
            .is_none_or(|n| !(n.is_ascii_alphanumeric() || *n == b'_'));
        b == b'x' && prev_ok && next_ok
    })
}

fn leak_active(case: &BuiltCase) -> bool {
    case.var.is_some_and(|v| v != "x")
}

fn sym_x(sym: &SymbolId) -> bool {
    sym.as_str() == "x"
}

fn bound_x(var: Option<&SymbolId>) -> bool {
    var.is_some_and(sym_x)
}

/// True when `x` occurs anywhere in `expr`, including binder positions.
#[must_use]
pub fn expr_has_x(expr: &Expr) -> bool {
    match expr {
        Expr::Symbol(sym) => sym_x(sym),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => expr_has_x(a) || expr_has_x(b),
        Expr::Mul(items) | Expr::Add(items) | Expr::Func(_, items) | Expr::System(items) => {
            items.iter().any(expr_has_x)
        }
        Expr::Deriv { body, var, .. } => bound_x(var.as_ref()) || expr_has_x(body),
        Expr::Limit {
            body, var, point, ..
        } => bound_x(var.as_ref()) || expr_has_x(body) || expr_has_x(point),
        Expr::Integral { body, var, bounds } => {
            bound_x(var.as_ref())
                || expr_has_x(body)
                || bounds
                    .as_ref()
                    .is_some_and(|(lo, hi)| expr_has_x(lo) || expr_has_x(hi))
        }
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => bound_x(var.as_ref()) || [body, lower, upper].iter().any(|e| expr_has_x(e)),
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => sym_x(var) || [body, lower, upper].iter().any(|e| expr_has_x(e)),
        Expr::Matrix(rows) => rows.iter().flatten().any(expr_has_x),
        Expr::Det(inner) => expr_has_x(inner),
        Expr::FuncCall { name, args, .. } => sym_x(name) || args.iter().any(expr_has_x),
        _ => false,
    }
}

fn domain_has_x(domain: &Domain) -> bool {
    domain.constraints.iter().any(constraint_has_x)
}

fn constraint_has_x(constraint: &Constraint) -> bool {
    match constraint {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => expr_has_x(e),
        _ => false,
    }
}

fn steps_have_x(steps: &[Step]) -> bool {
    steps.iter().any(|step| {
        expr_has_x(&step.before)
            || expr_has_x(&step.after)
            || step.args.iter().any(expr_has_x)
            || detail_has_x(step.detail.as_ref())
            || steps_have_x(&step.substeps)
    })
}

fn detail_has_x(detail: Option<&StepDetail>) -> bool {
    match detail {
        Some(StepDetail::Calculations(lines)) => lines.iter().any(|line| {
            line.lhs.as_ref().is_some_and(expr_has_x)
                || line.var.as_ref().is_some_and(sym_x)
                || line.formula.as_ref().is_some_and(expr_has_x)
                || line.chain.iter().any(expr_has_x)
        }),
        Some(StepDetail::DomainGuards(items)) => items.iter().any(|item| {
            constraint_has_x(&item.constraint) || item.simplified.iter().any(expr_has_x)
        }),
        Some(StepDetail::SubProof(proof)) => subproof_has_x(proof),
        Some(StepDetail::CaseSplit { items, .. }) => case_items_have_x(items),
        Some(StepDetail::RootChecks(checks)) => checks.iter().any(|check| {
            expr_has_x(&check.candidate)
                || check.lhs_eval.as_ref().is_some_and(expr_has_x)
                || check.rhs_eval.as_ref().is_some_and(expr_has_x)
                || check.violated_guard.as_ref().is_some_and(constraint_has_x)
        }),
        Some(StepDetail::SignChart {
            var,
            points,
            intervals,
        }) => {
            sym_x(var)
                || points.iter().any(|point| expr_has_x(&point.value))
                || intervals.iter().any(|interval| {
                    endpoint_has_x(&interval.lower)
                        || endpoint_has_x(&interval.upper)
                        || interval.test_point.as_ref().is_some_and(expr_has_x)
                        || interval.test_value.as_ref().is_some_and(expr_has_x)
                })
        }
        _ => false,
    }
}

fn subproof_has_x(proof: &math_core::ast::SubProof) -> bool {
    expr_has_x(&proof.problem)
        || proof.target_vars.iter().any(sym_x)
        || domain_has_x(&proof.domain)
        || steps_have_x(&proof.steps)
        || answer_has_x(&proof.answer)
}

fn case_items_have_x(items: &[CaseItem]) -> bool {
    items.iter().any(|item| match item {
        CaseItem::Branch { guard, subproof } => {
            guard.as_ref().is_some_and(expr_has_x) || subproof_has_x(subproof)
        }
        CaseItem::Group { guard, children } => {
            expr_has_x(guard.lhs()) || case_items_have_x(children)
        }
        _ => false,
    })
}

fn endpoint_has_x(endpoint: &Endpoint) -> bool {
    matches!(endpoint, Endpoint::Finite(expr) if expr_has_x(expr))
}

fn answer_has_x(answer: &Answer) -> bool {
    match answer {
        Answer::Expr(e) => expr_has_x(e),
        Answer::RootSet { roots, .. } => roots.iter().any(|r| expr_has_x(&r.expr)),
        Answer::Identity(domain) => domain_has_x(domain),
        Answer::IntervalSet { var, intervals } => {
            sym_x(var)
                || intervals.iter().any(|i| {
                    [i.lower().endpoint(), i.upper().endpoint()]
                        .iter()
                        .any(|ep| matches!(ep, Endpoint::Finite(e) if expr_has_x(e)))
                })
        }
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => {
            assignments.iter().any(|(k, v)| sym_x(k) || expr_has_x(v))
                || free_vars.iter().any(sym_x)
        }
        Answer::Conditional { branches } => branches.iter().any(|b| {
            b.condition.guards().iter().any(|g| expr_has_x(g.lhs()))
                || steps_have_x(&b.steps)
                || answer_has_x(&b.answer)
                || domain_has_x(&b.domain)
        }),
        Answer::Antiderivative {
            expr,
            var,
            constant,
        } => sym_x(var) || sym_x(constant) || expr_has_x(expr),
        Answer::Complex(form) => complex_has_x(form),
        Answer::Series(value) => series_has_x(value),
        Answer::Eigen(result) => eigen_has_x(result),
        Answer::Conic(props) => conic_has_x(props),
        Answer::FunctionAnalysis(analysis) => function_has_x(analysis),
        Answer::Ode(solution) => ode_has_x(solution),
        _ => false,
    }
}

fn complex_has_x(form: &math_core::ast::ComplexForm) -> bool {
    [
        &form.rectangular,
        &form.modulus,
        &form.argument,
        &form.polar,
        &form.exponential,
    ]
    .iter()
    .any(|expr| expr_has_x(expr))
}

fn series_has_x(value: &math_core::ast::SeriesConvergence) -> bool {
    value.radius.as_ref().is_some_and(expr_has_x)
        || value.sum.as_ref().is_some_and(expr_has_x)
        || value.interval.as_ref().is_some_and(|interval| {
            endpoint_has_x(interval.lower().endpoint())
                || endpoint_has_x(interval.upper().endpoint())
        })
}

fn eigen_has_x(result: &math_core::ast::EigenResult) -> bool {
    expr_has_x(&result.char_poly)
        || result.pairs.iter().any(|pair| {
            expr_has_x(&pair.eigenvalue) || pair.eigenvectors.iter().flatten().any(expr_has_x)
        })
}

fn conic_has_x(props: &math_core::ast::ConicProperties) -> bool {
    expr_has_x(&props.canonical_eq)
        || props
            .center
            .as_ref()
            .is_some_and(|(x, y)| expr_has_x(x) || expr_has_x(y))
        || props
            .rotation
            .as_ref()
            .is_some_and(|(x, y)| expr_has_x(x) || expr_has_x(y))
        || props
            .foci
            .iter()
            .chain(&props.vertices)
            .any(|(x, y)| expr_has_x(x) || expr_has_x(y))
        || props.eccentricity.as_ref().is_some_and(expr_has_x)
        || props
            .asymptotes
            .iter()
            .chain(&props.directrices)
            .any(expr_has_x)
}

fn function_has_x(analysis: &math_core::ast::FunctionAnalysis) -> bool {
    sym_x(&analysis.var)
        || domain_has_x(&analysis.domain)
        || analysis.x_intercepts.iter().any(expr_has_x)
        || analysis.y_intercept.as_ref().is_some_and(expr_has_x)
        || analysis
            .asymptotes
            .iter()
            .any(|asymptote| expr_has_x(&asymptote.expr))
        || analysis.critical_points.iter().any(expr_has_x)
        || analysis
            .extrema
            .iter()
            .any(|extremum| expr_has_x(&extremum.x) || expr_has_x(&extremum.y))
        || analysis.inflection_points.iter().any(expr_has_x)
}

fn ode_has_x(solution: &math_core::ast::OdeSolution) -> bool {
    sym_x(&solution.dependent_var)
        || sym_x(&solution.independent_var)
        || expr_has_x(&solution.relation)
        || solution.constants.iter().any(sym_x)
        || solution.singular_solutions.iter().any(expr_has_x)
        || solution.excluded_values.iter().any(expr_has_x)
}

/// Rejects a protocol that still contains an `x` token on a non-`x` variable axis.
pub(crate) fn check_protocol_leak(case: &BuiltCase) -> Result<(), OracleMismatch> {
    if leak_active(case) && has_x_token(&case.protocol) {
        return Err(mismatch(
            MismatchCode::VarLeak,
            format!("protocol {}", case.protocol),
        ));
    }
    Ok(())
}

/// Rejects any `x` in the problem, targets, steps, answers, domains or alternatives.
pub(crate) fn check_solution_leak(
    case: &BuiltCase,
    solution: &Solution,
) -> Result<(), OracleMismatch> {
    if !leak_active(case) {
        return Ok(());
    }
    let leaked = expr_has_x(&solution.problem)
        || solution.target_vars.iter().any(sym_x)
        || steps_have_x(&solution.steps)
        || answer_has_x(&solution.answer)
        || domain_has_x(&solution.domain)
        || solution.alternatives.iter().any(|a| {
            a.target_vars.iter().any(sym_x)
                || steps_have_x(&a.steps)
                || answer_has_x(&a.answer)
                || domain_has_x(&a.domain)
        });
    if leaked {
        return Err(mismatch(MismatchCode::VarLeak, "symbol x in solution"));
    }
    Ok(())
}
