//! Variable-axis hygiene: detects a leaked default `x` when a family runs on another variable.
//!
//! Uses its own exhaustive walk instead of `Expr::free_symbols()`, which drops variables
//! bound by limits, definite integrals and evaluation bars.

use math_core::ast::{Answer, Constraint, Domain, Endpoint, Expr, Solution, Step, SymbolId};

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
        _ => false,
    }
}

fn domain_has_x(domain: &Domain) -> bool {
    domain.constraints.iter().any(|c| match c {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => expr_has_x(e),
        _ => false,
    })
}

fn steps_have_x(steps: &[Step]) -> bool {
    steps
        .iter()
        .any(|s| expr_has_x(&s.before) || expr_has_x(&s.after) || s.args.iter().any(expr_has_x))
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
        _ => false,
    }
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
