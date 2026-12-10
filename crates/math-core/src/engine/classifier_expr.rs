//! Expression-family classification for the M1/M2 solver.

use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};

use super::classifier::{Classification, ProblemKind};
use super::classify_helpers::{contains_powers_logs, expression_degree, is_rational};
use super::multivar_rat;

/// Classifies a bare multi-variable algebraic, rational, or powers/logs expression.
pub(super) fn classify_multivar_expression(
    input: &Expr,
    symbols: &BTreeSet<SymbolId>,
) -> Result<Option<Classification>, Unsupported> {
    let Some(first) = symbols.iter().next().cloned() else {
        return Ok(None);
    };
    let all_vars: Vec<SymbolId> = symbols.iter().cloned().collect();
    if contains_powers_logs(input) {
        return Ok(Some(Classification {
            problem: input.clone(),
            kind: ProblemKind::PowersLogsExpr,
            target_vars: all_vars,
            target: Some(first),
        }));
    }
    if multivar_rat::is_pure_algebraic_expr(input) {
        let kind = if multivar_rat::has_symbolic_denom(input) {
            ProblemKind::RationalExpr { var: first.clone() }
        } else {
            ProblemKind::PolynomialExpr { var: first.clone() }
        };
        return Ok(Some(Classification {
            problem: input.clone(),
            kind,
            target_vars: all_vars,
            target: Some(first),
        }));
    }
    Ok(None)
}

pub(super) fn classify_expression(
    input: &Expr,
    target: Option<SymbolId>,
) -> Result<Classification, Unsupported> {
    if matches!(
        input,
        Expr::Func(
            FuncKind::Gcd | FuncKind::Lcm | FuncKind::Mod | FuncKind::PrimeFactor,
            _
        )
    ) && !input.free_symbols().is_empty()
    {
        return Err(Unsupported::OutOfScope("number_theory_requires_integers"));
    }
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
    if matches!(input, Expr::Func(FuncKind::PolyDiv, args) if args.len() == 2) {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalExpr { var: var.clone() },
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    let rational = match is_rational(input, &var) {
        Ok(value) => value,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded"))
            if multivar_rat::is_pure_algebraic_expr(input) =>
        {
            multivar_rat::has_symbolic_denom(input)
        }
        Err(err) => return Err(err),
    };
    if rational {
        return Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::RationalExpr { var: var.clone() },
            target_vars: vec![var.clone()],
            target: Some(var),
        });
    }
    let kind = match expression_degree(input, &var) {
        Ok(Some(2..=8)) => ProblemKind::PolynomialExpr { var: var.clone() },
        Ok(_)
            if multivar_rat::is_pure_algebraic_expr(input)
                && multivar_rat::needs_algebraic_expand(input) =>
        {
            ProblemKind::PolynomialExpr { var: var.clone() }
        }
        Ok(_) => ProblemKind::Arithmetic,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded"))
            if multivar_rat::is_pure_algebraic_expr(input) =>
        {
            ProblemKind::PolynomialExpr { var: var.clone() }
        }
        Err(err) => return Err(err),
    };
    Ok(Classification {
        problem: input.clone(),
        kind,
        target_vars: vec![var.clone()],
        target: Some(var),
    })
}
