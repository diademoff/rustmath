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
    if contains_powers_logs(input)
        || (has_symbolic_power_exp(input)
            && !has_symbolic_root_deg(input)
            && !has_ellipsis_artifact(input))
    {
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
    if let Expr::Func(FuncKind::Mod, args) = input
        && let [_, divisor] = args.as_slice()
        && matches!(divisor, Expr::Int(value) if value.is_zero())
    {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    if let Expr::Func(FuncKind::PrimeFactor, args) = input
        && let [argument] = args.as_slice()
        && let Some(value) = super::steps_m1_arith::numeric(argument)
        && value.is_integer()
        && value.numer().is_zero()
    {
        return Err(Unsupported::OutOfScope("prime_factor_domain"));
    }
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
    let kind = symbolic_expr_kind(input, &var)?;
    Ok(Classification {
        problem: input.clone(),
        kind,
        target_vars: vec![var.clone()],
        target: Some(var),
    })
}

fn symbolic_expr_kind(input: &Expr, var: &SymbolId) -> Result<ProblemKind, Unsupported> {
    if matches!(input, Expr::Func(FuncKind::PolyDiv, args) if args.len() == 2) {
        return Ok(ProblemKind::RationalExpr { var: var.clone() });
    }
    let rational = match is_rational(input, var) {
        Ok(value) => value,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded"))
            if multivar_rat::is_pure_algebraic_expr(input) =>
        {
            multivar_rat::has_symbolic_denom(input)
        }
        Err(err) => return Err(err),
    };
    if rational {
        return Ok(ProblemKind::RationalExpr { var: var.clone() });
    }
    match expression_degree(input, var) {
        Ok(Some(deg)) if deg >= 2 => Ok(ProblemKind::PolynomialExpr { var: var.clone() }),
        Ok(_)
            if multivar_rat::is_pure_algebraic_expr(input)
                && multivar_rat::needs_algebraic_expand(input) =>
        {
            Ok(ProblemKind::PolynomialExpr { var: var.clone() })
        }
        Ok(_) => Ok(ProblemKind::Arithmetic),
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded"))
            if multivar_rat::is_pure_algebraic_expr(input) =>
        {
            Ok(ProblemKind::PolynomialExpr { var: var.clone() })
        }
        Err(err) => Err(err),
    }
}

fn has_symbolic_power_exp(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(_, exp) if !exp.free_symbols().is_empty() => true,
        other => other.any_child(has_symbolic_power_exp),
    }
}

fn has_symbolic_root_deg(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Root, args)
            if args
                .first()
                .is_some_and(|deg| !deg.free_symbols().is_empty()) =>
        {
            true
        }
        other => other.any_child(has_symbolic_root_deg),
    }
}

fn has_ellipsis_artifact(expr: &Expr) -> bool {
    let syms = expr.free_symbols();
    let has = |name: &str| syms.iter().any(|s| s.as_str() == name);
    (has("c") && has("d") && has("o") && has("t") && has("s"))
        || (has("l") && has("d") && has("o") && has("t") && has("s"))
}
