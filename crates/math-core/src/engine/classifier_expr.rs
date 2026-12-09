//! Expression-family classification for the M1/M2 solver.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};

use super::classifier::{Classification, ProblemKind};
use super::classify_helpers::{contains_powers_logs, expression_degree, is_rational};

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
