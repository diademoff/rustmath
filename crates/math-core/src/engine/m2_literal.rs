//! Literal formulas with exact constants, denominators and a single square root.

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::m2_literal_expr::{map_answer, map_condition, map_constraint, replace_constants};
use super::m2_literal_rational::rational_parts;
use super::m2_literal_roots::{definitely_nonzero, linear_branches, quadratic_branches};
use super::parametric_helpers::finish;

struct Prepared {
    residual: Expr,
    constants: BTreeMap<SymbolId, MathConst>,
    guards: Vec<Constraint>,
}

/// True when the literal-formula solver can handle `problem` for `var`.
pub(crate) fn supported(problem: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    Ok(prepare(problem, var)?.is_some())
}

/// Domain guards needed before the first normalization step.
pub(crate) fn guards(problem: &Expr, var: &SymbolId) -> Result<Vec<Constraint>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(Vec::new());
    };
    if MultiPoly::from_expr(&residual)?.is_some() {
        return Ok(Vec::new());
    }
    Ok(prepare(problem, var)?
        .map(|prepared| prepared.guards)
        .unwrap_or_default())
}

/// Rule entry point: handles only forms the plain polynomial path cannot read.
pub(crate) fn rule_solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    if MultiPoly::from_expr(&residual)?.is_some() {
        return Ok(None);
    }
    solve(current, problem, Some(var))
}

/// Solves a literal formula for one target symbol.
pub(crate) fn solve(
    _current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(prepared) = prepare(problem, var)? else {
        return Ok(None);
    };
    let Some(poly) = MultiPoly::from_expr(&prepared.residual)? else {
        return Ok(None);
    };
    let coefficients = poly.coeffs_in(var);
    let degree = coefficients.keys().next_back().copied().unwrap_or(0);
    if !(1..=2).contains(&degree) {
        return Ok(None);
    }
    let coefficient = |power: u32| {
        coefficients
            .get(&power)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
    };
    let a = coefficient(degree);
    let b = coefficient(1);
    let c = coefficient(0);
    let mut guards = prepared.guards.clone();
    if !definitely_nonzero(&a, &prepared.constants) {
        guards.push(Constraint::non_zero(a.to_expr()));
    }
    let mut branches = if degree == 1 {
        linear_branches(&a, &c)?
    } else {
        quadratic_branches(&a, &b, &c)?
    };
    for branch in &mut branches {
        branch.answer = map_answer(&branch.answer, &prepared.constants);
        branch.condition = map_condition(&branch.condition, &prepared.constants);
    }
    let guards = guards
        .iter()
        .map(|constraint| map_constraint(constraint, &prepared.constants))
        .collect();
    let finished = finish(var, branches, problem)?;
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: finished.after,
            obligation: finished.obligation,
            args: Vec::new(),
            kind: finished.kind,
            rule: None,
            detail: finished.detail,
            substeps: Vec::new(),
        },
        answer: Some(finished.answer),
        guards,
        extra_steps: Vec::new(),
    }))
}

fn prepare(problem: &Expr, var: &SymbolId) -> Result<Option<Prepared>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let Some((residual, mut guards)) = isolate_sqrt(&residual, var)? else {
        return Ok(None);
    };
    let mut constants = BTreeMap::new();
    let residual = replace_constants(&residual, &mut constants);
    let mut mapped_guards = guards
        .drain(..)
        .map(|constraint| map_constraint(&constraint, &constants))
        .collect::<Vec<_>>();
    let Some((numer, denom, denominator_guards)) = rational_parts(&residual)? else {
        return Ok(None);
    };
    mapped_guards.extend(
        denominator_guards
            .iter()
            .map(|constraint| map_constraint(constraint, &constants)),
    );
    if denom != MultiPoly::one() {
        mapped_guards.push(Constraint::non_zero(denom.to_expr()));
    }
    let degree = numer.degree_in(var);
    if !(1..=2).contains(&degree) {
        return Ok(None);
    }
    Ok(Some(Prepared {
        residual: numer.to_expr(),
        constants,
        guards: mapped_guards,
    }))
}

fn isolate_sqrt(
    residual: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Vec<Constraint>)>, Unsupported> {
    let terms = match residual {
        Expr::Add(items) => items.clone(),
        _ => vec![residual.clone()],
    };
    let mut found = None;
    let mut others = Vec::new();
    for term in terms {
        match sqrt_term(&term, var) {
            Some((radicand, sign)) => {
                if found.is_some() {
                    return Ok(None);
                }
                found = Some((radicand, sign));
            }
            None => others.push(term),
        }
    }
    let Some((radicand, sign)) = found else {
        return Ok(Some((residual.clone(), Vec::new())));
    };
    let rest = if others.is_empty() {
        Expr::int(0)
    } else if others.len() == 1 {
        others.remove(0)
    } else {
        Expr::add(others)
    };
    let other = if sign == 1 {
        Expr::mul(vec![Expr::int(-1), rest])
    } else {
        rest
    };
    let squared = Expr::add(vec![
        radicand.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::pow(other.clone(), Expr::int(2))]),
    ]);
    let guards = vec![
        Constraint::non_negative(other),
        Constraint::non_negative(radicand),
    ];
    Ok(Some((squared, guards)))
}

fn sqrt_term(term: &Expr, var: &SymbolId) -> Option<(Expr, i32)> {
    match term {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => args[0]
            .free_symbols()
            .contains(var)
            .then(|| (args[0].clone(), 1)),
        Expr::Mul(items) => {
            let mut sign = 1;
            let mut radicand = None;
            let mut factors = 0;
            for item in items {
                if matches!(item, Expr::Int(value) if *value == crate::num::Int::from_i64(-1)) {
                    sign = -1;
                } else if let Expr::Func(FuncKind::Sqrt, args) = item
                    && args.len() == 1
                    && args[0].free_symbols().contains(var)
                    && radicand.is_none()
                {
                    radicand = Some(args[0].clone());
                    factors += 1;
                } else {
                    return None;
                }
            }
            (factors == 1)
                .then(|| radicand.map(|rad| (rad, sign)))
                .flatten()
        }
        _ => None,
    }
}
