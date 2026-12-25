//! Literal formulas with exact constants, denominators and a single square root.

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::m2_literal_expr::{map_answer, map_condition, map_constraint, replace_constants};
use super::m2_literal_rational::rational_parts;
use super::parametric::{linear_branches, quadratic_branches};
use super::parametric_helpers::finish;

struct Prepared {
    residual: Expr,
    constants: BTreeMap<SymbolId, MathConst>,
    guards: Vec<Constraint>,
    rhs_nonneg: Option<Expr>,
}

struct IsolatedSqrt {
    residual: Expr,
    guards: Vec<Constraint>,
    rhs_nonneg: Option<Expr>,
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
        .map(|prepared| {
            prepared
                .guards
                .iter()
                .map(|constraint| map_constraint(constraint, &prepared.constants))
                .collect()
        })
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
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    if let Some(square) = super::m2_literal_square::parts(current, var) {
        return square.solve(problem, var).map(Some);
    }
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
    let (branches, guards) = build_branches(&prepared, var, degree, &a, &b, &c)?;
    let Some(branches) =
        super::m2_literal_poles::split_target_pole_branches(branches, var, &guards)?
    else {
        return Ok(None);
    };
    let finished = finish(var, branches, problem, &guards)?;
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

fn build_branches(
    prepared: &Prepared,
    var: &SymbolId,
    degree: u32,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> Result<(Vec<super::parametric_helpers::Branch>, Vec<Constraint>), Unsupported> {
    let (mut base, extra_branches) = rhs_nonneg_split(prepared.rhs_nonneg.as_ref())?;
    for guard in &prepared.guards {
        if let Constraint::NonZero(expr) = guard
            && !expr.free_symbols().is_empty()
            && expr.free_symbols().iter().all(|s| s != var)
            && let Ok(g) = crate::canon::interval::canonical_guard(
                crate::ast::RelOp::Neq,
                expr.clone(),
                Expr::int(0),
            )
            && !base.contains(&g)
        {
            base.push(g);
        }
    }
    let mut branches = if degree == 1 {
        linear_branches(a, c, &base)?
    } else {
        quadratic_branches(a, b, c, &base)?
    };
    branches.extend(extra_branches);
    for branch in &mut branches {
        branch.answer = map_answer(&branch.answer, &prepared.constants);
        branch.condition = map_condition(&branch.condition, &prepared.constants);
    }
    let guards = prepared
        .guards
        .iter()
        .map(|constraint| map_constraint(constraint, &prepared.constants))
        .collect::<Vec<_>>();
    Ok((branches, guards))
}

fn rhs_nonneg_split(
    rhs_nonneg: Option<&Expr>,
) -> Result<
    (
        Vec<crate::ast::Guard>,
        Vec<super::parametric_helpers::Branch>,
    ),
    Unsupported,
> {
    let Some(other) = rhs_nonneg else {
        return Ok((Vec::new(), Vec::new()));
    };
    let ge = crate::canon::interval::canonical_guard(
        crate::ast::RelOp::Ge,
        other.clone(),
        Expr::int(0),
    )?;
    let lt = crate::canon::interval::canonical_guard(
        crate::ast::RelOp::Lt,
        other.clone(),
        Expr::int(0),
    )?;
    let no_sol = super::parametric_helpers::Branch {
        condition: crate::ast::Condition::from_guards([lt]),
        answer: crate::ast::Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        },
        obligation: crate::ast::Obligation::NoSolutionProof,
    };
    Ok((vec![ge], vec![no_sol]))
}

fn prepare(problem: &Expr, var: &SymbolId) -> Result<Option<Prepared>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let Some(mut isolated) = isolate_sqrt(&residual, var)? else {
        return Ok(None);
    };
    let mut constants = BTreeMap::new();
    let residual = replace_constants(&isolated.residual, &mut constants);
    let rhs_nonneg = isolated
        .rhs_nonneg
        .map(|expr| replace_constants(&expr, &mut constants));
    let mut mapped_guards = isolated
        .guards
        .drain(..)
        .map(|constraint| map_constraint(&constraint, &constants))
        .collect::<Vec<_>>();
    let Some((mut numer, mut denom, denominator_guards)) = rational_parts(&residual)? else {
        return Ok(None);
    };
    if denom != MultiPoly::one()
        && !numer.is_zero()
        && let Ok((_, np)) = numer.primitive_canonical()
        && let Ok((_, dp)) = denom.primitive_canonical()
        && let Ok(g) = crate::poly::mgcd::poly_gcd_pair(&np, &dp)
        && !g.is_zero()
        && g.as_constant().is_none()
        && let Ok(Some(nq)) = numer.exact_div_by(&g)
        && let Ok(Some(dq)) = denom.exact_div_by(&g)
    {
        numer = nq;
        denom = dq;
    }
    mapped_guards.extend(
        denominator_guards
            .iter()
            .map(|constraint| map_constraint(constraint, &constants)),
    );
    if denom != MultiPoly::one() && denominator_guards.is_empty() {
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
        rhs_nonneg,
    }))
}

fn isolate_sqrt(residual: &Expr, var: &SymbolId) -> Result<Option<IsolatedSqrt>, Unsupported> {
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
        return Ok(Some(IsolatedSqrt {
            residual: residual.clone(),
            guards: Vec::new(),
            rhs_nonneg: None,
        }));
    };
    let rest = match others.len() {
        0 => Expr::int(0),
        1 => others.remove(0),
        _ => Expr::add(others),
    };
    let other = if sign == 1 {
        Expr::mul(vec![Expr::int(-1), rest])
    } else {
        rest
    };
    if other.free_symbols().contains(var) {
        return Ok(None);
    }
    let other_canon = crate::canon::canon(&other)?;
    let rhs_nonneg = if other_canon.free_symbols().is_empty() {
        let Some(val) = super::steps_m1_arith::numeric(&other_canon) else {
            return Ok(None);
        };
        if val.is_negative() {
            return Ok(None);
        }
        None
    } else {
        Some(other_canon.clone())
    };
    let squared = Expr::add(vec![
        radicand.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::pow(other_canon, Expr::int(2))]),
    ]);
    Ok(Some(IsolatedSqrt {
        residual: squared,
        guards: vec![Constraint::non_negative(radicand)],
        rhs_nonneg,
    }))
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
