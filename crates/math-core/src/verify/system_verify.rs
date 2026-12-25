//! Independent verification of linear systems.
//!
//! Extracts coefficients with `MultiPoly`, runs an exact rational RREF and
//! checks claimed assignments by exact rational-function substitution.
#[rustfmt::skip]
mod dense {
use std::collections::{BTreeMap, BTreeSet};
use crate::ast::{Answer, Completeness, Constraint, Domain, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use super::super::obligations::VerificationContext;
use super::super::sym_surd::{self, Sign, SymQuadSurd};
type Assignments = BTreeMap<SymbolId, Expr>;
#[derive(Clone, Debug)]
struct System {
    vars: Vec<SymbolId>,
    rows: Vec<(Vec<MultiPoly>, MultiPoly)>,
    symbolic: bool,
}
#[derive(Clone, Debug)]
struct Rref {
    matrix: Vec<Vec<Rat>>,
    pivots: Vec<usize>,
    inconsistent: bool,
}
/// Verifies a `SystemSubstitution` step.
pub(crate) fn check_system_substitution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    if matches!(step.before, Expr::Matrix(_)) {
        let Some(Answer::SystemSolution { assignments, completeness: Completeness::Complete, .. }) = ctx.answer else {
            return Some(VerifyFailure::SystemRankMismatch);
        };
        let values = assignments.iter().map(|(var, value)| {
            Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), value.clone())
        }).collect();
        if step.after != Expr::system(values) {
            return Some(VerifyFailure::SystemRankMismatch);
        }
    }
    check_system_answer(ctx)
}
/// Verifies an `Answer::SystemSolution` against the untouched problem.
pub(crate) fn check_system_answer(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    if super::super::system_verify_complex::field(ctx) {
        return super::super::system_verify_complex::check_complex_system_answer(ctx).err();
    }
    if super::super::system_verify_trig::contains_trig(ctx.original_problem) {
        return super::super::system_verify_trig::check(ctx).is_none().then_some(VerifyFailure::SystemRankMismatch);
    }
    answer_inner(ctx).err()
}
fn answer_inner(ctx: &VerificationContext<'_>) -> Result<(), VerifyFailure> {
    let Some(Answer::SystemSolution { assignments, free_vars, completeness }) = ctx.answer else {
        return Err(VerifyFailure::SystemRankMismatch);
    };
    let vars = sorted(ctx.target_vars);
    let system = extract(ctx.original_problem, &vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    check_partition_keys(assignments, free_vars, &vars)?;
    check_residuals(&system, assignments,ctx.active_domain)?;
    if *completeness != Completeness::Complete {
        return Ok(());
    }
    if system.symbolic {
        symbolic_rank(ctx.active_domain, &system, free_vars)
    } else {
        numeric_rank(&system, assignments, free_vars)
    }
}
/// Verifies a row-equivalence step between two numeric systems.
pub(crate) fn check_system_equiv_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    if super::super::system_verify_complex::field(ctx) {
        return super::super::system_verify_complex::check_complex_system_equiv(ctx, step).err();
    }
    equiv_inner(ctx, step).err()
}
fn equiv_inner(ctx: &VerificationContext<'_>, step: &Step) -> Result<(), VerifyFailure> {
    let vars = sorted(ctx.target_vars);
    let before = extract(&step.before, &vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    let after = extract(&step.after, &vars).ok_or(VerifyFailure::SystemRankMismatch)?;
    if before.symbolic || after.symbolic {
        return (before.rows == after.rows)
            .then_some(())
            .ok_or(VerifyFailure::SystemRankMismatch);
    }
    let (left_a, left_b) = numeric_parts(&before).ok_or(VerifyFailure::SystemRankMismatch)?;
    let (right_a, right_b) = numeric_parts(&after).ok_or(VerifyFailure::SystemRankMismatch)?;
    let left = rref_rat(&left_a, &left_b).ok_or(VerifyFailure::SystemRankMismatch)?;
    let right = rref_rat(&right_a, &right_b).ok_or(VerifyFailure::SystemRankMismatch)?;
    (left.matrix == right.matrix && left.inconsistent == right.inconsistent)
        .then_some(())
        .ok_or(VerifyFailure::SystemRankMismatch)
}
/// Proves that a numeric system is inconsistent (`rank A < rank [A|b]`).
pub(crate) fn check_system_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    if super::super::system_verify_complex::field(ctx) {
        return super::super::system_verify_complex::check_complex_system_no_solution(ctx).err();
    }
    no_solution_inner(ctx).err()
}
fn no_solution_inner(ctx: &VerificationContext<'_>) -> Result<(), VerifyFailure> {
    let vars = sorted(ctx.target_vars);
    let system = extract(ctx.original_problem, &vars).ok_or(VerifyFailure::NoSolutionUnproved)?;
    if system.symbolic {
        if system.rows.iter().any(|(row,rhs)|row.iter().all(MultiPoly::is_zero) && symbolic_nonzero(ctx.active_domain,rhs,0))
            || super::super::system_verify_param::symbolic_inconsistent_const_matrix(ctx.active_domain, &system.rows, symbolic_nonzero)
        {
            return Ok(());
        }
        return Err(VerifyFailure::NoSolutionUnproved);
    }
    let (a, b) = numeric_parts(&system).ok_or(VerifyFailure::NoSolutionUnproved)?;
    let rref = rref_rat(&a, &b).ok_or(VerifyFailure::NoSolutionUnproved)?;
    rref.inconsistent.then_some(()).ok_or(VerifyFailure::NoSolutionUnproved)
}
fn check_partition_keys(
    assignments: &Assignments,
    free_vars: &[SymbolId],
    vars: &[SymbolId],
) -> Result<(), VerifyFailure> {
    let assigned = assignments.keys().cloned().collect::<BTreeSet<_>>();
    let free = free_vars.iter().cloned().collect::<BTreeSet<_>>();
    let expected = vars.iter().cloned().collect::<BTreeSet<_>>();
    let union = assigned.union(&free).cloned().collect::<BTreeSet<_>>();
    (assigned.is_disjoint(&free)
        && union == expected
        && free_vars.windows(2).all(|pair| pair[0] < pair[1]))
    .then_some(())
    .ok_or(VerifyFailure::SystemRankMismatch)
}
fn check_residuals(system: &System, assignments: &Assignments, domain:&Domain) -> Result<(), VerifyFailure> {
    let mut values = Vec::with_capacity(system.vars.len());
    for var in &system.vars {
        let value = match assignments.get(var) {
            Some(expr) => {
                if expr.free_symbols().iter().any(|v|assignments.contains_key(v)){return Err(VerifyFailure::SystemRankMismatch)}
                let value=sym_surd::sym_expr(expr).ok_or(VerifyFailure::SystemRankMismatch)?;
                if !symbolic_nonzero(domain,value.den(),0){return Err(VerifyFailure::SystemRankMismatch)}
                value
            }
            None => SymQuadSurd::from_poly(MultiPoly::var(var.clone())),
        };
        values.push(value);
    }
    for (index, (coeffs, rhs)) in system.rows.iter().enumerate() {
        let mut residual = SymQuadSurd::from_poly(rhs.clone())
            .checked_neg()
            .map_err(|_| residual_error(index))?;
        for (coeff, value) in coeffs.iter().zip(&values) {
            let term = SymQuadSurd::from_poly(coeff.clone())
                .checked_mul(value)
                .map_err(|_| residual_error(index))?;
            residual = residual.checked_add(&term).map_err(|_| residual_error(index))?;
        }
        if !residual.is_zero_mod(&sym_surd::zero_constraints(domain)).unwrap_or(false) {
            return Err(residual_error(index));
        }
    }
    Ok(())
}
fn residual_error(index: usize) -> VerifyFailure {
    VerifyFailure::SystemResidualNonZero { equation_index: index }
}
fn numeric_rank(
    system: &System,
    assignments: &Assignments,
    free_vars: &[SymbolId],
) -> Result<(), VerifyFailure> {
    let (a, b) = numeric_parts(system).ok_or(VerifyFailure::SystemRankMismatch)?;
    let rref = rref_rat(&a, &b).ok_or(VerifyFailure::SystemRankMismatch)?;
    if rref.inconsistent {
        return Err(VerifyFailure::SystemRankMismatch);
    }
    let canonical = canonical_free(system, &rref);
    (canonical == free_vars && assignments.len() == rref.pivots.len())
        .then_some(())
        .ok_or(VerifyFailure::SystemRankMismatch)
}
fn canonical_free(system: &System, rref: &Rref) -> Vec<SymbolId> {
    system
        .vars
        .iter()
        .enumerate()
        .filter(|(index, _)| !rref.pivots.contains(index))
        .map(|(_, var)| var.clone())
        .collect()
}
fn symbolic_rank(
    domain: &Domain,
    system: &System,
    free_vars: &[SymbolId],
) -> Result<(), VerifyFailure> {
    // The verified graph over all free variables provides the matching upper bound on rank.
    if system.vars.len()==free_vars.len()+1 {
        let pivot=system.vars.iter().position(|v|!free_vars.contains(v)).ok_or(VerifyFailure::SystemRankMismatch)?;
        return system.rows.iter().any(|(row,_)|symbolic_nonzero(domain,&row[pivot],0)).then_some(()).ok_or(VerifyFailure::SystemRankMismatch)
    }
    if !free_vars.is_empty() {
        let pivot_cols: Vec<usize> = system.vars.iter().enumerate()
            .filter(|(_, v)| !free_vars.contains(v))
            .map(|(i, _)| i)
            .collect();
        return super::super::system_verify_param::symbolic_rank_general(
            domain, &system.rows, &pivot_cols, symbolic_nonzero, determinant,
        ).then_some(()).ok_or(VerifyFailure::SystemRankMismatch);
    }
    if system.rows.len() != system.vars.len() || system.vars.len() > 4 {
        return Err(VerifyFailure::SystemRankMismatch);
    }
    let matrix = system.rows.iter().map(|(coeffs, _)| coeffs.clone()).collect::<Vec<_>>();
    let determinant = determinant(&matrix).ok_or(VerifyFailure::SystemRankMismatch)?;
    symbolic_nonzero(domain, &determinant, 0)
        .then_some(())
        .ok_or(VerifyFailure::SystemRankMismatch)
}
fn symbolic_nonzero(domain: &Domain, poly: &MultiPoly, depth: usize) -> bool {
    if matches!(sym_surd::sign_of(domain, poly), Some(Sign::Positive | Sign::Negative | Sign::NonZero)) {
        return true;
    }
    if super::super::sturm::poly_has_no_real_roots(poly) {
        return true;
    }
    if depth > 8 {
        return false;
    }
    domain.constraints.iter().any(|constraint| {
        let Constraint::NonZero(expr) = constraint else { return false };
        let Some(known) = MultiPoly::from_expr(expr).ok().flatten() else { return false };
        if known == *poly
            || matches!(known.exact_div_by(poly), Ok(Some(q)) if !q.is_zero())
        {
            return true;
        }
        matches!(poly.exact_div_by(&known), Ok(Some(quotient))
            if !quotient.is_zero() && quotient != *poly && symbolic_nonzero(domain, &quotient, depth + 1))
    })
}
fn determinant(matrix: &[Vec<MultiPoly>]) -> Option<MultiPoly> {
    let size = matrix.len();
    if size == 0 {
        return Some(MultiPoly::one());
    }
    if matrix.iter().any(|row| row.len() != size) {
        return None;
    }
    let mut total = MultiPoly::zero();
    for column in 0..size {
        let entry = matrix.first()?.get(column)?.clone();
        let minor = matrix[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(index, _)| *index != column)
                    .map(|(_, value)| value.clone())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let sign = if column.is_multiple_of(2) { 1 } else { -1 };
        let scale = MultiPoly::constant(Rat::from_i64(sign));
        let term = entry.checked_mul(&determinant(&minor)?).ok()?.checked_mul(&scale).ok()?;
        total = total.checked_add(&term).ok()?;
    }
    Some(total)
}
fn extract(problem: &Expr, vars: &[SymbolId]) -> Option<System> {
    let owned_chain: Vec<Expr>;
    let equations: &[Expr] = match problem {
        Expr::System(eqs) => eqs.as_slice(),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "chain_eq" && args.len() >= 3 => {
            owned_chain = args
                .windows(2)
                .map(|w| Expr::rel(RelOp::Eq, w[0].clone(), w[1].clone()))
                .collect();
            owned_chain.as_slice()
        }
        _ => return None,
    };
    if !(2..=12).contains(&equations.len()) || vars.is_empty() || vars.len() > 12 {
        return None;
    }
    let rows = equations
        .iter()
        .map(|equation| equation_row(equation, vars))
        .collect::<Option<Vec<_>>>()?;
    let symbolic = rows.iter().any(|(coeffs, rhs)| {
        coeffs.iter().chain(std::iter::once(rhs)).any(|poly| {
            poly.terms().keys().any(|monomial| monomial.keys().any(|var| !vars.contains(var)))
        })
    });
    Some(System { vars: vars.to_vec(), rows, symbolic })
}
fn equation_row(equation: &Expr, vars: &[SymbolId]) -> Option<(Vec<MultiPoly>, MultiPoly)> {
    let Expr::Rel(RelOp::Eq, left, right) = equation else { return None };
    let diff = desugar_mixed(&Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]));
    let poly = if let Some(p) = MultiPoly::from_expr(&diff).ok().flatten() {
        p
    } else if let Some((num, den)) = crate::poly::rational::extract_multivar_rational(&diff).ok().flatten()
        && den.terms().keys().all(|m| m.keys().all(|v| !vars.contains(v)))
    {
        num
    } else {
        return surd_equation_row(&diff, vars);
    };
    let mut coeffs = vec![MultiPoly::zero(); vars.len()];
    let mut constant = MultiPoly::zero();
    for (monomial, coefficient) in poly.terms() {
        let mut selected = None;
        for (var, exponent) in monomial {
            if let Some(index) = vars.iter().position(|candidate| candidate == var)
                && (*exponent != 1 || selected.replace(index).is_some())
            {
                return None;
            }
        }
        let mut reduced = monomial.clone();
        if let Some(index) = selected {
            reduced.remove(&vars[index]);
            let term = sym_surd::monomial_term(&reduced, coefficient)?;
            coeffs[index] = coeffs[index].checked_add(&term).ok()?;
        } else {
            let term = sym_surd::monomial_term(&reduced, coefficient)?;
            constant = constant.checked_add(&term).ok()?;
        }
    }
    Some((coeffs, constant.checked_neg().ok()?))
}
fn desugar_mixed(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(crate::ast::FuncKind::Mixed, args) if args.len() == 3 => {
            if let (Expr::Int(w), Expr::Int(n), Expr::Int(d)) = (&args[0], &args[1], &args[2])
                && d.is_positive()
                && !w.is_negative()
                && !n.is_negative()
                && let Ok(wn) = w.checked_mul(d)
                && let Ok(num) = wn.checked_add(n)
                && let Ok(r) = Rat::new(num, d.clone())
            {
                return Expr::Rat(r);
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(desugar_mixed).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(desugar_mixed).collect()),
        Expr::Pow(b, e) => Expr::pow(desugar_mixed(b), desugar_mixed(e)),
        _ => expr.clone(),
    }
}
/// Factors out a common nonzero constant `QuadSurd` from a numeric linear row.
fn surd_equation_row(diff: &Expr, vars: &[SymbolId]) -> Option<(Vec<MultiPoly>, MultiPoly)> {
    let poly = super::super::eval::polynomial(diff).ok().flatten()?;
    let zero = super::super::eval::zero_surd();
    let mut surds = vec![zero; vars.len() + 1];
    for (monomial, coeff) in &poly {
        let mut selected = None;
        for (var, exponent) in monomial {
            let index = vars.iter().position(|candidate| candidate == var)?;
            if *exponent != 1 || selected.replace(index).is_some() {
                return None;
            }
        }
        let slot = selected.unwrap_or(vars.len());
        surds[slot] = surds[slot].checked_add(coeff).ok()?;
    }
    let scale = surds.iter().find(|value| !value.is_zero())?.clone();
    let mut coeffs = Vec::with_capacity(vars.len());
    for value in &surds[..vars.len()] {
        let ratio = value.checked_div(&scale).ok()?;
        if !ratio.b().is_zero() {
            return None;
        }
        coeffs.push(MultiPoly::constant(ratio.a().clone()));
    }
    let rhs_ratio = surds[vars.len()].checked_div(&scale).ok()?;
    if !rhs_ratio.b().is_zero() {
        return None;
    }
    Some((coeffs, MultiPoly::constant(rhs_ratio.a().neg_val())))
}
fn numeric_parts(system: &System) -> Option<(Vec<Vec<Rat>>, Vec<Rat>)> {
    let mut a = Vec::with_capacity(system.rows.len());
    let mut b = Vec::with_capacity(system.rows.len());
    for (coeffs, rhs) in &system.rows {
        let mut row = Vec::with_capacity(coeffs.len());
        for coeff in coeffs {
            row.push(constant_value(coeff)?);
        }
        a.push(row);
        b.push(constant_value(rhs)?);
    }
    Some((a, b))
}
fn constant_value(poly: &MultiPoly) -> Option<Rat> {
    if poly.is_zero() { Some(Rat::zero()) } else { poly.as_constant().cloned() }
}
fn rref_rat(a: &[Vec<Rat>], b: &[Rat]) -> Option<Rref> {
    let columns = a.first().map_or(0, Vec::len);
    if a.len() != b.len() || a.iter().any(|row| row.len() != columns) {
        return None;
    }
    let mut matrix = a
        .iter()
        .zip(b)
        .map(|(row, rhs)| {
            let mut extended = row.clone();
            extended.push(rhs.clone());
            extended
        })
        .collect::<Vec<_>>();
    let mut pivots = Vec::new();
    let mut rank = 0;
    for column in 0..columns {
        let Some(pivot) = (rank..matrix.len()).find(|row| !matrix[*row][column].is_zero()) else {
            continue;
        };
        matrix.swap(rank, pivot);
        let divisor = matrix[rank][column].clone();
        for value in matrix[rank].iter_mut().skip(column) {
            *value = value.checked_div(&divisor).ok()?;
        }
        for row in 0..matrix.len() {
            if row == rank || matrix[row][column].is_zero() {
                continue;
            }
            let factor = matrix[row][column].clone();
            for index in column..=columns {
                let term = factor.checked_mul(&matrix[rank][index]).ok()?;
                matrix[row][index] = matrix[row][index].checked_sub(&term).ok()?;
            }
        }
        pivots.push(column);
        rank += 1;
    }
    let inconsistent = matrix
        .iter()
        .any(|row| row[..columns].iter().all(Rat::is_zero) && !row[columns].is_zero());
    Some(Rref { matrix, pivots, inconsistent })
}
fn sorted(vars: &[SymbolId]) -> Vec<SymbolId> {
    let mut sorted = vars.to_vec();
    sorted.sort();
    sorted
}
}
pub(crate) use dense::*;
