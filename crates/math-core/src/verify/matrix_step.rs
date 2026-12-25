//! Independent exact verification of matrix row transformations.

#![forbid(unsafe_code)]

use crate::ast::{BaseSet, Confidence, Expr, MatrixStepKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::matrix_verify_core::{
    CheckResult, Matrix, identity, is_zero, matrix_equal_in, matrix_expr,
};
use super::obligations::VerificationContext;
use super::sym_surd::monomial_term;
use super::{eval, exact_eval};

/// Verifies one matrix step against `before` and `after`.
pub(super) fn check_matrix_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
    kind: MatrixStepKind,
) -> CheckResult<Confidence> {
    let ok = match kind {
        MatrixStepKind::AugmentIdentity => augment_identity(step, ctx.active_domain.base_set)?,
        MatrixStepKind::AugmentSystem => augment_system(ctx, step)?,
        MatrixStepKind::RowOp => row_op(ctx.active_domain, step)?,
        MatrixStepKind::ExtractSystem => extract_system(ctx, step)?,
    };
    if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::MatrixMismatch)
    }
}

fn augment_identity(step: &Step, base_set: BaseSet) -> CheckResult<bool> {
    let source = match &step.before {
        Expr::Pow(base, exp)
            if super::m4_support::rat_value(exp)
                .is_some_and(|v| v == crate::num::Rat::from_i64(-1)) =>
        {
            base.as_ref()
        }
        other => other,
    };
    let before = matrix_expr(source)?;
    let size = before.len();
    if before.iter().any(|row| row.len() != size) {
        return Ok(false);
    }
    let after = matrix_expr(&step.after)?;
    if after.len() != size || after.iter().any(|row| row.len() != 2 * size) {
        return Ok(false);
    }
    let left: Matrix = after.iter().map(|row| row[..size].to_vec()).collect();
    let right: Matrix = after.iter().map(|row| row[size..].to_vec()).collect();
    Ok(matrix_equal_in(&left, &before, base_set)
        && matrix_equal_in(&right, &identity(size), base_set))
}

fn augment_system(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    if ctx.target_vars.is_empty() {
        return Ok(false);
    }
    if super::system_verify_trig::contains_trig(&step.before) {
        return Ok(super::system_verify_trig::augment(ctx, step));
    }
    let Some(rows) = system_rows(&step.before, ctx.target_vars) else {
        return Ok(false);
    };
    let after = matrix_expr(&step.after)?;
    let width = ctx.target_vars.len() + 1;
    if after.len() != rows.len() || after.iter().any(|row| row.len() != width) {
        return Ok(false);
    }
    let matches = rows.iter().zip(&after).all(|((coeffs, rhs), cells)| {
        coeffs
            .iter()
            .zip(cells)
            .all(|(coeff, cell)| cell_matches(cell, coeff))
            && cell_matches(&cells[width - 1], rhs)
    });
    Ok(matches)
}

fn extract_system(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    if ctx.target_vars.is_empty() {
        return Ok(false);
    }
    let before = matrix_expr(&step.before)?;
    let width = ctx.target_vars.len() + 1;
    if before.iter().any(|row| row.len() != width) {
        return Ok(false);
    }
    let Some(equations) = equation_slice(&step.after) else {
        return Ok(false);
    };
    if equations.len() != before.len() {
        return Ok(false);
    }
    let matches = before.iter().zip(equations).all(|(row, equation)| {
        let Some(expected) = augmented_row_poly(row, ctx.target_vars) else {
            return false;
        };
        equation_poly(equation).is_some_and(|actual| actual == expected)
    });
    Ok(matches)
}

fn row_op(domain: &crate::ast::Domain, step: &Step) -> CheckResult<bool> {
    let before_expr = match &step.before {
        Expr::Rel(RelOp::Eq, lhs, rhs)
            if matches!(lhs.as_ref(), Expr::Symbol(_))
                && matches!(rhs.as_ref(), Expr::Matrix(_)) =>
        {
            rhs.as_ref()
        }
        other => other,
    };
    let before = matrix_expr(before_expr)?;
    let after = matrix_expr(&step.after)?;
    if before.len() != after.len() || before.first().map(Vec::len) != after.first().map(Vec::len) {
        return Ok(false);
    }
    if let (Some(left), Some(right)) = (rat_matrix(&before), rat_matrix(&after)) {
        let (Some(lr), Some(rr)) = (rref_rat(left), rref_rat(right)) else {
            return Ok(false);
        };
        return Ok(lr == rr);
    }
    if domain.base_set == BaseSet::Complex
        && let (Some(left), Some(right)) = (gauss_rat_matrix(&before), gauss_rat_matrix(&after))
    {
        let (Some(lr), Some(rr)) = (rref_gauss_rat(left), rref_gauss_rat(right)) else {
            return Ok(false);
        };
        return Ok(lr == rr);
    }
    let (Some(left), Some(right)) = (rref(&before, domain), rref(&after, domain)) else {
        return Ok(false);
    };
    let equal = left.len() == right.len()
        && left.iter().zip(&right).all(|(a, b)| {
            a.iter()
                .zip(b)
                .all(|(x, y)| eval::eval_diff_is_zero_in(x, y, domain.base_set))
        });
    Ok(equal)
}

type GaussRat = (Rat, Rat);

fn gauss_rat_matrix(matrix: &Matrix) -> Option<Vec<Vec<GaussRat>>> {
    matrix
        .iter()
        .map(|row| row.iter().map(gauss_rat_cell).collect())
        .collect()
}

fn gauss_rat_cell(expr: &Expr) -> Option<GaussRat> {
    let val = super::complex_verify_core::split(expr)?;
    if !val.re.b().is_zero() || !val.im.b().is_zero() {
        return None;
    }
    Some((val.re.a().clone(), val.im.a().clone()))
}

fn gauss_is_zero(z: &GaussRat) -> bool {
    z.0.is_zero() && z.1.is_zero()
}

fn gauss_mul(a: &GaussRat, b: &GaussRat) -> Option<GaussRat> {
    let re =
        a.0.checked_mul(&b.0)
            .ok()?
            .checked_sub(&a.1.checked_mul(&b.1).ok()?)
            .ok()?;
    let im =
        a.0.checked_mul(&b.1)
            .ok()?
            .checked_add(&a.1.checked_mul(&b.0).ok()?)
            .ok()?;
    Some((re, im))
}

fn gauss_sub(a: &GaussRat, b: &GaussRat) -> Option<GaussRat> {
    Some((a.0.checked_sub(&b.0).ok()?, a.1.checked_sub(&b.1).ok()?))
}

fn gauss_inv(z: &GaussRat) -> Option<GaussRat> {
    let norm =
        z.0.checked_mul(&z.0)
            .ok()?
            .checked_add(&z.1.checked_mul(&z.1).ok()?)
            .ok()?;
    if norm.is_zero() {
        return None;
    }
    let re = z.0.checked_div(&norm).ok()?;
    let neg_im = Rat::zero().checked_sub(&z.1).ok()?;
    let im = neg_im.checked_div(&norm).ok()?;
    Some((re, im))
}

/// Exact Gaussian-rational RREF over `Q(i)` for complex matrix row operations.
fn rref_gauss_rat(mut rows: Vec<Vec<GaussRat>>) -> Option<Vec<Vec<GaussRat>>> {
    let width = rows.first()?.len();
    if rows.iter().any(|row| row.len() != width) {
        return None;
    }
    let mut pivot = 0;
    for col in 0..width {
        if pivot >= rows.len() {
            break;
        }
        let Some(found) = (pivot..rows.len()).find(|&r| !gauss_is_zero(&rows[r][col])) else {
            continue;
        };
        rows.swap(pivot, found);
        let inv = gauss_inv(&rows[pivot][col])?;
        for cell in rows[pivot].iter_mut().skip(col) {
            *cell = gauss_mul(cell, &inv)?;
        }
        for r in 0..rows.len() {
            if r == pivot || gauss_is_zero(&rows[r][col]) {
                continue;
            }
            let factor = rows[r][col].clone();
            for c in col..width {
                let prod = gauss_mul(&factor, &rows[pivot][c])?;
                rows[r][c] = gauss_sub(&rows[r][c], &prod)?;
            }
        }
        pivot += 1;
    }
    Some(rows)
}

fn rat_matrix(matrix: &Matrix) -> Option<Vec<Vec<Rat>>> {
    matrix
        .iter()
        .map(|row| row.iter().map(exact_eval::constant_rational).collect())
        .collect()
}

/// Fast exact rational RREF avoiding symbolic AST blowup on 5x10 augmented matrices.
pub(super) fn rref_rat(mut rows: Vec<Vec<Rat>>) -> Option<Vec<Vec<Rat>>> {
    let width = rows.first()?.len();
    if rows.iter().any(|row| row.len() != width) {
        return None;
    }
    let mut pivot = 0;
    for col in 0..width {
        if pivot >= rows.len() {
            break;
        }
        let Some(found) = (pivot..rows.len()).find(|&r| !rows[r][col].is_zero()) else {
            continue;
        };
        rows.swap(pivot, found);
        let inv = Rat::one().checked_div(&rows[pivot][col]).ok()?;
        for cell in rows[pivot].iter_mut().skip(col) {
            *cell = cell.checked_mul(&inv).ok()?;
        }
        for r in 0..rows.len() {
            if r == pivot || rows[r][col].is_zero() {
                continue;
            }
            let factor = rows[r][col].clone();
            for c in col..width {
                let prod = factor.checked_mul(&rows[pivot][c]).ok()?;
                rows[r][c] = rows[r][c].checked_sub(&prod).ok()?;
            }
        }
        pivot += 1;
    }
    Some(rows)
}

/// Exact symbolic reduced row-echelon form requiring provably nonzero pivots under `domain`.
fn rref(matrix: &Matrix, domain: &crate::ast::Domain) -> Option<Matrix> {
    let width = matrix.first()?.len();
    if matrix.iter().any(|row| row.len() != width) {
        return None;
    }
    let mut rows = matrix.clone();
    let mut pivot = 0;
    for column in 0..width {
        if pivot >= rows.len() {
            break;
        }
        let found = (pivot..rows.len())
            .find(|row| super::matrix_verify_rank::proven_nonzero(&rows[*row][column], domain));
        let Some(found) = found else {
            // Fail closed if any entry in this column is neither provably zero nor provably nonzero.
            if (pivot..rows.len()).any(|row| !is_zero(&rows[row][column])) {
                return None;
            }
            continue;
        };
        rows.swap(pivot, found);
        let divisor = rows[pivot][column].clone();
        for cell in rows[pivot].iter_mut().skip(column) {
            *cell = divided(cell, &divisor);
        }
        for row in 0..rows.len() {
            if row == pivot || is_zero(&rows[row][column]) {
                continue;
            }
            let factor = rows[row][column].clone();
            for index in column..width {
                let term = Expr::mul(vec![factor.clone(), rows[pivot][index].clone()]);
                rows[row][index] = Expr::add(vec![
                    rows[row][index].clone(),
                    Expr::mul(vec![Expr::int(-1), term]),
                ]);
            }
        }
        pivot += 1;
    }
    Some(rows)
}

fn divided(value: &Expr, divisor: &Expr) -> Expr {
    Expr::mul(vec![
        value.clone(),
        Expr::pow(divisor.clone(), Expr::int(-1)),
    ])
}

fn cell_matches(cell: &Expr, expected: &MultiPoly) -> bool {
    MultiPoly::from_expr(cell)
        .ok()
        .flatten()
        .is_some_and(|value| value == *expected)
}

fn equation_slice(expr: &Expr) -> Option<Vec<&Expr>> {
    match expr {
        Expr::System(items) => Some(items.iter().collect()),
        Expr::Rel(RelOp::Eq, _, _) => Some(vec![expr]),
        _ => None,
    }
}

fn equation_poly(equation: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, left, right) = equation else {
        return None;
    };
    let diff = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    MultiPoly::from_expr(&diff).ok().flatten()
}

fn augmented_row_poly(cells: &[Expr], vars: &[SymbolId]) -> Option<MultiPoly> {
    let mut total = MultiPoly::zero();
    for (cell, var) in cells.iter().zip(vars) {
        let coeff = MultiPoly::from_expr(cell).ok().flatten()?;
        let term = coeff.checked_mul(&MultiPoly::var(var.clone())).ok()?;
        total = total.checked_add(&term).ok()?;
    }
    let rhs = MultiPoly::from_expr(cells.last()?).ok().flatten()?;
    total.checked_sub(&rhs).ok()
}

fn system_rows(expr: &Expr, vars: &[SymbolId]) -> Option<Vec<(Vec<MultiPoly>, MultiPoly)>> {
    match expr {
        Expr::System(items) => items
            .iter()
            .map(|equation| equation_row(equation, vars))
            .collect(),
        Expr::Rel(RelOp::Eq, _, _) => Some(vec![equation_row(expr, vars)?]),
        _ => None,
    }
}

/// Decomposes one linear equation into coefficients and the moved right side.
fn equation_row(equation: &Expr, vars: &[SymbolId]) -> Option<(Vec<MultiPoly>, MultiPoly)> {
    let poly = equation_poly(equation).or_else(|| {
        let Expr::Rel(RelOp::Eq, left, right) = equation else {
            return None;
        };
        let diff = Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]);
        let (num, den) = crate::poly::rational::extract_multivar_rational(&diff).ok()??;
        den.terms()
            .keys()
            .all(|m| m.keys().all(|v| !vars.contains(v)))
            .then_some(num)
    })?;
    let mut coeffs = vec![MultiPoly::zero(); vars.len()];
    let mut constant = MultiPoly::zero();
    for (monomial, coefficient) in poly.terms() {
        let mut selected = None;
        for (var, exponent) in monomial {
            if let Some(index) = vars.iter().position(|candidate| candidate == var) {
                if *exponent != 1 || selected.is_some() {
                    return None;
                }
                selected = Some(index);
            }
        }
        let mut reduced = monomial.clone();
        if let Some(index) = selected {
            reduced.remove(&vars[index]);
            let term = monomial_term(&reduced, coefficient)?;
            coeffs[index] = coeffs[index].checked_add(&term).ok()?;
        } else {
            let term = monomial_term(&reduced, coefficient)?;
            constant = constant.checked_add(&term).ok()?;
        }
    }
    Some((coeffs, constant.checked_neg().ok()?))
}
