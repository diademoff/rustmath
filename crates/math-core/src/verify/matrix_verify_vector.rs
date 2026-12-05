//! Exact vector dot, cross and norm verification.

#![forbid(unsafe_code)]

use crate::ast::{Expr, Step, VerifyFailure};

use super::eval;
use super::matrix_verify_core::{CheckResult, Matrix, eval_matrix_expr, is_zero, matrix_expr};

fn vector(expr: &Expr) -> CheckResult<Vec<Expr>> {
    let matrix = matrix_expr(expr)?;
    vector_from(matrix)
}

fn vector_from(matrix: Matrix) -> CheckResult<Vec<Expr>> {
    if matrix.len() == 1 {
        return Ok(matrix.into_iter().next().unwrap_or_default());
    }
    if matrix.iter().all(|row| row.len() == 1) {
        return Ok(matrix
            .into_iter()
            .filter_map(|row| row.into_iter().next())
            .collect());
    }
    Err(VerifyFailure::MatrixMismatch)
}

fn vector_operands(step: &Step) -> CheckResult<(Vec<Expr>, Vec<Expr>)> {
    if step.args.len() >= 2 {
        return Ok((vector(&step.args[0])?, vector(&step.args[1])?));
    }
    if let Expr::Mul(factors) = &step.before
        && factors.len() == 2
    {
        return Ok((vector(&factors[0])?, vector(&factors[1])?));
    }
    if let Expr::Matrix(rows) = &step.before
        && let Some(operands) = stacked_operands(rows)
    {
        return Ok(operands);
    }
    Err(VerifyFailure::MatrixMismatch)
}

fn stacked_operands(rows: &[Vec<Expr>]) -> Option<(Vec<Expr>, Vec<Expr>)> {
    if rows.len() == 2 && rows.iter().all(|row| (1..=5).contains(&row.len())) {
        return Some((rows[0].clone(), rows[1].clone()));
    }
    if rows.first().is_some_and(|row| row.len() == 2)
        && (1..=5).contains(&rows.len())
        && rows.iter().all(|row| row.len() == 2)
    {
        let left = rows.iter().map(|row| row[0].clone()).collect();
        let right = rows.iter().map(|row| row[1].clone()).collect();
        return Some((left, right));
    }
    None
}

fn vector_operand(step: &Step) -> CheckResult<Vec<Expr>> {
    if let Some(first) = step.args.first() {
        return vector(first);
    }
    vector(&step.before)
}

fn dot(left: &[Expr], right: &[Expr]) -> Option<Expr> {
    if left.len() != right.len() || left.is_empty() {
        return None;
    }
    Some(Expr::add(
        left.iter()
            .zip(right)
            .map(|(a, b)| Expr::mul(vec![a.clone(), b.clone()]))
            .collect(),
    ))
}

fn cross(left: &[Expr], right: &[Expr]) -> Option<Vec<Expr>> {
    if left.len() != 3 || right.len() != 3 {
        return None;
    }
    Some(vec![
        difference(&left[1], &right[2], &left[2], &right[1]),
        difference(&left[2], &right[0], &left[0], &right[2]),
        difference(&left[0], &right[1], &left[1], &right[0]),
    ])
}

fn difference(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![a.clone(), b.clone()]),
        Expr::mul(vec![Expr::int(-1), Expr::mul(vec![c.clone(), d.clone()])]),
    ])
}

pub(super) fn check_dot(step: &Step) -> CheckResult<bool> {
    let (left, right) = vector_operands(step)?;
    let Some(value) = dot(&left, &right) else {
        return Ok(false);
    };
    Ok(eval::eval_diff_is_zero(&value, &step.after))
}

pub(super) fn check_cross(step: &Step) -> CheckResult<bool> {
    let (left, right) = vector_operands(step)?;
    let Some(value) = cross(&left, &right) else {
        return Ok(false);
    };
    let Some(claimed) = eval_matrix_expr(&step.after)? else {
        return Ok(false);
    };
    let Some(claimed) = vector_from(claimed).ok() else {
        return Ok(false);
    };
    let matches = value
        .iter()
        .zip(&claimed)
        .all(|(a, b)| eval::eval_diff_is_zero(a, b));
    let orthogonal = dot(&left, &value).is_some_and(|d| is_zero(&d))
        && dot(&right, &value).is_some_and(|d| is_zero(&d));
    Ok(matches && orthogonal && claimed.len() == 3)
}

pub(super) fn check_norm(step: &Step) -> CheckResult<bool> {
    let operand = vector_operand(step)?;
    let Some(square) = dot(&operand, &operand) else {
        return Ok(false);
    };
    let claimed_square = Expr::pow(step.after.clone(), Expr::int(2));
    Ok(is_nonnegative(&step.after) && eval::eval_diff_is_zero(&square, &claimed_square))
}

fn is_nonnegative(expr: &Expr) -> bool {
    if let Some(value) = eval::constant_value(expr) {
        return value.sign_real().ok() != Some(core::cmp::Ordering::Less);
    }
    matches!(expr, Expr::Func(crate::ast::FuncKind::Sqrt, _))
}
