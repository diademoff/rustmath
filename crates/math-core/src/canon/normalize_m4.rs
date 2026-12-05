//! M4 canonicalization for sums, matrices, determinants, func-calls and `i` powers.

use crate::ast::{Expr, MAX_MATRIX_DIM, MathConst, Unsupported};
use crate::num::Int;

use super::normalize::{canon_at, expand_expr};

pub(super) fn canon(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => Ok(Expr::Sum {
            body: Box::new(canon_at(body, depth)?),
            var: var.clone(),
            lower: Box::new(canon_at(lower, depth)?),
            upper: Box::new(canon_at(upper, depth)?),
        }),
        Expr::Matrix(rows) => canon_matrix(rows, depth),
        Expr::Det(inner) => canon_det(inner, depth),
        Expr::FuncCall { name, order, args } => Ok(Expr::FuncCall {
            name: name.clone(),
            order: *order,
            args: args
                .iter()
                .map(|arg| canon_at(arg, depth))
                .collect::<Result<Vec<_>, _>>()?,
        }),
        _ => Ok(expr.clone()),
    }
}

pub(super) fn expand(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    let rebuilt = match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => Expr::Sum {
            body: Box::new(expand_expr(body, depth)?),
            var: var.clone(),
            lower: Box::new(expand_expr(lower, depth)?),
            upper: Box::new(expand_expr(upper, depth)?),
        },
        Expr::Matrix(rows) => {
            let mut expanded = Vec::with_capacity(rows.len());
            for row in rows {
                expanded.push(
                    row.iter()
                        .map(|cell| expand_expr(cell, depth))
                        .collect::<Result<Vec<_>, _>>()?,
                );
            }
            Expr::Matrix(expanded)
        }
        Expr::Det(inner) => Expr::det(expand_expr(inner, depth)?),
        Expr::FuncCall { name, order, args } => Expr::FuncCall {
            name: name.clone(),
            order: *order,
            args: args
                .iter()
                .map(|arg| expand_expr(arg, depth))
                .collect::<Result<Vec<_>, _>>()?,
        },
        other => other.clone(),
    };
    canon_at(&rebuilt, depth)
}

fn canon_matrix(rows: &[Vec<Expr>], depth: usize) -> Result<Expr, Unsupported> {
    if rows.is_empty() || rows.len() > MAX_MATRIX_DIM {
        return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    }
    let width = rows[0].len();
    if width == 0 || width > MAX_MATRIX_DIM || rows.iter().any(|row| row.len() != width) {
        return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    }
    let mut canonical = Vec::with_capacity(rows.len());
    for row in rows {
        let mut cells = Vec::with_capacity(width);
        for cell in row {
            let value = canon_at(cell, depth)?;
            if matches!(value, Expr::Matrix(_) | Expr::Rel(..) | Expr::System(_)) {
                return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
            }
            cells.push(value);
        }
        canonical.push(cells);
    }
    Ok(Expr::Matrix(canonical))
}

fn canon_det(inner: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    let value = canon_at(inner, depth)?;
    let Expr::Matrix(rows) = &value else {
        return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    };
    let square = !rows.is_empty() && rows.iter().all(|row| row.len() == rows.len());
    if !square {
        return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    }
    if rows.len() == 1 {
        return rows[0]
            .first()
            .cloned()
            .ok_or(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    }
    Ok(Expr::det(value))
}

/// Multiplies matrix factors without reordering them relative to each other.
pub(super) fn canon_mul_matrix(flat: Vec<Expr>, depth: usize) -> Result<Expr, Unsupported> {
    let mut scalars = Vec::new();
    let mut matrices = Vec::new();
    for factor in flat {
        if matches!(factor, Expr::Matrix(_)) {
            matrices.push(factor);
        } else {
            scalars.push(factor);
        }
    }
    let scalar = if scalars.is_empty() {
        Expr::int(1)
    } else {
        canon_at(&Expr::mul(scalars), depth)?
    };
    let mut factors = Vec::new();
    match scalar {
        Expr::Mul(items) => factors.extend(items),
        Expr::Int(value) if value.is_one() => {}
        other => factors.push(other),
    }
    factors.extend(matrices);
    Ok(super::normalize_collect::collect_product(factors))
}

/// Folds exact integer powers of the imaginary unit.
pub(super) fn canon_i_power(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if !matches!(base, Expr::Const(MathConst::I)) {
        return None;
    }
    let Expr::Int(power) = exponent else {
        return None;
    };
    let remainder = power.checked_rem_euclid(&Int::from_u64(4)).ok()?.to_i64()?;
    Some(match remainder {
        0 => Expr::int(1),
        1 => Expr::constant(MathConst::I),
        2 => Expr::int(-1),
        _ => Expr::mul(vec![Expr::int(-1), Expr::constant(MathConst::I)]),
    })
}
