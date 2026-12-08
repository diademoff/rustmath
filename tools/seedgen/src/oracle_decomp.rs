//! Independent numerical checks for matrix decomposition answers.
//!
//! Only the public AST is inspected; no solver, parser or verifier code is used.

use math_core::ast::{Answer, DecompKind, Expr, RelOp};

use crate::oracle_check::{MismatchCode, OracleMismatch, mismatch};
use crate::oracle_m4::eval_complex;

const TOL: f64 = 1e-6;

type Matrix = Vec<Vec<f64>>;

/// Checks a labelled decomposition answer against the planted input matrix.
pub(crate) fn check(
    kind: DecompKind,
    matrix: &[Vec<f64>],
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let parts = parts(answer)?;
    match kind {
        DecompKind::Lu => check_lu(matrix, &parts),
        DecompKind::Qr => check_qr(matrix, &parts),
        DecompKind::Nullspace => check_nullspace(matrix, &parts),
        DecompKind::Colspace => check_colspace(matrix, &parts),
        _ => Err(bad("unknown decomposition kind")),
    }
}

fn bad(detail: impl Into<String>) -> OracleMismatch {
    mismatch(MismatchCode::Value, detail)
}

fn parts(answer: &Answer) -> Result<Vec<(String, Matrix)>, OracleMismatch> {
    let Answer::Expr(Expr::System(items)) = answer else {
        return Err(mismatch(MismatchCode::TruthShape, "decomposition system"));
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Expr::Rel(RelOp::Eq, left, right) = item else {
            return Err(bad("decomposition item is not an equation"));
        };
        let Expr::Symbol(name) = left.as_ref() else {
            return Err(bad("decomposition left side is not a label"));
        };
        let Expr::Matrix(rows) = right.as_ref() else {
            return Err(bad("decomposition right side is not a matrix"));
        };
        out.push((name.as_str().to_owned(), values(rows)?));
    }
    Ok(out)
}

fn values(rows: &[Vec<Expr>]) -> Result<Matrix, OracleMismatch> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|cell| eval_complex(cell).map(|pair| pair.0))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Matrix, _>>()
        .map_err(|_| bad("decomposition cell is not real"))
}

fn find<'a>(parts: &'a [(String, Matrix)], name: &str) -> Result<&'a Matrix, OracleMismatch> {
    parts
        .iter()
        .find(|(label, _)| label == name)
        .map(|(_, matrix)| matrix)
        .ok_or_else(|| bad(format!("missing factor {name}")))
}

fn check_lu(matrix: &[Vec<f64>], parts: &[(String, Matrix)]) -> Result<(), OracleMismatch> {
    let lower = find(parts, "L")?;
    let upper = find(parts, "U")?;
    let perm = find(parts, "P")?;
    let size = matrix.len();
    if lower.len() != size || upper.len() != size || perm.len() != size {
        return Err(bad("LU factor shape"));
    }
    for row in 0..size {
        if (lower[row][row] - 1.0).abs() > TOL {
            return Err(bad("L is not unit triangular"));
        }
        for column in 0..size {
            if column > row && lower[row][column].abs() > TOL {
                return Err(bad("L is not lower triangular"));
            }
            if column < row && upper[row][column].abs() > TOL {
                return Err(bad("U is not upper triangular"));
            }
        }
    }
    let left = multiply(perm, matrix);
    let right = multiply(lower, upper);
    same(&left, &right)
}

fn check_qr(matrix: &[Vec<f64>], parts: &[(String, Matrix)]) -> Result<(), OracleMismatch> {
    let q = find(parts, "Q")?;
    let r = find(parts, "R")?;
    let columns = matrix.first().map(Vec::len).unwrap_or(0);
    if q.len() != matrix.len() || q.first().map(Vec::len) != Some(columns) {
        return Err(bad("Q shape"));
    }
    if r.len() != columns || r.first().map(Vec::len) != Some(columns) {
        return Err(bad("R shape"));
    }
    let gram = multiply(&transpose(q), q);
    for (row, cells) in gram.iter().enumerate() {
        for (column, value) in cells.iter().enumerate() {
            let want = if row == column { 1.0 } else { 0.0 };
            if (value - want).abs() > TOL {
                return Err(bad("Q is not orthonormal"));
            }
        }
    }
    same(&multiply(q, r), matrix)
}

fn check_nullspace(matrix: &[Vec<f64>], parts: &[(String, Matrix)]) -> Result<(), OracleMismatch> {
    for (_, vector) in parts {
        let product = multiply(matrix, vector);
        if product.iter().flatten().any(|value| value.abs() > TOL) {
            return Err(bad("nullspace vector is not annihilated"));
        }
    }
    Ok(())
}

fn check_colspace(matrix: &[Vec<f64>], parts: &[(String, Matrix)]) -> Result<(), OracleMismatch> {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    for (_, vector) in parts {
        let matched = (0..width).any(|column| {
            let candidate: Matrix = matrix.iter().map(|row| vec![row[column]]).collect();
            same(vector, &candidate).is_ok()
        });
        if !matched {
            return Err(bad("column-space vector is not a column of A"));
        }
    }
    Ok(())
}

fn multiply(left: &[Vec<f64>], right: &[Vec<f64>]) -> Matrix {
    let width = right.first().map(Vec::len).unwrap_or(0);
    (0..left.len())
        .map(|row| {
            (0..width)
                .map(|column| {
                    (0..right.len())
                        .map(|k| left[row][k] * right[k][column])
                        .sum()
                })
                .collect()
        })
        .collect()
}

fn transpose(matrix: &[Vec<f64>]) -> Matrix {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    (0..width)
        .map(|column| matrix.iter().map(|row| row[column]).collect())
        .collect()
}

fn same(left: &[Vec<f64>], right: &[Vec<f64>]) -> Result<(), OracleMismatch> {
    if left.len() != right.len() || left.first().map(Vec::len) != right.first().map(Vec::len) {
        return Err(bad("matrix shape mismatch"));
    }
    for (got, want) in left.iter().zip(right) {
        for (a, b) in got.iter().zip(want) {
            if (a - b).abs() > TOL {
                return Err(bad("matrix product mismatch"));
            }
        }
    }
    Ok(())
}
