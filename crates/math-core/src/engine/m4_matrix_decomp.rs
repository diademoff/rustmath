//! Matrix decompositions: LU with partial pivoting, Gram-Schmidt/QR,
//! nullspace and column-space bases.
//!
//! Every result is a plain `Expr::System` of labelled matrices or vectors and
//! carries an independent `MatrixDecompCheck` obligation.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, DecompKind, Expr, FuncKind, Obligation, StepDetail, StepKind, Unsupported,
};
use crate::canon::canon;

use super::kernels::KernelOutcome;
use super::m4_matrix_steps::matrix_expr;
use super::matrix_ops::{self, Matrix};

/// LU decomposition of a square matrix.
pub(crate) fn lu_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(matrix) = matrix_arg(problem)? else {
        return Ok(None);
    };
    let (lower, upper, perm, stages) = lu_decompose(&matrix)?;
    let after =
        super::m4_matrix_steps::labelled_matrices(&[("L", &lower), ("U", &upper), ("P", &perm)])?;
    let args = vec![
        matrix_expr(&lower)?,
        matrix_expr(&upper)?,
        matrix_expr(&perm)?,
    ];
    let detail = super::m4_matrix_steps::stage_detail(&stages)?;
    Ok(conclude(
        after,
        args,
        detail,
        "matrix_lu_decomp",
        DecompKind::Lu,
    ))
}

/// Gram-Schmidt/QR decomposition of a full-column-rank matrix.
pub(crate) fn qr_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(matrix) = matrix_arg(problem)? else {
        return Ok(None);
    };
    let (q, r, stages) = gram_schmidt(&matrix)?;
    let after = super::m4_matrix_steps::labelled_matrices(&[("Q", &q), ("R", &r)])?;
    let args = vec![matrix_expr(&q)?, matrix_expr(&r)?];
    let detail = super::m4_matrix_steps::stage_detail(&stages)?;
    Ok(conclude(
        after,
        args,
        detail,
        "matrix_qr_decomp",
        DecompKind::Qr,
    ))
}

/// Dispatches the nullspace or column-space kernel from the problem function.
pub(crate) fn subspace_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Func(kind, _) = problem else {
        return Ok(None);
    };
    match kind {
        FuncKind::Nullspace => nullspace_kernel(problem),
        FuncKind::Colspace => colspace_kernel(problem),
        _ => Ok(None),
    }
}

/// Exact nullspace basis read from the reduced row echelon form.
pub(crate) fn nullspace_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(matrix) = matrix_arg(problem)? else {
        return Ok(None);
    };
    let reduced = matrix_ops::rref(&matrix)?;
    let (pivots, free) = pivot_free(&reduced, matrix[0].len())?;
    let width = matrix[0].len();
    let mut vectors = Vec::new();
    if free.is_empty() {
        vectors.push(vec![Expr::int(0); width]);
    } else {
        for column in free {
            let mut vector = vec![Expr::int(0); width];
            vector[column] = Expr::int(1);
            for (row, pivot) in pivots.iter().enumerate() {
                vector[*pivot] = negate(&reduced[row][column]);
            }
            vectors.push(vector);
        }
    }
    let after = super::m4_matrix_steps::labelled_vectors(&vectors, "v")?;
    let args = vectors
        .iter()
        .map(|vector| matrix_column(vector))
        .collect::<Result<Vec<_>, _>>()?;
    let detail = super::m4_matrix_steps::stage_detail(std::slice::from_ref(&matrix))?;
    Ok(conclude(
        after,
        args,
        detail,
        "matrix_nullspace",
        DecompKind::Nullspace,
    ))
}

/// Exact column-space basis: the pivot columns of the original matrix.
pub(crate) fn colspace_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(matrix) = matrix_arg(problem)? else {
        return Ok(None);
    };
    let reduced = matrix_ops::rref(&matrix)?;
    let (pivots, _) = pivot_free(&reduced, matrix[0].len())?;
    let vectors: Vec<Vec<Expr>> = pivots
        .iter()
        .map(|column| {
            matrix
                .iter()
                .map(|row| row.get(*column).cloned().unwrap_or_else(|| Expr::int(0)))
                .collect()
        })
        .collect();
    let after = super::m4_matrix_steps::labelled_vectors(&vectors, "c")?;
    let args = vectors
        .iter()
        .map(|vector| matrix_column(vector))
        .collect::<Result<Vec<_>, _>>()?;
    let detail = super::m4_matrix_steps::stage_detail(std::slice::from_ref(&matrix))?;
    Ok(conclude(
        after,
        args,
        detail,
        "matrix_colspace",
        DecompKind::Colspace,
    ))
}

fn conclude(
    after: Expr,
    args: Vec<Expr>,
    detail: StepDetail,
    rule: &'static str,
    kind: DecompKind,
) -> Option<KernelOutcome> {
    let mut last = super::m4_matrix_steps::step(
        after.clone(),
        Obligation::MatrixDecompCheck { kind },
        StepKind::Conclusion,
        rule,
    );
    last.args = args;
    last.detail = Some(detail);
    super::m4_matrix_steps::assemble(vec![last], Some(Answer::Expr(after)))
}

fn matrix_arg(problem: &Expr) -> Result<Option<Matrix>, Unsupported> {
    match problem {
        Expr::Func(
            FuncKind::Lu | FuncKind::Qr | FuncKind::Nullspace | FuncKind::Colspace,
            args,
        ) => match args.as_slice() {
            [Expr::Matrix(rows)] => matrix_ops::validate(rows).map(Some),
            _ => Err(Unsupported::OutOfScope("matrix_decomp_shape")),
        },
        _ => Ok(None),
    }
}

fn lu_decompose(matrix: &Matrix) -> Result<(Matrix, Matrix, Matrix, Vec<Matrix>), Unsupported> {
    let size = matrix_ops::square(matrix)?;
    let mut upper = matrix.clone();
    let mut lower = matrix_ops::identity(size);
    let mut perm = matrix_ops::identity(size);
    let mut stages = vec![matrix.clone()];
    for column in 0..size {
        let mut found = None;
        for (row, cells) in upper.iter().enumerate().skip(column) {
            if !matrix_ops::is_zero(&cells[column])? {
                found = Some(row);
                break;
            }
        }
        let Some(found) = found else {
            continue;
        };
        if found != column {
            upper.swap(column, found);
            perm.swap(column, found);
            for previous in 0..column {
                let saved = lower[column][previous].clone();
                lower[column][previous] = lower[found][previous].clone();
                lower[found][previous] = saved;
            }
        }
        let pivot = upper[column][column].clone();
        for row in column + 1..size {
            if matrix_ops::is_zero(&upper[row][column])? {
                continue;
            }
            let factor = canon(&Expr::mul(vec![
                upper[row][column].clone(),
                Expr::pow(pivot.clone(), Expr::int(-1)),
            ]))?;
            lower[row][column] = factor.clone();
            for index in column..size {
                let term = Expr::mul(vec![factor.clone(), upper[column][index].clone()]);
                upper[row][index] =
                    canon(&Expr::add(vec![upper[row][index].clone(), negate(&term)]))?;
            }
            upper[row][column] = Expr::int(0);
            stages.push(upper.clone());
        }
    }
    Ok((lower, upper, perm, stages))
}

fn gram_schmidt(matrix: &Matrix) -> Result<(Matrix, Matrix, Vec<Matrix>), Unsupported> {
    let rows = matrix.len();
    let columns = matrix.first().map(Vec::len).unwrap_or(0);
    if rows == 0 || columns == 0 || columns > rows {
        return Err(Unsupported::OutOfScope("matrix_qr_shape"));
    }
    let mut q = vec![vec![Expr::int(0); columns]; rows];
    let mut orthonormal: Vec<Vec<Expr>> = Vec::new();
    let mut stages = vec![matrix.clone()];
    for column in 0..columns {
        let original = column_of(matrix, column);
        let mut vector = original.clone();
        for previous in &orthonormal {
            let coefficient = canon(&Expr::mul(vec![
                dot(&original, previous),
                Expr::pow(dot(previous, previous), Expr::int(-1)),
            ]))?;
            vector = combine(&vector, &scale(&coefficient, previous), -1)?;
        }
        if is_zero_vector(&vector)? {
            return Err(Unsupported::OutOfScope("matrix_qr_rank_deficient"));
        }
        let norm = Expr::func(FuncKind::Sqrt, vec![dot(&vector, &vector)]);
        let normalized = vector
            .iter()
            .map(|cell| {
                canon(&Expr::mul(vec![
                    cell.clone(),
                    Expr::pow(norm.clone(), Expr::int(-1)),
                ]))
            })
            .collect::<Result<Vec<_>, _>>()?;
        for row in 0..rows {
            q[row][column] = normalized[row].clone();
        }
        orthonormal.push(normalized);
        stages.push(q.clone());
    }
    let mut r = vec![vec![Expr::int(0); columns]; columns];
    for (row, out) in r.iter_mut().enumerate() {
        let left = column_of(&q, row);
        for (column, cell) in out.iter_mut().enumerate() {
            *cell = canon(&dot(&left, &column_of(matrix, column)))?;
        }
    }
    Ok((q, r, stages))
}

fn pivot_free(reduced: &Matrix, width: usize) -> Result<(Vec<usize>, Vec<usize>), Unsupported> {
    let mut pivots = Vec::new();
    for row in reduced {
        let mut found = None;
        for (column, cell) in row.iter().enumerate().take(width) {
            if !matrix_ops::is_zero(cell)? {
                found = Some(column);
                break;
            }
        }
        if let Some(column) = found {
            pivots.push(column);
        }
    }
    let free = (0..width)
        .filter(|column| !pivots.contains(column))
        .collect();
    Ok((pivots, free))
}

fn is_zero_vector(vector: &[Expr]) -> Result<bool, Unsupported> {
    for cell in vector {
        if !matrix_ops::is_zero(cell)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn column_of(matrix: &Matrix, column: usize) -> Vec<Expr> {
    matrix
        .iter()
        .map(|row| row.get(column).cloned().unwrap_or_else(|| Expr::int(0)))
        .collect()
}

fn dot(left: &[Expr], right: &[Expr]) -> Expr {
    Expr::add(
        left.iter()
            .zip(right)
            .map(|(a, b)| Expr::mul(vec![a.clone(), b.clone()]))
            .collect(),
    )
}

fn scale(factor: &Expr, vector: &[Expr]) -> Vec<Expr> {
    vector
        .iter()
        .map(|cell| Expr::mul(vec![factor.clone(), cell.clone()]))
        .collect()
}

fn combine(left: &[Expr], right: &[Expr], sign: i64) -> Result<Vec<Expr>, Unsupported> {
    left.iter()
        .zip(right)
        .map(|(a, b)| {
            canon(&Expr::add(vec![
                a.clone(),
                Expr::mul(vec![Expr::int(sign), b.clone()]),
            ]))
        })
        .collect()
}

fn negate(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn matrix_column(vector: &[Expr]) -> Result<Expr, Unsupported> {
    let rows = vector.iter().map(|cell| vec![cell.clone()]).collect();
    super::m4_matrix_steps::matrix_expr(&rows)
}
