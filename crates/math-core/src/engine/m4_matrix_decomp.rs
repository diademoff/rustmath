//! Matrix decompositions: LU with partial pivoting, Gram-Schmidt/QR,
//! nullspace and column-space bases.
//!
//! Every result is a plain `Expr::System` of labelled matrices or vectors and
//! carries an independent `MatrixDecompCheck` obligation.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, DecompKind, Expr, FuncKind, Obligation, StepDetail,
    StepKind, SymbolId, Unsupported,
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
    let lu = lu_decompose(&matrix)?;
    let after = super::m4_matrix_steps::labelled_matrices(&[
        ("L", &lu.lower),
        ("U", &lu.upper),
        ("P", &lu.perm),
    ])?;
    let args = vec![
        matrix_expr(&lu.lower)?,
        matrix_expr(&lu.upper)?,
        matrix_expr(&lu.perm)?,
    ];
    let detail = lu_stage_detail(&lu.stages, &lu.multipliers)?;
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
    let detail = super::m4_matrix_steps::stage_detail(&stages, "Q")?;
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
    let detail = super::m4_matrix_steps::stage_detail(std::slice::from_ref(&matrix), "A")?;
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
    let detail = super::m4_matrix_steps::stage_detail(std::slice::from_ref(&matrix), "A")?;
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
        Expr::Matrix(rows) => matrix_ops::validate(rows).map(Some),
        Expr::Rel(crate::ast::RelOp::Eq, lhs, rhs) if matches!(lhs.as_ref(), Expr::Symbol(_)) => {
            match rhs.as_ref() {
                Expr::Matrix(rows) => matrix_ops::validate(rows).map(Some),
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

struct LuMultiplier {
    row: usize,
    column: usize,
    numer: Expr,
    pivot: Expr,
    factor: Expr,
}

fn lu_stage_detail(
    stages: &[Matrix],
    multipliers: &[LuMultiplier],
) -> Result<StepDetail, Unsupported> {
    let mut lines = Vec::new();
    for mult in multipliers {
        let quotient = Expr::mul(vec![
            mult.numer.clone(),
            Expr::pow(mult.pivot.clone(), Expr::int(-1)),
        ]);
        let mut chain = vec![quotient.clone()];
        if quotient != mult.factor && crate::verify::calc_chain_equiv(&quotient, &mult.factor) {
            chain.push(mult.factor.clone());
        } else {
            chain = vec![mult.factor.clone()];
        }
        lines.push(CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new(format!(
                "L_{}{}",
                mult.row + 1,
                mult.column + 1
            )))),
            var: None,
            formula: None,
            chain,
            confidence: Confidence::Proved,
        });
    }
    if let StepDetail::Calculations(stage_lines) =
        super::m4_matrix_steps::stage_detail(stages, "U")?
    {
        lines.extend(stage_lines);
    }
    Ok(StepDetail::Calculations(lines))
}

struct LuResult {
    lower: Matrix,
    upper: Matrix,
    perm: Matrix,
    stages: Vec<Matrix>,
    multipliers: Vec<LuMultiplier>,
}

fn choose_lu_pivot(upper: &Matrix, column: usize) -> Result<Option<usize>, Unsupported> {
    let mut found = None;
    for (row, cells) in upper.iter().enumerate().skip(column) {
        if matrix_ops::is_zero(&cells[column])? {
            continue;
        }
        // Prefer a provably nonzero pivot so elimination needs no inverse guard.
        if crate::poly::multivar::provably_nonzero(&canon(&cells[column])?) {
            return Ok(Some(row));
        }
        found.get_or_insert(row);
    }
    Ok(found)
}

fn lu_decompose(matrix: &Matrix) -> Result<LuResult, Unsupported> {
    let size = matrix_ops::square(matrix)?;
    let mut upper = matrix.clone();
    let mut lower = matrix_ops::identity(size);
    let mut perm = matrix_ops::identity(size);
    let mut stages = vec![matrix.clone()];
    let mut multipliers = Vec::new();
    for column in 0..size {
        let Some(found) = choose_lu_pivot(&upper, column)? else {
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
            let numer = upper[row][column].clone();
            let factor = canon(&Expr::mul(vec![
                numer.clone(),
                Expr::pow(pivot.clone(), Expr::int(-1)),
            ]))?;
            lower[row][column] = factor.clone();
            multipliers.push(LuMultiplier {
                row,
                column,
                numer,
                pivot: pivot.clone(),
                factor: factor.clone(),
            });
            for index in column..size {
                let term = Expr::mul(vec![factor.clone(), upper[column][index].clone()]);
                upper[row][index] =
                    canon(&Expr::add(vec![upper[row][index].clone(), negate(&term)]))?;
            }
            upper[row][column] = Expr::int(0);
            stages.push(upper.clone());
        }
    }
    Ok(LuResult {
        lower,
        upper,
        perm,
        stages,
        multipliers,
    })
}

fn project_against(base: &[Expr], orthogonal: &[Vec<Expr>]) -> Result<Vec<Expr>, Unsupported> {
    let mut vector = base.to_vec();
    for previous in orthogonal {
        let coefficient = canon(&Expr::mul(vec![
            dot(base, previous),
            Expr::pow(dot(previous, previous), Expr::int(-1)),
        ]))?;
        vector = combine(&vector, &scale(&coefficient, previous), -1)?;
    }
    Ok(vector)
}

fn complete_orthogonal(rows: usize, orthogonal: &[Vec<Expr>]) -> Result<Vec<Expr>, Unsupported> {
    for row in 0..rows {
        let mut basis = vec![Expr::int(0); rows];
        basis[row] = Expr::int(1);
        let candidate = project_against(&basis, orthogonal)?;
        if !is_zero_vector(&candidate)? {
            return Ok(candidate);
        }
    }
    Err(Unsupported::OutOfScope("matrix_qr_rank_deficient"))
}

fn gram_schmidt(matrix: &Matrix) -> Result<(Matrix, Matrix, Vec<Matrix>), Unsupported> {
    let rows = matrix.len();
    let columns = matrix.first().map(Vec::len).unwrap_or(0);
    if rows == 0 || columns == 0 || columns > rows || matrix.iter().flatten().any(has_radical_cell)
    {
        return Err(Unsupported::OutOfScope("matrix_qr_shape"));
    }
    let mut q = vec![vec![Expr::int(0); columns]; rows];
    let mut orthogonal: Vec<Vec<Expr>> = Vec::new();
    let mut norms: Vec<Expr> = Vec::new();
    let mut stages = vec![matrix.clone()];
    for column in 0..columns {
        let original = column_of(matrix, column);
        let mut vector = project_against(&original, &orthogonal)?;
        if is_zero_vector(&vector)? {
            vector = complete_orthogonal(rows, &orthogonal)?;
        }
        let norm = canon(&Expr::func(
            FuncKind::Sqrt,
            vec![canon(&dot(&vector, &vector))?],
        ))?;
        for row in 0..rows {
            q[row][column] = canon(&Expr::mul(vec![
                vector[row].clone(),
                Expr::pow(norm.clone(), Expr::int(-1)),
            ]))?;
        }
        orthogonal.push(vector);
        norms.push(norm);
        stages.push(q.clone());
    }
    let mut r = vec![vec![Expr::int(0); columns]; columns];
    for (row, out) in r.iter_mut().enumerate() {
        for (column, cell) in out.iter_mut().enumerate() {
            let numer = canon(&dot(&orthogonal[row], &column_of(matrix, column)))?;
            *cell = if matrix_ops::is_zero(&numer)? {
                Expr::int(0)
            } else {
                canon(&Expr::mul(vec![
                    numer,
                    Expr::pow(norms[row].clone(), Expr::int(-1)),
                ]))?
            };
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

fn has_radical_cell(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
        || expr.any_child(has_radical_cell)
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
