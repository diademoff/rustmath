//! Multi-step textbook traces for matrix arithmetic, determinants, inverses
//! and rank.
//!
//! Every intermediate is a plain `Expr::Matrix` (or scalar) certified by the
//! existing `MatrixCheck`/`MatrixStep` obligations, so no verifier is weakened.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, MatrixCheckKind, MatrixStepKind, Obligation,
    RelOp, StepDetail, StepKind, Unsupported,
};
use crate::canon::canon;

use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep};
use super::matrix_ops::{self, Matrix};

/// Builds one matrix kernel step with an explicit rule and kind.
pub(crate) fn step(
    after: Expr,
    obligation: Obligation,
    kind: StepKind,
    rule: &'static str,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

/// Wraps an ordered step list into a kernel outcome, answer on the last step.
pub(crate) fn assemble(steps: Vec<KernelStep>, answer: Option<Answer>) -> Option<KernelOutcome> {
    let mut iter = steps.into_iter();
    let step = iter.next()?;
    Some(KernelOutcome {
        step,
        answer,
        guards: Vec::new(),
        extra_steps: iter.map(|item| (None, item)).collect(),
    })
}

/// Builds one display-only expression-chain calculation detail.
pub(crate) fn calculation(chain: Vec<Expr>) -> StepDetail {
    StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }])
}

/// True when two expressions differ both structurally and visually.
pub(crate) fn distinct(left: &Expr, right: &Expr) -> bool {
    left != right
        && crate::display_ast::expr_to_display(left) != crate::display_ast::expr_to_display(right)
}

/// Emits cellwise expansion then evaluation for matrix arithmetic.
pub(crate) fn arith_steps(current: &Expr, after: &Expr) -> Result<Vec<KernelStep>, Unsupported> {
    let single = || {
        step(
            after.clone(),
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Arithmetic,
            },
            StepKind::Conclusion,
            "matrix_arith_eval",
        )
    };
    let Some(cells) = super::m4_matrix_cells::cellwise(current, 0)? else {
        return Ok(vec![single()]);
    };
    let expanded = Expr::Matrix(cells);
    if !distinct(&expanded, current) || !distinct(&expanded, after) {
        return Ok(vec![single()]);
    }
    Ok(vec![
        step(
            expanded,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Arithmetic,
            },
            StepKind::Transform,
            "matrix_arith_expand",
        ),
        single(),
    ])
}

/// Emits the cofactor expansion then the evaluated determinant.
pub(crate) fn det_steps(matrix: &Matrix, after: &Expr) -> Result<Vec<KernelStep>, Unsupported> {
    let original = matrix_expr(matrix)?;
    let mut args = vec![original.clone()];
    let mut steps = Vec::new();
    if let Some(expansion) = super::steps_m4_alg::cofactor_expansion(matrix) {
        if (2..=3).contains(&matrix.len()) && distinct(&expansion, after) {
            steps.push(step(
                expansion.clone(),
                Obligation::MatrixCheck {
                    kind: MatrixCheckKind::Determinant,
                },
                StepKind::Transform,
                "matrix_det_expand",
            ));
        }
        super::steps_m4::push_unique(&mut args, expansion, after);
    }
    let mut last = step(
        after.clone(),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
        StepKind::Conclusion,
        "matrix_det_eval",
    );
    last.detail = determinant_detail(matrix, &original, after);
    last.args = args;
    steps.push(last);
    Ok(steps)
}

/// Stepwise cofactor-expansion arithmetic for a numeric 2x2/3x3 determinant.
fn determinant_detail(matrix: &Matrix, matrix_expr: &Expr, after: &Expr) -> Option<StepDetail> {
    if !(2..=3).contains(&matrix.len())
        || !matrix
            .iter()
            .flatten()
            .all(|cell| cell.free_symbols().is_empty())
    {
        return None;
    }
    let expansion = super::steps_m4_alg::cofactor_expansion(matrix)?;
    let chain = eval_chain::arith_eval_chain(&expansion, after);
    (chain.len() >= 2).then(|| {
        StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::Det,
            lhs: None,
            var: None,
            formula: Some(Expr::det(matrix_expr.clone())),
            chain,
            confidence: Confidence::Proved,
        }])
    })
}

/// Emits the Gauss-Jordan chain `A -> [A | I] -> [I | A^-1] -> A^-1`.
pub(crate) fn inverse_steps(
    matrix: &Matrix,
    inverse: &Matrix,
) -> Result<Vec<KernelStep>, Unsupported> {
    let original = matrix_expr(matrix)?;
    let augmented = matrix_expr(&augment(matrix))?;
    let mut steps = vec![step(
        augmented.clone(),
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentIdentity,
        },
        StepKind::Transform,
        "matrix_inverse_augment",
    )];
    let mut current = augmented;
    for stage in row_stages(&augment(matrix))? {
        let expr = matrix_expr(&stage)?;
        if !distinct(&expr, &current) {
            continue;
        }
        steps.push(step(
            expr.clone(),
            Obligation::MatrixStep {
                kind: MatrixStepKind::RowOp,
            },
            StepKind::Transform,
            "matrix_row_op",
        ));
        current = expr;
    }
    let inverse_expr = matrix_expr(inverse)?;
    let mut last = step(
        inverse_expr.clone(),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Inverse,
        },
        StepKind::Conclusion,
        "matrix_inverse_eval",
    );
    last.args = vec![original, inverse_expr.clone()];
    if let Some(det) = super::steps_m4_alg::determinant_scalar(matrix) {
        super::steps_m4::push_unique(&mut last.args, det, &inverse_expr);
    }
    steps.push(last);
    Ok(steps)
}

/// Emits row-reduction stages then the rank count.
pub(crate) fn rank_steps(matrix: &Matrix, rank: usize) -> Result<Vec<KernelStep>, Unsupported> {
    let original = matrix_expr(matrix)?;
    let mut steps = Vec::new();
    let mut current = original.clone();
    for stage in row_stages(matrix)? {
        let expr = matrix_expr(&stage)?;
        if !distinct(&expr, &current) {
            continue;
        }
        steps.push(step(
            expr.clone(),
            Obligation::MatrixStep {
                kind: MatrixStepKind::RowOp,
            },
            StepKind::Transform,
            "matrix_row_op",
        ));
        current = expr;
    }
    let value = Expr::int(
        i64::try_from(rank).map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?,
    );
    let mut last = step(
        value.clone(),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
        StepKind::Conclusion,
        "matrix_rank_eval",
    );
    last.args = vec![original];
    super::steps_m4::push_unique(&mut last.args, current, &value);
    steps.push(last);
    Ok(steps)
}

/// `[A | I]` for a square matrix.
fn augment(matrix: &Matrix) -> Matrix {
    let size = matrix.len();
    matrix
        .iter()
        .enumerate()
        .map(|(row, cells)| {
            let mut out = cells.clone();
            for column in 0..size {
                out.push(Expr::int(if row == column { 1 } else { 0 }));
            }
            out
        })
        .collect()
}

/// Rows after each pivot column's normalization and elimination.
fn row_stages(matrix: &Matrix) -> Result<Vec<Matrix>, Unsupported> {
    let Some(width) = matrix.first().map(Vec::len) else {
        return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    };
    if matrix.iter().any(|row| row.len() != width) {
        return Err(Unsupported::OutOfScope("matrix_dim_or_nesting"));
    }
    let mut rows = matrix.clone();
    let mut stages = Vec::new();
    let mut pivot = 0usize;
    for column in 0..width {
        if pivot >= rows.len() {
            break;
        }
        let Some(found) = find_pivot(&rows, pivot, column)? else {
            continue;
        };
        let mut changed = false;
        if found != pivot && rows[found] != rows[pivot] {
            rows.swap(pivot, found);
            changed = true;
        }
        let value = rows[pivot][column].clone();
        if !is_unit(&value)? {
            normalize_row(&mut rows[pivot], &value)?;
            changed = true;
        }
        for index in 0..rows.len() {
            if index == pivot || matrix_ops::is_zero(&rows[index][column])? {
                continue;
            }
            eliminate_row(&mut rows, index, pivot, column)?;
            changed = true;
        }
        if changed {
            stages.push(rows.clone());
        }
        pivot += 1;
    }
    Ok(stages)
}

fn find_pivot(
    rows: &[Vec<Expr>],
    start: usize,
    column: usize,
) -> Result<Option<usize>, Unsupported> {
    for (index, row) in rows.iter().enumerate().skip(start) {
        if !matrix_ops::is_zero(&row[column])? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn is_unit(expr: &Expr) -> Result<bool, Unsupported> {
    Ok(canon(expr)? == Expr::int(1))
}

fn normalize_row(row: &mut [Expr], pivot: &Expr) -> Result<(), Unsupported> {
    let inverse = Expr::pow(pivot.clone(), Expr::int(-1));
    for cell in row {
        *cell = canon(&Expr::mul(vec![cell.clone(), inverse.clone()]))?;
    }
    Ok(())
}

fn eliminate_row(
    rows: &mut [Vec<Expr>],
    target: usize,
    pivot_row: usize,
    column: usize,
) -> Result<(), Unsupported> {
    let factor = rows[target][column].clone();
    let pivot_cells = rows[pivot_row].clone();
    for (index, pivot) in pivot_cells.iter().enumerate() {
        let term = Expr::mul(vec![factor.clone(), pivot.clone()]);
        let negative = Expr::mul(vec![Expr::int(-1), term]);
        rows[target][index] = canon(&Expr::add(vec![rows[target][index].clone(), negative]))?;
    }
    rows[target][column] = Expr::int(0);
    Ok(())
}

pub(crate) fn matrix_expr(matrix: &Matrix) -> Result<Expr, Unsupported> {
    let mut rows = Vec::with_capacity(matrix.len());
    for row in matrix {
        let mut cells = Vec::with_capacity(row.len());
        for cell in row {
            cells.push(canon(cell)?);
        }
        rows.push(cells);
    }
    Ok(Expr::Matrix(rows))
}

/// Labels a list of matrices as `name = matrix` equations.
pub(crate) fn labelled_matrices(parts: &[(&str, &Matrix)]) -> Result<Expr, Unsupported> {
    let mut items = Vec::with_capacity(parts.len());
    for (name, matrix) in parts {
        items.push(Expr::rel(RelOp::Eq, Expr::sym(name), matrix_expr(matrix)?));
    }
    Ok(Expr::system(items))
}

/// Labels column vectors as `v1 = matrix`, `v2 = matrix`, ...
pub(crate) fn labelled_vectors(vectors: &[Vec<Expr>], prefix: &str) -> Result<Expr, Unsupported> {
    let mut items = Vec::with_capacity(vectors.len());
    for (index, vector) in vectors.iter().enumerate() {
        let rows = vector.iter().map(|cell| vec![cell.clone()]).collect();
        let value = matrix_expr(&rows)?;
        let label = format!("{prefix}{}", index + 1);
        items.push(Expr::rel(RelOp::Eq, Expr::sym(&label), value));
    }
    Ok(Expr::system(items))
}

/// One display-only calculation line per transformation stage.
pub(crate) fn stage_detail(stages: &[Matrix]) -> Result<StepDetail, Unsupported> {
    let lines = stages
        .iter()
        .map(|stage| {
            Ok(CalcLine {
                kind: CalcKind::ExprChain,
                lhs: None,
                var: None,
                formula: None,
                chain: vec![matrix_expr(stage)?],
                confidence: Confidence::Proved,
            })
        })
        .collect::<Result<Vec<_>, Unsupported>>()?;
    Ok(StepDetail::Calculations(lines))
}
