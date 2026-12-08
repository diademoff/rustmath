//! Matrix classification and arithmetic, determinant, inverse and rank kernels.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, MAX_MATRIX_POWER, MethodId, Opts, PhaseId, Unsupported};
use crate::canon::canon;

use super::classifier::{Classification, ProblemKind};
use super::kernels::KernelOutcome;
use super::matrix_ops::{self, Matrix};

fn classification(input: &Expr, method: MethodId) -> Classification {
    Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(method),
        target_vars: Vec::new(),
        target: None,
    }
}

fn contains_matrix(expr: &Expr) -> bool {
    matches!(expr, Expr::Matrix(_)) || expr.any_child(contains_matrix)
}

fn contains_det(expr: &Expr) -> bool {
    matches!(expr, Expr::Det(_)) || expr.any_child(contains_det)
}

fn negative_integer(expr: &Expr) -> bool {
    integer_constant(expr).is_some_and(|value| value < 0)
}

/// Folds a constant integer product such as the unary-minus `Mul([-1, 1])`.
fn integer_constant(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        Expr::Rat(value) if value.is_integer() => value.numer().to_i64(),
        Expr::Mul(items) => items.iter().try_fold(1i64, |total, item| {
            total.checked_mul(integer_constant(item)?)
        }),
        Expr::Add(items) => items.iter().try_fold(0i64, |total, item| {
            total.checked_add(integer_constant(item)?)
        }),
        _ => None,
    }
}

fn inverse_power(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exponent) => {
            matches!(base.as_ref(), Expr::Matrix(_)) && negative_integer(exponent)
        }
        _ => false,
    }
}

fn abs_of_vector(expr: &Expr) -> bool {
    match expr {
        Expr::Func(crate::ast::FuncKind::Abs, args) => {
            matches!(args.as_slice(), [Expr::Matrix(_)])
        }
        _ => false,
    }
}

fn detect(input: &Expr) -> Option<MethodId> {
    if let Some(method) = decomp_method(input) {
        return Some(method);
    }
    if contains_det(input) {
        return Some(MethodId::MatrixDet);
    }
    if abs_of_vector(input) {
        return Some(MethodId::VectorOps);
    }
    if inverse_power(input) {
        return Some(MethodId::MatrixInverse);
    }
    if contains_matrix(input) {
        return Some(MethodId::MatrixArith);
    }
    None
}

fn decomp_method(expr: &Expr) -> Option<MethodId> {
    let Expr::Func(kind, _) = expr else {
        return None;
    };
    Some(match kind {
        crate::ast::FuncKind::Lu => MethodId::MatrixLu,
        crate::ast::FuncKind::Qr => MethodId::MatrixQr,
        crate::ast::FuncKind::Nullspace | crate::ast::FuncKind::Colspace => {
            MethodId::MatrixSubspace
        }
        _ => return None,
    })
}

/// Routes matrix and vector inputs to their methods.
pub(crate) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    if let Some(method) = opts.method() {
        if !super::classify_m4::is_matrix_method(method) {
            return None;
        }
        return Some(match super::classify_m4::m4_conflict(opts) {
            Some(error) => Err(error),
            None => Ok(classification(input, method)),
        });
    }
    let method = detect(input)?;
    Some(match super::classify_m4::m4_conflict(opts) {
        Some(error) => Err(error),
        None => Ok(classification(input, method)),
    })
}

/// Dispatches one matrix or vector plan phase.
pub(crate) fn phase(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::MatrixReduce => reduce(method, current, problem),
        PhaseId::MatrixNullspace => rank_kernel(problem, current),
        PhaseId::MatrixCharPoly => super::matrix_eigen::kernel(problem, current, allow_complex),
        PhaseId::VectorCompute => super::vector::kernel(problem, current),
        _ => Ok(None),
    }
}

fn reduce(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match method {
        MethodId::MatrixArith => arith_kernel(problem, current),
        MethodId::MatrixDet => det_kernel(problem, current),
        MethodId::MatrixInverse => inverse_kernel(problem, current),
        MethodId::MatrixRank => rank_kernel(problem, current),
        MethodId::MatrixLu => super::m4_matrix_decomp::lu_kernel(problem),
        MethodId::MatrixQr => super::m4_matrix_decomp::qr_kernel(problem),
        MethodId::MatrixSubspace => super::m4_matrix_decomp::subspace_kernel(problem),
        _ => Ok(None),
    }
}

/// Dispatches one matrix or vector YAML kernel by name.
pub(crate) fn named_kernel(
    name: &str,
    current: &Expr,
    problem: &Expr,
    allow_complex: bool,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
    Some(match name {
        "matrix_arith_eval" => arith_kernel(problem, current),
        "matrix_det_eval" => det_kernel(problem, current),
        "matrix_inverse_eval" => inverse_kernel(problem, current),
        "matrix_rank_eval" => rank_kernel(problem, current),
        "matrix_eigen_eval" => super::matrix_eigen::kernel(problem, current, allow_complex),
        "vector_ops_eval" => super::vector::kernel(problem, current),
        "matrix_lu_decomp" => super::m4_matrix_decomp::lu_kernel(problem),
        "matrix_qr_decomp" => super::m4_matrix_decomp::qr_kernel(problem),
        "matrix_nullspace" | "matrix_colspace" => super::m4_matrix_decomp::subspace_kernel(problem),
        _ => return None,
    })
}

/// Ordered kernel phases for the matrix and vector methods.
pub(crate) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::MatrixArith | MethodId::MatrixDet | MethodId::MatrixInverse => {
            &[PhaseId::MatrixReduce]
        }
        MethodId::MatrixRank => &[PhaseId::MatrixNullspace],
        MethodId::MatrixEigen => &[PhaseId::MatrixCharPoly],
        MethodId::MatrixLu | MethodId::MatrixQr | MethodId::MatrixSubspace => {
            &[PhaseId::MatrixReduce]
        }
        MethodId::VectorOps => &[PhaseId::VectorCompute],
        _ => return None,
    })
}

fn operand(problem: &Expr, current: &Expr) -> Result<Matrix, Unsupported> {
    if let Some(matrix) = evaluate(current, 0)? {
        return Ok(matrix);
    }
    if let Some(matrix) = evaluate(problem, 0)? {
        return Ok(matrix);
    }
    Err(Unsupported::OutOfScope("matrix_dim_or_nesting"))
}

fn det_operand(problem: &Expr, current: &Expr) -> Result<Matrix, Unsupported> {
    if let Expr::Det(inner) = problem
        && let Some(matrix) = evaluate(inner, 0)?
    {
        return Ok(matrix);
    }
    operand(problem, current)
}

fn inverse_operand(problem: &Expr, current: &Expr) -> Result<Matrix, Unsupported> {
    if let Expr::Pow(base, _) = problem
        && let Expr::Matrix(rows) = base.as_ref()
    {
        return matrix_ops::validate(rows);
    }
    operand(problem, current)
}

fn matrix_expr(matrix: &Matrix) -> Result<Expr, Unsupported> {
    canon(&Expr::Matrix(matrix.clone()))
}

/// Evaluates matrix arithmetic expressions, preserving factor order.
pub(crate) fn arith_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let matrix = operand(problem, current)?;
    let after = matrix_expr(&matrix)?;
    let steps = super::m4_matrix_steps::arith_steps(current, &after)?;
    Ok(super::m4_matrix_steps::assemble(
        steps,
        Some(Answer::Expr(after)),
    ))
}

/// Computes an exact determinant.
pub(crate) fn det_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let matrix = det_operand(problem, current)?;
    let after = canon(&matrix_ops::determinant(&matrix)?)?;
    let steps = super::m4_matrix_steps::det_steps(&matrix, &after)?;
    Ok(super::m4_matrix_steps::assemble(
        steps,
        Some(Answer::Expr(after)),
    ))
}

/// Computes an exact inverse or rejects a singular matrix.
pub(crate) fn inverse_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let matrix = inverse_operand(problem, current)?;
    let inverse = matrix_ops::inverse(&matrix)?;
    let after = matrix_expr(&inverse)?;
    let steps = super::m4_matrix_steps::inverse_steps(&matrix, &inverse)?;
    Ok(super::m4_matrix_steps::assemble(
        steps,
        Some(Answer::Expr(after)),
    ))
}

/// Computes the exact rank by row reduction.
pub(crate) fn rank_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let matrix = operand(problem, current)?;
    let rank = matrix_ops::rank(&matrix)?;
    let value =
        i64::try_from(rank).map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?;
    let steps = super::m4_matrix_steps::rank_steps(&matrix, rank)?;
    Ok(super::m4_matrix_steps::assemble(
        steps,
        Some(Answer::Expr(Expr::int(value))),
    ))
}

const MAX_DEPTH: usize = 64;

enum Product {
    Scalar(Expr),
    Matrix(Matrix),
}

/// Evaluates a matrix-valued expression containing only matrix arithmetic.
pub(crate) fn evaluate(expr: &Expr, depth: usize) -> Result<Option<Matrix>, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Matrix(rows) => matrix_ops::validate(rows).map(Some),
        Expr::Add(items) => fold_add(items, next),
        Expr::Mul(items) => fold_mul(items, next),
        Expr::Pow(base, exponent) => eval_power(base, exponent, next),
        _ => Ok(None),
    }
}

fn fold_add(items: &[Expr], depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let mut total: Option<Matrix> = None;
    for item in items {
        let Some(current) = evaluate(item, depth)? else {
            return Ok(None);
        };
        total = match total {
            None => Some(current),
            Some(left) => Some(matrix_ops::add(&left, &current)?),
        };
    }
    Ok(total)
}

fn fold_mul(items: &[Expr], depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let mut total = Product::Scalar(Expr::int(1));
    for item in items {
        total = match (total, evaluate(item, depth)?) {
            (Product::Scalar(factor), Some(matrix)) => {
                Product::Matrix(matrix_ops::scale(&factor, &matrix))
            }
            (Product::Matrix(left), Some(right)) => {
                Product::Matrix(matrix_ops::multiply(&left, &right)?)
            }
            (Product::Matrix(left), None) => Product::Matrix(matrix_ops::scale(item, &left)),
            (Product::Scalar(left), None) => Product::Scalar(Expr::mul(vec![left, item.clone()])),
        };
    }
    match total {
        Product::Matrix(matrix) => Ok(Some(matrix)),
        Product::Scalar(_) => Ok(None),
    }
}

fn eval_power(base: &Expr, exponent: &Expr, depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let Some(matrix) = evaluate(base, depth)? else {
        return Ok(None);
    };
    let Some(value) = integer_constant(exponent) else {
        return Ok(None);
    };
    if value.unsigned_abs() > u64::from(MAX_MATRIX_POWER) {
        return Err(Unsupported::OutOfScope("matrix_power_budget"));
    }
    matrix_ops::power(&matrix, value).map(Some)
}
