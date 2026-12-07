//! Exact characteristic polynomial, eigenvalue and eigenvector kernel.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, EigenPair, EigenResult, Expr, MatrixCheckKind, Obligation, Opts, RelOp, StepDetail,
    StepKind, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::factor::{Factor, factor_unipoly};
use crate::poly::unipoly::UniPoly;

use super::kernels::KernelOutcome;
use super::matrix_ops::{self, Matrix};

const UNSUPPORTED: &str = "eigen_irreducible_charpoly_deg_gt_2";

fn unsupported() -> Unsupported {
    Unsupported::OutOfScope(UNSUPPORTED)
}

fn arithmetic() -> Unsupported {
    Unsupported::OutOfScope("eigen_characteristic_polynomial")
}

fn variable() -> SymbolId {
    SymbolId::new("lambda")
}

fn matrix_operand(problem: &Expr, current: &Expr) -> Result<Matrix, Unsupported> {
    if let Some(matrix) = super::matrix::evaluate(current, 0)? {
        return Ok(matrix);
    }
    if let Some(matrix) = super::matrix::evaluate(problem, 0)? {
        return Ok(matrix);
    }
    Err(Unsupported::OutOfScope("matrix_dim_or_nesting"))
}

fn characteristic(matrix: &Matrix) -> Result<Expr, Unsupported> {
    let symbol = Expr::Symbol(variable());
    let mut shifted = matrix.clone();
    for (index, row) in shifted.iter_mut().enumerate() {
        let diagonal = Expr::add(vec![
            row[index].clone(),
            Expr::mul(vec![Expr::int(-1), symbol.clone()]),
        ]);
        row[index] = diagonal;
    }
    canon(&matrix_ops::determinant(&shifted)?)
}

fn rat(value: &Rat) -> Expr {
    crate::canon::eval::rat_to_expr(value)
}

fn divide(numerator: &Rat, denominator: &Rat) -> Result<Rat, Unsupported> {
    numerator.checked_div(denominator).map_err(|_| arithmetic())
}

fn real_root(
    coefficient: &Rat,
    square: &QuadSurd,
    denominator: &QuadSurd,
) -> Result<Expr, Unsupported> {
    let value = QuadSurd::from_rat(&coefficient.neg_val())
        .checked_add(square)?
        .checked_div(denominator)?;
    Ok(value.to_expr())
}

fn complex_root(
    coefficient: &Rat,
    square: &QuadSurd,
    denominator: &QuadSurd,
) -> Result<(Expr, Expr), Unsupported> {
    let real = QuadSurd::from_rat(&coefficient.neg_val()).checked_div(denominator)?;
    let imaginary = square.checked_div(denominator)?;
    let plus = super::complex::complex_expr(&real, &imaginary);
    let minus = super::complex::complex_expr(&real, &super::complex::neg_surd(&imaginary)?);
    Ok((plus, minus))
}

fn quadratic_roots(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    allow_complex: bool,
) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let squared = b.checked_mul(b).map_err(|_| arithmetic())?;
    let product = a.checked_mul(c).map_err(|_| arithmetic())?;
    let four_ac = product
        .checked_mul(&Rat::from_i64(4))
        .map_err(|_| arithmetic())?;
    let discriminant = squared.checked_sub(&four_ac).map_err(|_| arithmetic())?;
    let denominator =
        QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).map_err(|_| arithmetic())?);
    if discriminant.is_zero() {
        return Ok(vec![(
            real_root(b, &QuadSurd::from_rat(&Rat::zero()), &denominator)?,
            2,
        )]);
    }
    if discriminant.is_negative() {
        if !allow_complex {
            return Err(Unsupported::OutOfScope(
                "complex_eigenvalues_require_allow_complex",
            ));
        }
        let square = QuadSurd::from_sqrt_rat(&discriminant.neg_val())?;
        let (plus, minus) = complex_root(b, &square, &denominator)?;
        return Ok(vec![(plus, 1), (minus, 1)]);
    }
    let square = QuadSurd::from_sqrt_rat(&discriminant)?;
    let plus = real_root(b, &square, &denominator)?;
    let negated = QuadSurd::from_rat(&Rat::zero()).checked_sub(&square)?;
    let minus = real_root(b, &negated, &denominator)?;
    Ok(vec![(plus, 1), (minus, 1)])
}

fn factor_roots(factor: &Factor, allow_complex: bool) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let degree = factor.poly.degree().unwrap_or(0);
    let multiplicity = u8::try_from(factor.multiplicity)
        .map_err(|_| Unsupported::OutOfScope("eigen_multiplicity_out_of_range"))?;
    if degree >= 3 {
        return Err(unsupported());
    }
    if degree == 0 {
        return Ok(Vec::new());
    }
    if degree == 1 {
        let root = divide(&factor.poly.coeff(0).neg_val(), &factor.poly.coeff(1))?;
        return Ok(vec![(canon(&rat(&root))?, multiplicity)]);
    }
    let roots = quadratic_roots(
        &factor.poly.coeff(2),
        &factor.poly.coeff(1),
        &factor.poly.coeff(0),
        allow_complex,
    )?;
    let mut pairs = Vec::new();
    for (root, root_multiplicity) in roots {
        let combined = root_multiplicity
            .checked_mul(multiplicity)
            .ok_or(Unsupported::OutOfScope("eigen_multiplicity_out_of_range"))?;
        pairs.push((canon(&root)?, combined));
    }
    Ok(pairs)
}

fn shifted(matrix: &Matrix, eigenvalue: &Expr) -> Matrix {
    matrix
        .iter()
        .enumerate()
        .map(|(row, cells)| {
            cells
                .iter()
                .enumerate()
                .map(|(column, cell)| {
                    if row == column {
                        Expr::add(vec![
                            cell.clone(),
                            Expr::mul(vec![Expr::int(-1), eigenvalue.clone()]),
                        ])
                    } else {
                        cell.clone()
                    }
                })
                .collect()
        })
        .collect()
}

fn pivot_columns(reduced: &Matrix, width: usize) -> Result<Vec<usize>, Unsupported> {
    let mut pivots = Vec::new();
    for row in reduced {
        let mut found = None;
        for (column, cell) in row.iter().enumerate().take(width) {
            if !matrix_ops::is_zero(cell)? {
                found = Some(column);
                break;
            }
        }
        match found {
            Some(column) => pivots.push(column),
            None => break,
        }
    }
    Ok(pivots)
}

fn free_vector(reduced: &Matrix, pivots: &[usize], free: usize, size: usize) -> Vec<Expr> {
    let mut vector = vec![Expr::int(0); size];
    vector[free] = Expr::int(1);
    for (row, pivot) in pivots.iter().enumerate() {
        vector[*pivot] = Expr::mul(vec![Expr::int(-1), reduced[row][free].clone()]);
    }
    vector
}

fn normalize(mut vector: Vec<Expr>) -> Result<Vec<Expr>, Unsupported> {
    let mut first = None;
    for value in &vector {
        if !matrix_ops::is_zero(value)? {
            first = Some(value.clone());
            break;
        }
    }
    let Some(first) = first else {
        return Ok(vector);
    };
    let inverse = Expr::pow(first, Expr::int(-1));
    for value in &mut vector {
        *value = canon(&Expr::mul(vec![value.clone(), inverse.clone()]))?;
    }
    Ok(vector)
}

fn nullspace(matrix: &Matrix, eigenvalue: &Expr) -> Result<Vec<Vec<Expr>>, Unsupported> {
    let size = matrix.len();
    let reduced = matrix_ops::rref(&shifted(matrix, eigenvalue))?;
    let pivots = pivot_columns(&reduced, size)?;
    let mut vectors = Vec::new();
    for free in 0..size {
        if pivots.contains(&free) {
            continue;
        }
        vectors.push(normalize(free_vector(&reduced, &pivots, free, size))?);
    }
    vectors.sort();
    Ok(vectors)
}

fn pairs_for(matrix: &Matrix, roots: &[(Expr, u8)]) -> Result<Vec<EigenPair>, Unsupported> {
    let mut pairs = Vec::new();
    for (eigenvalue, multiplicity) in roots {
        pairs.push(EigenPair {
            eigenvalue: eigenvalue.clone(),
            multiplicity: *multiplicity,
            eigenvectors: nullspace(matrix, eigenvalue)?,
        });
    }
    Ok(pairs)
}

/// Solves `det(A - lambda I) = 0` as a compact verified sub-proof.
fn char_proof(allow_complex: bool, equation: &Expr) -> Option<SubProof> {
    let var = variable();
    let opts = Opts::new()
        .with_target_var(var.clone())
        .with_allow_complex(allow_complex);
    let solved = super::solve(equation, &opts).ok()?;
    Some(SubProof {
        role: SubProofRole::EigenCharPoly,
        problem: solved.problem,
        method: solved.method,
        target_vars: vec![var],
        domain: solved.domain,
        steps: solved.steps,
        answer: solved.answer,
        confidence: solved.confidence,
    })
}

/// Computes the exact eigendecomposition when the characteristic polynomial
/// splits into linear and quadratic factors.
pub(crate) fn kernel(
    problem: &Expr,
    current: &Expr,
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let matrix = matrix_operand(problem, current)?;
    matrix_ops::square(&matrix)?;
    let char_poly = characteristic(&matrix)?;
    let Some(poly) = UniPoly::from_expr(&char_poly, &variable())? else {
        return Err(arithmetic());
    };
    let factorization = factor_unipoly(&poly)?;
    let mut roots = Vec::new();
    for factor in &factorization.factors {
        roots.extend(factor_roots(factor, allow_complex)?);
    }
    let mut pairs = pairs_for(&matrix, &roots)?;
    pairs.sort_by(|left, right| left.eigenvalue.cmp(&right.eigenvalue));
    let answer = Answer::Eigen(EigenResult {
        char_poly: char_poly.clone(),
        pairs,
    });
    let equation = Expr::rel(RelOp::Eq, char_poly.clone(), Expr::int(0));
    if let Some(proof) = char_proof(allow_complex, &equation) {
        let mut first = super::m4_matrix_steps::step(
            current.clone(),
            Obligation::ExprIdentity,
            StepKind::Conclusion,
            "matrix_eigen_charpoly",
        );
        first.args = vec![char_poly];
        first.detail = Some(StepDetail::SubProof(Box::new(proof)));
        let last = super::m4_matrix_steps::step(
            equation,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Eigen,
            },
            StepKind::Conclusion,
            "matrix_eigen_eval",
        );
        return Ok(super::m4_matrix_steps::assemble(
            vec![first, last],
            Some(answer),
        ));
    }
    let after = canon(&Expr::Matrix(matrix))?;
    let mut single = super::m4_matrix_steps::step(
        after,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Eigen,
        },
        StepKind::Conclusion,
        "matrix_eigen_eval",
    );
    single.args = vec![char_poly];
    Ok(super::m4_matrix_steps::assemble(vec![single], Some(answer)))
}
