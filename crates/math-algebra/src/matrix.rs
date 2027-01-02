//! Exact rational matrix operations with checkable residual witnesses.
//! Producers in this crate confer no trust on their own; verify residuals
//! and pivot minors independently via `math_cert::linear`.

use crate::{
    Budget, Error, Minor, Q, Result, SpanTest,
    columns::charge,
    linear::{Decomposition, decompose, width},
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Nullspace {
    pub rank: usize,
    pub free_indices: Vec<usize>,
    /// Basis vectors for `ker(A)`, one per entry of `free_indices`.
    /// Vector `k` has `1` at `free_indices[k]` and `0` at all other free coordinates.
    pub basis: Vec<Vec<Q>>,
    pub minor: Minor,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatrixInverse {
    /// Exact inverse `X` satisfying `A X = I` and `X A = I`.
    Invertible { inverse: Vec<Vec<Q>> },
    /// Nonzero witness `v` satisfying `A v = 0`, proving singularity.
    Singular { kernel: Vec<Q> },
}

pub fn identity(size: usize, b: &mut Budget) -> Result<Vec<Vec<Q>>> {
    charge(size.saturating_mul(size), b)?;
    let mut out = vec![vec![Q::zero(); size]; size];
    for (i, row) in out.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    Ok(out)
}

pub fn transpose(matrix: &[Vec<Q>], b: &mut Budget) -> Result<Vec<Vec<Q>>> {
    let cols = width(matrix, b)?;
    if matrix.is_empty() || cols == 0 {
        return Ok(vec![Vec::new(); cols]);
    }
    charge(matrix.len().saturating_mul(cols), b)?;
    let mut out = vec![Vec::with_capacity(matrix.len()); cols];
    for row in matrix {
        b.check()?;
        for (j, value) in row.iter().enumerate() {
            b.reserve(value.bits().div_ceil(4))?;
            out[j].push(value.clone());
        }
    }
    Ok(out)
}

pub fn matvec(matrix: &[Vec<Q>], vector: &[Q], b: &mut Budget) -> Result<Vec<Q>> {
    let cols = width(matrix, b)?;
    if cols != vector.len() {
        return Err(Error::Unsupported("incompatible matrix-vector dimensions"));
    }
    charge(matrix.len(), b)?;
    let mut out = Vec::with_capacity(matrix.len());
    for row in matrix {
        b.check()?;
        let mut sum = Q::zero();
        for (a, x) in row.iter().zip(vector) {
            if !a.is_zero() && !x.is_zero() {
                sum = sum.add(&a.mul(x, b)?, b)?;
            } else {
                b.work(1)?;
            }
        }
        out.push(sum);
    }
    Ok(out)
}

pub fn matmul(left: &[Vec<Q>], right: &[Vec<Q>], b: &mut Budget) -> Result<Vec<Vec<Q>>> {
    let k = width(left, b)?;
    let n = width(right, b)?;
    if k != right.len() {
        return Err(Error::Unsupported("incompatible matrix product dimensions"));
    }
    let m = left.len();
    charge(m.saturating_mul(n), b)?;
    let mut out = Vec::with_capacity(m);
    for row in left {
        b.check()?;
        let mut out_row = Vec::with_capacity(n);
        for j in 0..n {
            let mut sum = Q::zero();
            for (l, right_row) in row.iter().zip(right) {
                let r = &right_row[j];
                if !l.is_zero() && !r.is_zero() {
                    sum = sum.add(&l.mul(r, b)?, b)?;
                } else {
                    b.work(1)?;
                }
            }
            out_row.push(sum);
        }
        out.push(out_row);
    }
    Ok(out)
}

/// Exact matrix residual `left * right - target`.
pub fn residual(
    left: &[Vec<Q>],
    right: &[Vec<Q>],
    target: &[Vec<Q>],
    b: &mut Budget,
) -> Result<Vec<Vec<Q>>> {
    let product = matmul(left, right, b)?;
    let n = width(target, b)?;
    if product.len() != target.len() || width(&product, b)? != n {
        return Err(Error::Unsupported("incompatible residual dimensions"));
    }
    let mut diff = Vec::with_capacity(product.len());
    for (p_row, t_row) in product.iter().zip(target) {
        b.check()?;
        let mut row = Vec::with_capacity(n);
        for (a, c) in p_row.iter().zip(t_row) {
            row.push(a.sub(c, b)?);
        }
        diff.push(row);
    }
    Ok(diff)
}

/// Exact rank of a rectangular rational matrix (0 for empty matrices).
pub fn rank(matrix: &[Vec<Q>], b: &mut Budget) -> Result<usize> {
    let n = width(matrix, b)?;
    if matrix.is_empty() || n == 0 {
        return Ok(0);
    }
    Ok(decompose(matrix, n, b)?.pivots.len())
}

/// Complete nullspace basis and rank-certifying pivot minor for a nonempty
/// rectangular rational matrix `A`.
pub fn nullspace(matrix: &[Vec<Q>], b: &mut Budget) -> Result<Nullspace> {
    let n = width(matrix, b)?;
    if matrix.is_empty() || n == 0 {
        return Err(Error::Unsupported("expected a nonempty rectangular matrix"));
    }
    let Decomposition {
        basis,
        pivots,
        free,
    } = decompose(matrix, n, b)?;
    let rank = pivots.len();
    charge(n.saturating_mul(free.len()), b)?;
    let mut free_indices = Vec::with_capacity(free.len());
    let mut vectors = Vec::with_capacity(free.len());
    for (j, relation) in free {
        b.check()?;
        free_indices.push(j);
        let mut vector = vec![Q::zero(); n];
        vector[j] = Q::one();
        for (&pivot_col, coeff) in pivots.iter().zip(relation) {
            vector[pivot_col] = coeff.neg();
        }
        vectors.push(vector);
    }
    let minor = Minor {
        rows: basis.pivot_rows().collect(),
        columns: pivots,
        lu: basis.minor_lu(b)?,
    };
    Ok(Nullspace {
        rank,
        free_indices,
        basis: vectors,
        minor,
    })
}

/// Compute the exact inverse `A^{-1}` of a nonempty square rational matrix,
/// or a nonzero kernel witness `v` with `A v = 0` when `A` is singular.
pub fn inverse(matrix: &[Vec<Q>], b: &mut Budget) -> Result<MatrixInverse> {
    let n = width(matrix, b)?;
    if n == 0 || n != matrix.len() {
        return Err(Error::Unsupported("expected a nonempty square matrix"));
    }
    let Decomposition {
        basis,
        pivots,
        free,
    } = decompose(matrix, n, b)?;
    if let Some((j, relation)) = free.into_iter().next() {
        charge(n, b)?;
        let mut kernel = vec![Q::zero(); n];
        kernel[j] = Q::one();
        for (&pivot_col, coeff) in pivots.iter().zip(relation) {
            kernel[pivot_col] = coeff.neg();
        }
        return Ok(MatrixInverse::Singular { kernel });
    }
    charge(n.saturating_mul(n), b)?;
    let mut inv = vec![vec![Q::zero(); n]; n];
    let mut unit = vec![Q::zero(); n];
    for col in 0..n {
        b.check()?;
        unit[col] = Q::one();
        let SpanTest::InSpan { coefficients } = basis.express(&unit, b)? else {
            return Err(Error::Invariant(
                "full-rank basis failed to span unit vector",
            ));
        };
        unit[col] = Q::zero();
        for (&pivot_col, coeff) in pivots.iter().zip(coefficients) {
            inv[pivot_col][col] = coeff;
        }
    }
    Ok(MatrixInverse::Invertible { inverse: inv })
}
