//! Exact affine solution spaces over Q. The same data describe real
//! solutions when the free coordinates range over the reals.

use crate::{Budget, ColumnBasis, Error, Q, Reduction, Result, SpanTest, columns::charge};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Minor {
    pub rows: Vec<usize>,
    pub columns: Vec<usize>,
    /// Unit-lower L below the diagonal, upper U elsewhere. The selected
    /// square submatrix in the stated row and column order equals L U.
    pub lu: Vec<Vec<Q>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearSolution {
    /// Every point is origin plus a linear combination of the directions.
    /// On the nonpivot coordinates the origin vanishes and the directions
    /// form the identity, with one column per free variable in input order.
    Affine {
        origin: Vec<Q>,
        directions: Vec<Vec<Q>>,
        minor: Minor,
    },
    /// The row functional y satisfies y A = 0 and y b = 1.
    Empty { contradiction: Vec<Q> },
}

/// Reduced row echelon form of the whole input, including a final
/// right-hand side when present. Pivot indices are zero-based.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rref {
    pub matrix: Vec<Vec<Q>>,
    pub pivots: Vec<usize>,
}

pub(crate) struct Decomposition {
    pub(crate) basis: ColumnBasis,
    pub(crate) pivots: Vec<usize>,
    pub(crate) free: Vec<(usize, Vec<Q>)>,
}

pub(crate) fn width(matrix: &[Vec<Q>], b: &mut Budget) -> Result<usize> {
    b.work(matrix.len() as u64)?;
    let n = matrix.first().map_or(0, Vec::len);
    if matrix.iter().any(|r| r.len() != n) {
        return Err(Error::Unsupported("expected rectangular coefficients"));
    }
    Ok(n)
}

pub(crate) fn decompose(matrix: &[Vec<Q>], n: usize, b: &mut Budget) -> Result<Decomposition> {
    let mut basis = ColumnBasis::new(matrix.len(), b)?;
    charge(n, b)?;
    let mut pivots = Vec::new();
    let mut free = Vec::new();
    for j in 0..n {
        charge(matrix.len(), b)?;
        let mut col = Vec::with_capacity(matrix.len());
        for row in matrix {
            b.reserve(row[j].bits().div_ceil(4))?;
            col.push(row[j].clone());
        }
        match basis.push(&col, b)? {
            Reduction::Independent { .. } => pivots.push(j),
            Reduction::Dependent { coefficients } => free.push((j, coefficients)),
        }
    }
    Ok(Decomposition {
        basis,
        pivots,
        free,
    })
}

/// Each dependent column is a combination of earlier pivots. Mapping
/// the pivots to successive unit vectors therefore gives the unique RREF.
pub fn rref(matrix: &[Vec<Q>], b: &mut Budget) -> Result<Rref> {
    let n = width(matrix, b)?;
    b.reserve(matrix.len().saturating_mul(size_of::<Vec<Q>>()))?;
    if n == 0 {
        return Ok(Rref {
            matrix: vec![Vec::new(); matrix.len()],
            pivots: Vec::new(),
        });
    }
    let Decomposition { pivots, free, .. } = decompose(matrix, n, b)?;
    charge(matrix.len().saturating_mul(n), b)?;
    let mut reduced = vec![vec![Q::zero(); n]; matrix.len()];
    for (i, &j) in pivots.iter().enumerate() {
        reduced[i][j] = Q::one();
    }
    for (j, entries) in free {
        b.check()?;
        for (row, v) in reduced.iter_mut().zip(entries) {
            row[j] = v;
        }
    }
    Ok(Rref {
        matrix: reduced,
        pivots,
    })
}

/// Determinant of a rational square matrix, with det([]) = 1.
pub fn determinant(matrix: &[Vec<Q>], b: &mut Budget) -> Result<Q> {
    let n = width(matrix, b)?;
    if n != matrix.len() {
        return Err(Error::Unsupported("expected a square matrix"));
    }
    if n == 0 {
        return Ok(Q::one());
    }
    decompose(matrix, n, b)?.basis.square_determinant(b)
}

/// Solve any nonempty rectangular system A x = b with rational entries.
/// Dimensions are subject to caller resources. Evidence needs separate
/// replay before being trusted.
pub fn solve_linear(matrix: &[Vec<Q>], rhs: &[Q], b: &mut Budget) -> Result<LinearSolution> {
    let n = width(matrix, b)?;
    if n == 0 || rhs.len() != matrix.len() {
        return Err(Error::Unsupported(
            "expected a nonempty rectangular system and matching right-hand side",
        ));
    }
    let Decomposition {
        basis,
        pivots,
        free,
    } = decompose(matrix, n, b)?;
    let coefficients = match basis.express(rhs, b)? {
        SpanTest::Separated { witness } => {
            return Ok(LinearSolution::Empty {
                contradiction: witness,
            });
        }
        SpanTest::InSpan { coefficients } => coefficients,
    };
    charge(n, b)?;
    let mut origin = vec![Q::zero(); n];
    for (&i, x) in pivots.iter().zip(coefficients) {
        origin[i] = x;
    }
    charge(n.saturating_mul(free.len()), b)?;
    let mut directions = Vec::with_capacity(free.len());
    for (j, relation) in free {
        b.check()?;
        let mut vector = vec![Q::zero(); n];
        vector[j] = Q::one();
        for (&i, x) in pivots.iter().zip(relation) {
            vector[i] = x.neg();
        }
        directions.push(vector);
    }
    let minor = Minor {
        rows: basis.pivot_rows().collect(),
        columns: pivots,
        lu: basis.minor_lu(b)?,
    };
    Ok(LinearSolution::Affine {
        origin,
        directions,
        minor,
    })
}
