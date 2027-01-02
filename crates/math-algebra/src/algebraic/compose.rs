//! Composed defining polynomials via sparse companion matrices and
//! Faddeev-LeVerrier characteristic polynomials over Q.

use crate::real::{sturm_sequence, sturm_variations};
use crate::{Budget, Enclosure, Error, Poly, Q, Result};
use std::cmp::Ordering;

/// Precomputed Sturm chain for checking strict root isolation across repeated
/// interval refinements without rebuilding the remainder sequence.
pub(super) struct SturmIsolator<'a> {
    poly: &'a Poly,
    chain: Vec<Poly>,
}

impl<'a> SturmIsolator<'a> {
    pub(super) fn new(poly: &'a Poly, b: &mut Budget) -> Result<Self> {
        if poly.is_constant() {
            return Err(Error::Unsupported(
                "expected a nonconstant square-free polynomial",
            ));
        }
        Ok(Self {
            poly,
            chain: sturm_sequence(poly, b)?,
        })
    }

    pub(super) fn unique_sign(
        &self,
        range: &Enclosure,
        b: &mut Budget,
    ) -> Result<Option<Ordering>> {
        let lo = range.lower();
        let hi = range.upper();
        if lo >= hi {
            return Ok(None);
        }
        let before = self.poly.eval(lo, b)?.sign();
        let after = self.poly.eval(hi, b)?.sign();
        if before.is_eq() || after != before.reverse() {
            return Ok(None);
        }
        let left = sturm_variations(&self.chain, lo, b)?;
        let right = sturm_variations(&self.chain, hi, b)?;
        Ok((left.checked_sub(right) == Some(1)).then_some(before))
    }
}

/// Maximum degree of a composed defining polynomial built by exact algebraic
/// arithmetic. Keeps companion-matrix elimination bounded within budgets.
pub(super) const MAX_COMPOSED_DEGREE: usize = 32;

pub(super) type SparseRows = Vec<Vec<(usize, Q)>>;

pub(super) fn check_composed_degree(a: usize, b_deg: usize) -> Result<usize> {
    let dim = a.checked_mul(b_deg).ok_or(Error::Unsupported(
        "composed algebraic degree exceeds limit",
    ))?;
    if dim > MAX_COMPOSED_DEGREE {
        return Err(Error::Unsupported(
            "composed algebraic degree exceeds limit",
        ));
    }
    Ok(dim)
}

fn push_entry(row: &mut Vec<(usize, Q)>, col: usize, val: Q, b: &mut Budget) -> Result<()> {
    if val.is_zero() {
        return Ok(());
    }
    if let Some(pos) = row.iter().position(|(c, _)| *c == col) {
        let sum = row[pos].1.add(&val, b)?;
        if sum.is_zero() {
            row.swap_remove(pos);
        } else {
            row[pos].1 = sum;
        }
    } else {
        row.push((col, val));
    }
    Ok(())
}

/// Companion matrix of a monic polynomial in row-sparse form. Its eigenvalues
/// are the complex roots of `poly` with identical multiplicities.
fn companion_rows(poly: &Poly, b: &mut Budget) -> Result<SparseRows> {
    let degree = poly
        .degree()
        .filter(|&d| d >= 2)
        .ok_or(Error::Invariant("invalid algebraic degree"))?;
    b.work(degree as u64)?;
    b.reserve(degree.saturating_mul(2 * size_of::<(usize, Q)>()))?;
    let mut rows = Vec::with_capacity(degree);
    for i in 0..degree {
        let mut row = Vec::with_capacity(2);
        if i > 0 {
            row.push((i - 1, Q::one()));
        }
        let coeff = poly.coefficient(i).neg();
        push_entry(&mut row, degree - 1, coeff, b)?;
        rows.push(row);
    }
    Ok(rows)
}

/// Sparse Kronecker sum `C_a ⊗ I_n + I_m ⊗ C_b`, whose eigenvalues are all
/// pairwise sums `α + β` of roots of `a` and `b`.
pub(super) fn kronecker_sum(a: &Poly, b_poly: &Poly, b: &mut Budget) -> Result<SparseRows> {
    let ca = companion_rows(a, b)?;
    let cb = companion_rows(b_poly, b)?;
    let (m, n) = (ca.len(), cb.len());
    let dim = check_composed_degree(m, n)?;
    b.reserve(dim.saturating_mul(4 * size_of::<(usize, Q)>()))?;
    let mut rows = Vec::with_capacity(dim);
    for (i, row_a) in ca.iter().enumerate() {
        for (j, row_b) in cb.iter().enumerate() {
            b.work(1)?;
            let mut row = Vec::with_capacity(4);
            for (i2, v) in row_a {
                push_entry(&mut row, i2 * n + j, v.clone(), b)?;
            }
            for (j2, w) in row_b {
                push_entry(&mut row, i * n + j2, w.clone(), b)?;
            }
            rows.push(row);
        }
    }
    Ok(rows)
}

/// Sparse Kronecker product `C_a ⊗ C_b`, whose eigenvalues are all pairwise
/// products `α · β` of roots of `a` and `b`.
pub(super) fn kronecker_product(a: &Poly, b_poly: &Poly, b: &mut Budget) -> Result<SparseRows> {
    let ca = companion_rows(a, b)?;
    let cb = companion_rows(b_poly, b)?;
    let (m, n) = (ca.len(), cb.len());
    let dim = check_composed_degree(m, n)?;
    b.reserve(dim.saturating_mul(4 * size_of::<(usize, Q)>()))?;
    let mut rows = Vec::with_capacity(dim);
    for row_a in &ca {
        for row_b in &cb {
            b.work(1)?;
            let mut row = Vec::with_capacity(4);
            for (i2, v) in row_a {
                for (j2, w) in row_b {
                    push_entry(&mut row, i2 * n + j2, v.mul(w, b)?, b)?;
                }
            }
            rows.push(row);
        }
    }
    Ok(rows)
}

/// Compute `t^exponent mod modulus` by binary exponentiation.
pub(super) fn pow_mod_poly(modulus: &Poly, mut exponent: u64, b: &mut Budget) -> Result<Poly> {
    let mut base = Poly::variable().div_rem(modulus, b)?.1;
    let mut acc = Poly::one();
    while exponent > 0 {
        b.work(1)?;
        if exponent & 1 == 1 {
            acc = acc.mul(&base, b)?.div_rem(modulus, b)?.1;
        }
        exponent >>= 1;
        if exponent > 0 {
            base = base.mul(&base, b)?.div_rem(modulus, b)?.1;
        }
    }
    Ok(acc)
}

fn shift_mod(col: &[Q], modulus: &Poly, b: &mut Budget) -> Result<Vec<Q>> {
    let m = col.len();
    let top = &col[m - 1];
    let mut next = Vec::with_capacity(m);
    next.push(top.mul(&modulus.coefficient(0), b)?.neg());
    for i in 1..m {
        let term = top.mul(&modulus.coefficient(i), b)?;
        next.push(col[i - 1].sub(&term, b)?);
    }
    Ok(next)
}

/// Sparse multiplication matrix of `rem(t)` acting on `Q[t] / (modulus)`.
/// Its eigenvalues are `rem(r)` across all roots `r` of `modulus`.
pub(super) fn mult_matrix_rows(rem: &Poly, modulus: &Poly, b: &mut Budget) -> Result<SparseRows> {
    let m = modulus
        .degree()
        .filter(|&d| d >= 2)
        .ok_or(Error::Invariant("invalid algebraic degree"))?;
    check_composed_degree(m, 1)?;
    b.reserve(m.saturating_mul(m).saturating_mul(size_of::<(usize, Q)>()))?;
    let mut rows = vec![Vec::new(); m];
    let mut col = (0..m).map(|i| rem.coefficient(i)).collect::<Vec<_>>();
    for j in 0..m {
        b.work(m as u64)?;
        for (i, val) in col.iter().enumerate() {
            if !val.is_zero() {
                rows[i].push((j, val.clone()));
            }
        }
        if j + 1 < m {
            col = shift_mod(&col, modulus, b)?;
        }
    }
    Ok(rows)
}

fn dense_from_sparse(rows: &[Vec<(usize, Q)>], b: &mut Budget) -> Result<Vec<Vec<Q>>> {
    let d = rows.len();
    b.reserve(d.saturating_mul(d).saturating_mul(size_of::<Q>()))?;
    let mut out = vec![vec![Q::zero(); d]; d];
    for (i, row) in rows.iter().enumerate() {
        for (j, val) in row {
            out[i][*j] = val.clone();
        }
    }
    Ok(out)
}

fn sparse_mul_dense(
    rows: &[Vec<(usize, Q)>],
    dense: &[Vec<Q>],
    b: &mut Budget,
) -> Result<Vec<Vec<Q>>> {
    let d = rows.len();
    b.reserve(d.saturating_mul(d).saturating_mul(size_of::<Q>()))?;
    let mut out = vec![vec![Q::zero(); d]; d];
    for (i, row) in rows.iter().enumerate() {
        for (k, val) in row {
            let dense_row = &dense[*k];
            for (j, entry) in dense_row.iter().enumerate() {
                if !entry.is_zero() {
                    let prod = val.mul(entry, b)?;
                    out[i][j] = out[i][j].add(&prod, b)?;
                }
            }
        }
    }
    Ok(out)
}

/// Exact monic characteristic polynomial `det(z I - M)` via Faddeev-LeVerrier.
/// Division occurs only by positive integers `1..=d`, so it is unconditionally
/// exact over Q with no pivot failures.
pub(super) fn charpoly_faddeev(rows: &[Vec<(usize, Q)>], b: &mut Budget) -> Result<Poly> {
    let d = rows.len();
    if d == 0 {
        return Err(Error::Invariant("empty companion matrix"));
    }
    b.reserve((d + 1).saturating_mul(size_of::<Q>()))?;
    let mut coeffs = vec![Q::zero(); d + 1];
    coeffs[d] = Q::one();
    let mut b_mat = Vec::new();
    for k in 1..=d {
        b.work(d as u64)?;
        let a_mat = if k == 1 {
            dense_from_sparse(rows, b)?
        } else {
            sparse_mul_dense(rows, &b_mat, b)?
        };
        let mut trace = Q::zero();
        for (i, row) in a_mat.iter().enumerate() {
            trace = trace.add(&row[i], b)?;
        }
        let coeff = trace.neg().div(&Q::from(k as i64), b)?;
        coeffs[d - k] = coeff.clone();
        if k < d {
            b_mat = a_mat;
            for (i, row) in b_mat.iter_mut().enumerate() {
                row[i] = row[i].add(&coeff, b)?;
            }
        }
    }
    Ok(Poly::from_coefficients(coeffs))
}
