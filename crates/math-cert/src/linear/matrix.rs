//! Independent residual verification for exact rational matrix products,
//! inverses, singularity witnesses, and complete nullspace bases.

use super::{
    CertError, Limits, Meter, Mode, Program, Q, Result, Row, VERSION, affine, check_minor, dot,
    equal, program, storage, vector,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Operation {
    Product { left: Program, right: Program },
    Inverse { matrix: Program },
    Nullspace { matrix: Program },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub mode: Mode,
    pub operation: Operation,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Report {
    Product {
        matrix: Vec<Vec<String>>,
    },
    Inverse {
        matrix: Vec<Vec<String>>,
    },
    Singular,
    Nullspace {
        rank: usize,
        basis: Vec<Vec<String>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Witness {
    Residual,
    /// Nonzero `v` with `A v = 0`, proving singularity of square `A`.
    Kernel {
        vector: Vec<String>,
    },
    /// Full-rank `r × r` minor `L U = A[rows, columns]` proving `rank(A) >= r`.
    PivotMinor {
        rows: Vec<usize>,
        columns: Vec<usize>,
        lu: Vec<Vec<String>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub report: Report,
    pub witness: Witness,
}

pub fn decode(json: &str) -> Result<Certificate> {
    program::decode(json, "invalid_matrix_certificate")
}

pub fn verify(expected: &Request, proof: &Certificate, limits: Limits) -> Result<()> {
    verify_with(expected, proof, limits, &mut |_, _| Ok(()))
}

/// Replay a matrix certificate against a separately constructed request.
pub fn verify_with(
    expected: &Request,
    proof: &Certificate,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<()> {
    if proof.version != VERSION {
        return Err(CertError::UnsupportedVersion(proof.version));
    }
    if expected != &proof.request {
        return Err(CertError::ClaimMismatch);
    }
    let mut m = Meter {
        limit: limits,
        external: charge,
    };
    verify_operation(&expected.operation, &proof.report, &proof.witness, &mut m)
}

fn verify_operation(
    op: &Operation,
    report: &Report,
    witness: &Witness,
    m: &mut Meter<'_>,
) -> Result<()> {
    match (op, report, witness) {
        (Operation::Product { left, right }, Report::Product { matrix }, Witness::Residual) => {
            verify_product(left, right, matrix, m)
        }
        (Operation::Inverse { matrix }, Report::Inverse { matrix: inv }, Witness::Residual) => {
            verify_inverse(matrix, inv, m)
        }
        (Operation::Inverse { matrix }, Report::Singular, Witness::Kernel { vector: v }) => {
            verify_singular(matrix, v, m)
        }
        (
            Operation::Nullspace { matrix },
            Report::Nullspace { rank, basis },
            Witness::PivotMinor { rows, columns, lu },
        ) => verify_nullspace(matrix, *rank, basis, rows, columns, lu, m),
        _ => Err(CertError::RouteMismatch),
    }
}

fn parse_matrix(
    raw: &[Vec<String>],
    rows: usize,
    cols: usize,
    m: &mut Meter<'_>,
) -> Result<Vec<Vec<Q>>> {
    if raw.len() != rows {
        return Err(CertError::NonCanonicalWitness);
    }
    m.pay(rows, rows.saturating_mul(size_of::<Vec<Q>>()))?;
    raw.iter().map(|row| vector(row, cols, m)).collect()
}

fn verify_product(
    left: &Program,
    right: &Program,
    expected_raw: &[Vec<String>],
    m: &mut Meter<'_>,
) -> Result<()> {
    let a = affine::matrix(left, m)?;
    let b = affine::matrix(right, m)?;
    let k = a[0].len();
    if k != b.len() {
        return Err(CertError::UnsupportedOperator);
    }
    let n = b[0].len();
    let c = parse_matrix(expected_raw, a.len(), n, m)?;
    for (i, a_row) in a.iter().enumerate() {
        for (j, target) in c[i].iter().enumerate() {
            let entry = dot(a_row.iter().zip(b.iter().map(|r| &r[j])), m)?;
            equal(&entry, target)?;
        }
    }
    Ok(())
}

fn verify_inverse(source: &Program, inv_raw: &[Vec<String>], m: &mut Meter<'_>) -> Result<()> {
    let a = affine::matrix(source, m)?;
    let n = a.len();
    if a[0].len() != n {
        return Err(CertError::UnsupportedOperator);
    }
    let x = parse_matrix(inv_raw, n, n, m)?;
    let zero = Q::zero();
    let one = Q::one();
    for (i, a_row) in a.iter().enumerate() {
        for j in 0..n {
            let entry = dot(a_row.iter().zip(x.iter().map(|r| &r[j])), m)?;
            equal(&entry, if i == j { &one } else { &zero })?;
        }
    }
    Ok(())
}

fn verify_singular(source: &Program, kernel_raw: &[String], m: &mut Meter<'_>) -> Result<()> {
    let a = affine::matrix(source, m)?;
    let n = a.len();
    if a[0].len() != n {
        return Err(CertError::UnsupportedOperator);
    }
    let v = vector(kernel_raw, n, m)?;
    if v.iter().all(Q::is_zero) {
        return Err(CertError::CompletenessUnproved);
    }
    let zero = Q::zero();
    for row in &a {
        equal(&dot(row.iter().zip(v.iter()), m)?, &zero)?;
    }
    Ok(())
}

fn verify_nullspace(
    source: &Program,
    rank: usize,
    basis_raw: &[Vec<String>],
    rows: &[usize],
    columns: &[usize],
    lu: &[Vec<String>],
    m: &mut Meter<'_>,
) -> Result<()> {
    let a: Vec<Row> = affine::matrix(source, m)?;
    let n = a[0].len();
    if columns.len() != rank || rank > n || rank > a.len() || basis_raw.len() != n - rank {
        return Err(CertError::CompletenessUnproved);
    }
    let free = check_minor(&a, n, rows, columns, lu, m)?;
    storage(basis_raw.len(), m)?;
    let zero = Q::zero();
    let one = Q::one();
    for (k, raw) in basis_raw.iter().enumerate() {
        let v = vector(raw, n, m)?;
        for (i, &idx) in free.iter().enumerate() {
            equal(&v[idx], if i == k { &one } else { &zero })?;
        }
        for row in &a {
            equal(&dot(v.iter().zip(row.iter()), m)?, &zero)?;
        }
    }
    Ok(())
}
