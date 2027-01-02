//! Independent, exact replay of real affine spaces and contradictions.
//!
//! The request binds the source program and variable order. We recompute its
//! coefficients, check all equations and require a nonsingular pivot minor
//! to exclude any missing directions. We never perform a pivot search here.

mod affine;
pub mod matrix;

pub use crate::program::{Limits, Mode, Op, Program, Term};
use crate::{
    CertError, ExactRat as Q,
    program::{self, Meter},
};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

type Result<T> = std::result::Result<T, CertError>;
type Row = Arc<[Q]>;

pub const VERSION: u32 = 2;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub mode: Mode,
    pub variables: Vec<String>,
    /// An equation, a system of equations, or the augmented matrix [A | b].
    pub input: Program,
}
impl Request {
    /// Positive column indices, with zero reserved for the constant.
    pub(crate) fn indices(
        &self,
        m: &mut Meter<'_>,
    ) -> Result<std::collections::BTreeMap<&str, usize>> {
        use std::collections::BTreeMap;
        let n = self.variables.len();
        if n == 0 {
            return Err(CertError::InvalidTargetArity);
        }
        m.pay(n, n.saturating_mul(64))?;
        let mut names = BTreeMap::new();
        for (i, s) in self.variables.iter().enumerate() {
            m.pay(s.len(), 0)?;
            if s.is_empty() || names.insert(s.as_str(), i + 1).is_some() {
                return Err(CertError::InvalidTargetArity);
            }
        }

        Ok(names)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Report {
    Empty,
    /// All solutions are origin plus a real linear combination of directions.
    Affine {
        origin: Vec<String>,
        directions: Vec<Vec<String>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Witness {
    /// y A = 0 and y b = 1.
    Contradiction { weights: Vec<String> },
    /// Selected rows and increasing pivot columns. Packed L below its
    /// implicit unit diagonal, U on and above the diagonal.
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
    program::decode(json, "invalid_linear_certificate")
}

pub fn verify(expected: &Request, proof: &Certificate, limits: Limits) -> Result<()> {
    verify_with(expected, proof, limits, &mut |_, _| Ok(()))
}

/// Replay against a question obtained separately from the evidence.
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
    verify_components(expected, &proof.report, &proof.witness, &mut m).map(|_| ())
}

/// Return exactly the free columns justified by the rank witness.
/// A contradiction has no free parameters.
pub(crate) fn verify_components(
    expected: &Request,
    report: &Report,
    witness: &Witness,
    m: &mut Meter<'_>,
) -> Result<Vec<usize>> {
    let n = expected.variables.len();
    let a = affine::rows(expected, m)?;
    match (report, witness) {
        (Report::Empty, Witness::Contradiction { weights }) => {
            let y = vector(weights, a.len(), m)?;
            for j in 0..=n {
                let v = dot(y.iter().zip(a.iter().map(|row| &row[j])), m)?;
                equal(&v, &if j == n { Q::one() } else { Q::zero() })?;
            }
            Ok(vec![])
        }
        (Report::Affine { origin, directions }, Witness::PivotMinor { rows, columns, lu }) => {
            let r = columns.len();
            if r > n || r > a.len() || directions.len() != n - r {
                return Err(CertError::CompletenessUnproved);
            }
            let free = check_minor(&a, n, rows, columns, lu, m)?;
            check_vector(&a, &free, &vector(origin, n, m)?, None, m)?;
            for (i, d) in directions.iter().enumerate() {
                check_vector(&a, &free, &vector(d, n, m)?, Some(i), m)?;
            }
            Ok(free)
        }
        _ => Err(CertError::RouteMismatch),
    }
}

fn equal(actual: &Q, expected: &Q) -> Result<()> {
    if actual != expected {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn vector(v: &[String], len: usize, m: &mut Meter<'_>) -> Result<Vec<Q>> {
    if v.len() != len {
        return Err(CertError::NonCanonicalWitness);
    }
    storage(len, m)?;
    v.iter().map(|x| program::rational(x, m)).collect()
}

fn storage(n: usize, m: &mut Meter<'_>) -> Result<()> {
    m.pay(n, n.saturating_mul(size_of::<Q>()))
}

// Charge from operand widths before allocating arithmetic temporaries.
fn arithmetic(x: &Q, y: &Q, m: &mut Meter<'_>) -> Result<()> {
    let bits = usize::try_from(x.width().saturating_add(y.width()))
        .map_err(|_| CertError::BudgetExceeded("coefficient"))?;
    m.pay(1 + bits / 128, bits.div_ceil(4))
}

fn dot<'a>(pairs: impl Iterator<Item = (&'a Q, &'a Q)>, m: &mut Meter<'_>) -> Result<Q> {
    let mut sum = Q::zero();
    for (x, y) in pairs {
        if x.is_zero() || y.is_zero() {
            m.pay(1, 0)?;
            continue;
        }
        arithmetic(x, y, m)?;
        let term = x.checked_mul(y, m.bits())?;
        arithmetic(&sum, &term, m)?;
        sum = sum.checked_add(&term, m.bits())?;
    }
    Ok(sum)
}

// The selected rows can be permuted. The order of the remaining columns
// determines the canonical coordinates of the free parameter vector.
fn check_minor(
    a: &[Row],
    n: usize,
    rows: &[usize],
    columns: &[usize],
    packed: &[Vec<String>],
    m: &mut Meter<'_>,
) -> Result<Vec<usize>> {
    let r = columns.len();
    if rows.len() != r || packed.len() != r || columns.windows(2).any(|p| p[0] >= p[1]) {
        return Err(CertError::NonCanonicalWitness);
    }
    m.pay(
        a.len() + n,
        (a.len() + n).saturating_mul(size_of::<usize>() + 1),
    )?;
    let mut used = vec![false; a.len()];
    let mut pivot = vec![false; n];
    for (&i, &j) in rows.iter().zip(columns) {
        if i >= a.len() || used[i] || j >= n {
            return Err(CertError::NonCanonicalWitness);
        }
        used[i] = true;
        pivot[j] = true;
    }
    m.pay(r, r.saturating_mul(size_of::<Vec<Q>>()))?;
    let lu = packed
        .iter()
        .map(|row| vector(row, r, m))
        .collect::<Result<Vec<_>>>()?;
    let one = Q::one();
    for (i, &ri) in rows.iter().enumerate() {
        if lu[i][i].is_zero() {
            return Err(CertError::CompletenessUnproved);
        }
        for (j, &cj) in columns.iter().enumerate() {
            let terms = (0..=i.min(j)).map(|k| {
                let l = if i == k { &one } else { &lu[i][k] };
                (l, &lu[k][j])
            });
            equal(&dot(terms, m)?, &a[ri][cj])?;
        }
    }
    Ok((0..n).filter(|&j| !pivot[j]).collect())
}

fn check_vector(
    a: &[Row],
    free: &[usize],
    v: &[Q],
    parameter: Option<usize>,
    m: &mut Meter<'_>,
) -> Result<()> {
    let zero = Q::zero();
    let one = Q::one();
    for (i, &index) in free.iter().enumerate() {
        equal(&v[index], if Some(i) == parameter { &one } else { &zero })?;
    }
    for row in a {
        let expected = if parameter.is_none() {
            &row[v.len()]
        } else {
            &zero
        };
        equal(&dot(v.iter().zip(row.iter()), m)?, expected)?;
    }
    Ok(())
}
