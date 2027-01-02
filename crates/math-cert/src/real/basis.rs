//! Each disjoint point or sign-changing box supplies at least one root.
//! Equality to the global Sturm count then proves uniqueness and coverage.

use super::{
    Location, Meter, Point, Result, Witness,
    arithmetic::{Interval, P, polynomial, rational, root_count},
    expression::{Candidate, Images},
};
use crate::{CertError, ExactRat as Q};

pub(super) enum CellPos<'a> {
    Rational(&'a Q),
    Root(&'a Q, &'a Q, &'a [Q]),
}

#[derive(Debug)]
enum Position {
    Rational(Q),
    Root(Q, Q, P),
}
#[derive(Debug)]
pub(super) struct Line {
    basis: P,
    cells: Vec<Position>,
    images: Images,
    levels: Vec<Q>,
    scales: Vec<Q>,
    power_relations: Vec<(i64, i64, u32)>,
    quadratics: Vec<Candidate>,
}

/// Count a whole divisor once. Box polynomials are only hints for this
/// decomposition. An overlap with an earlier divisor can leave no exact
/// quotient, in which case every remaining root stays in the final count.
fn count_factor(rest: &mut P, factor: &[Q], m: &mut Meter<'_>) -> Result<usize> {
    if factor.len() <= 1 || factor.len() >= rest.len() {
        return Ok(0);
    }
    let (other, r) = m.divide(rest, factor)?;
    if !r.is_empty() {
        return Ok(0);
    }
    // Even a repeated non-real factor would violate square-freeness.
    m.coefficients(other.len())?;
    m.coefficients(factor.len())?;
    if m.gcd(other.clone(), factor.to_vec())?.len() != 1 {
        return Err(CertError::NonCanonicalWitness);
    }
    *rest = other;
    root_count(factor, Interval::Real, m)
}

// Read bounded hints once, before any conversion or exponentiation.
fn checked_relations(
    relations: &[(i64, i64, u32)],
    m: &mut Meter<'_>,
) -> Result<Vec<(i64, i64, u32)>> {
    if relations.len() > 16
        || !relations.is_sorted_by(|a, b| a < b)
        || relations.iter().any(|&(p, k, q)| {
            !(1..=16).contains(&p.unsigned_abs())
                || !(1..=16).contains(&q)
                || k.unsigned_abs() > 64
                || (p, k, q) == (1, 0, 1)
        })
    {
        return Err(CertError::NonCanonicalWitness);
    }
    m.pay(relations.len(), size_of_val(relations))?;
    Ok(relations.to_vec())
}

impl Line {
    /// Locate every simultaneous zero before elimination. A factor outside
    /// the submitted cover must have no real roots. A free fiber over an
    /// interval or a non-rational point has no certificate in this route.
    pub(super) fn common_points(
        &self,
        p: &[Q],
        valid: &[bool],
        m: &mut Meter<'_>,
    ) -> Result<Vec<Q>> {
        m.pay(valid.len(), 0)?;
        if p.len() == 1 || !valid.iter().any(|ok| *ok) {
            return Ok(vec![]);
        }
        let signs = if p.is_empty() {
            m.pay(valid.len(), valid.len())?;
            vec![0; valid.len()]
        } else {
            let roots = m.square_free(p)?;
            m.coefficients(self.basis.len())?;
            m.coefficients(roots.len())?;
            let covered = m.gcd(self.basis.clone(), roots.clone())?;
            let rest = m.divide(&roots, &covered)?.0;
            if rest.len() > 1 && root_count(&rest, Interval::Real, m)? != 0 {
                return Err(CertError::IncompleteCasePartition);
            }
            self.signs(&covered, m)?
        };
        let mut points = Vec::new();
        for (i, (s, ok)) in signs.into_iter().zip(valid).enumerate() {
            if s != 0 || !ok {
                continue;
            }
            let Some(Position::Rational(r)) = self.cells.get(i).filter(|_| i % 2 == 1) else {
                return Err(CertError::IncompleteCasePartition);
            };
            m.pay(1, 2 * size_of::<Q>())?;
            points.push(r.clone());
        }
        Ok(points)
    }

    pub(super) fn check(witness: &Witness, m: &mut Meter<'_>) -> Result<Self> {
        let basis = polynomial(&witness.basis, m)?;
        let n = witness.points.len();
        if n >= basis.len() {
            return Err(CertError::CompletenessUnproved);
        }
        m.pay(n + 1, (2 * n + 1).saturating_mul(size_of::<Position>()))?;
        m.coefficients(basis.len())?;
        let mut rest = basis.clone();
        let mut count = 0;
        let mut cells = Vec::with_capacity(2 * n + 1);
        let mut prev: Option<Q> = None;
        for point in &witness.points {
            let (lo, hi, position) = match point {
                Point::Rational { value } => {
                    let q = rational(value, m)?;
                    if m.eval(&basis, &q)? != 0 {
                        return Err(CertError::ConclusionMismatch);
                    }
                    count += count_factor(&mut rest, &[q.neg(), Q::one()], m)?;
                    (q.clone(), q.clone(), Position::Rational(q))
                }
                Point::Isolated {
                    lower,
                    upper,
                    polynomial: factor,
                } => {
                    let (lo, hi) = (rational(lower, m)?, rational(upper, m)?);
                    let factor = polynomial(factor, m)?;
                    m.divides(&basis, &factor)?;
                    if lo >= hi
                        || m.eval(&basis, &lo)? * m.eval(&basis, &hi)? != -1
                        || m.eval(&factor, &lo)? * m.eval(&factor, &hi)? != -1
                    {
                        return Err(CertError::CompletenessUnproved);
                    }
                    count += count_factor(&mut rest, &factor, m)?;
                    (lo.clone(), hi.clone(), Position::Root(lo, hi, factor))
                }
            };
            if prev.as_ref().is_some_and(|x| *x >= lo) {
                return Err(CertError::NonCanonicalWitness);
            }
            let sample = interior(prev.as_ref(), Some(&lo), m)?;
            cells.push(Position::Rational(sample));
            cells.push(position);
            prev = Some(hi);
        }
        if count + root_count(&rest, Interval::Real, m)? != n {
            return Err(CertError::CompletenessUnproved);
        }
        cells.push(Position::Rational(interior(prev.as_ref(), None, m)?));
        Ok(Self {
            basis,
            cells,
            images: Images::check(&witness.power_images, m)?,
            levels: super::expression::coordinates(&witness.levels, 256, m)?,
            scales: super::expression::coordinates(&witness.scales, 16, m)?,
            power_relations: checked_relations(&witness.power_relations, m)?,
            quadratics: Candidate::read(&witness.quadratics, m)?,
        })
    }

    pub(super) fn basis_poly(&self) -> &[Q] {
        &self.basis
    }

    pub(super) fn cell_pos(&self, index: usize) -> Option<CellPos<'_>> {
        self.cells.get(index).map(|p| match p {
            Position::Rational(q) => CellPos::Rational(q),
            Position::Root(lo, hi, fac) => CellPos::Root(lo, hi, fac),
        })
    }

    pub(super) fn locations(&self) -> impl Iterator<Item = Location> + '_ {
        self.cells.iter().enumerate().map(|(i, p)| match p {
            Position::Rational(q) if i % 2 == 0 => Location::Interior {
                sample: q.canonical(),
            },
            _ => Location::Boundary { index: i / 2 },
        })
    }
}

pub(super) trait SignDomain {
    fn levels(&self) -> &[Q] {
        &[]
    }
    fn power_relations(&self) -> &[(i64, i64, u32)] {
        &[]
    }
    fn quadratics(&self) -> &[Candidate] {
        &[]
    }
    fn scales(&self) -> &[Q] {
        &[]
    }
    fn power_images(&self) -> Option<&Images> {
        None
    }
    fn len(&self) -> usize;
    fn signs(&self, p: &[Q], m: &mut Meter<'_>) -> Result<Vec<i8>>;
    /// Exact sign of `num(x)/den(x) - value` at cell `index` where `den_sign = sign(den(x)) != 0`.
    fn compare_rational_at(
        &self,
        index: usize,
        num: &[Q],
        den: &[Q],
        den_sign: i8,
        value: &Q,
        m: &mut Meter<'_>,
    ) -> Result<i8>;
}

impl SignDomain for Line {
    fn levels(&self) -> &[Q] {
        &self.levels
    }
    fn power_relations(&self) -> &[(i64, i64, u32)] {
        &self.power_relations
    }
    fn quadratics(&self) -> &[Candidate] {
        &self.quadratics
    }
    fn scales(&self) -> &[Q] {
        &self.scales
    }
    fn power_images(&self) -> Option<&Images> {
        Some(&self.images)
    }
    fn len(&self) -> usize {
        self.cells.len()
    }

    /// Every zero of p is a zero of the basis. At an isolated algebraic
    /// point, the square-free part detects even-multiplicity zeros as well.
    fn signs(&self, p: &[Q], m: &mut Meter<'_>) -> Result<Vec<i8>> {
        m.pay(self.len(), self.len())?;
        if p.len() <= 1 {
            return Ok(vec![p.first().map_or(0, Q::sign_i8); self.len()]);
        }
        let distinct = m.square_free(p)?;
        m.divides(&self.basis, &distinct)?;
        self.cells
            .iter()
            .map(|cell| match cell {
                Position::Rational(q) => m.eval(p, q),
                Position::Root(a, b, _) => {
                    let crossing = m.eval(&distinct, a)? != m.eval(&distinct, b)?;
                    if crossing { Ok(0) } else { m.eval(p, a) }
                }
            })
            .collect()
    }

    fn compare_rational_at(
        &self,
        index: usize,
        num: &[Q],
        den: &[Q],
        den_sign: i8,
        value: &Q,
        m: &mut Meter<'_>,
    ) -> Result<i8> {
        if den_sign != -1 && den_sign != 1 {
            return Err(CertError::CompletenessUnproved);
        }
        let scaled = m.product(den, &super::arithmetic::constant(value.clone()))?;
        let diff = m.combine(num, &scaled, true)?;
        if diff.len() <= 1 {
            return Ok(diff.first().map_or(0, Q::sign_i8) * den_sign);
        }
        let cell = self.cells.get(index).ok_or(CertError::InvalidTargetArity)?;
        match cell {
            Position::Rational(q) => Ok(m.eval(&diff, q)? * den_sign),
            Position::Root(lo, hi, factor) => {
                match super::arithmetic::tarski(factor, Some(&diff), Interval::Open(lo, hi), m)? {
                    s @ -1..=1 => Ok((s as i8) * den_sign),
                    _ => Err(CertError::CompletenessUnproved),
                }
            }
        }
    }
}

fn interior(a: Option<&Q>, b: Option<&Q>, m: &mut Meter<'_>) -> Result<Q> {
    m.pay(4, 4 * size_of::<Q>())?;
    if a.is_none_or(|x| x.sign_i8() < 0) && b.is_none_or(|x| x.sign_i8() > 0) {
        return Ok(Q::zero());
    }
    let bits = m.bits();
    match (a, b) {
        (Some(lo), Some(hi)) => lo
            .checked_add(hi, bits)?
            .checked_div(&Q::one().checked_add(&Q::one(), bits)?, bits),
        (Some(lo), None) => lo.checked_add(&Q::one(), bits),
        (None, Some(hi)) => hi.checked_sub(&Q::one(), bits),
        (None, None) => Ok(Q::zero()),
    }
}
