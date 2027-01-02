//! Root isolation for the union of all sign boundaries.
//!
//! Each coprime part contributes its own Sturm variations. Replay independently
//! checks the global count on the product and every isolating interval.

use crate::{Error, Poly, Q, Result};
use math_kernel::Budget;
use std::{cmp::Ordering, collections::BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Boundary {
    Exact(Q),
    /// The monic polynomial divides the basis and need not be irreducible.
    Isolated {
        lower: Q,
        upper: Q,
        polynomial: Poly,
    },
}

impl Boundary {
    pub fn lower(&self) -> &Q {
        match self {
            Self::Exact(q) | Self::Isolated { lower: q, .. } => q,
        }
    }
    pub fn upper(&self) -> &Q {
        match self {
            Self::Exact(q) | Self::Isolated { upper: q, .. } => q,
        }
    }
}

/// Evidence for the image of the nonzero roots of a square-free polynomial
/// under t -> t^index. Separators live on the positive t axis.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PowerImage {
    pub index: u32,
    pub source: Poly,
    pub image: Poly,
    pub separators: Vec<Q>,
}

/// A proposed value a + b sqrt(d), optionally raised to a rational power
/// for use as a positive base. The checker verifies each use separately.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct QuadraticHint {
    pub a: Q,
    pub b: Q,
    pub d: i64,
    pub power: Option<(i64, u32)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Partition {
    /// Suggested (p,k,q) for relations between logarithm arguments or bases.
    pub power_relations: Vec<(i64, i64, u32)>,
    pub quadratics: Vec<QuadraticHint>,
    pub power_images: Vec<PowerImage>,
    /// Distinct proposed root levels and labels of open gaps between consecutive powers.
    pub levels: Vec<Q>,
    /// Proposed exponent multipliers and ratios of powers of a common quadratic base.
    pub scales: Vec<Q>,
    pub basis: Poly,
    pub roots: Vec<Boundary>,
}

impl Partition {
    /// Build a square-free multiple by successive least common multiples.
    pub fn isolate<'a>(polys: impl IntoIterator<Item = &'a Poly>, b: &mut Budget) -> Result<Self> {
        let mut basis = Poly::one();
        let mut chains = Vec::new();
        let mut factors = BTreeSet::new();
        let mut rational = BTreeSet::new();
        for p in polys {
            b.work(1)?;
            if p.is_constant() {
                continue;
            }
            let reduced = p.square_free(b)?;
            if factors.contains(&reduced) {
                continue;
            }
            let common = basis.gcd(&reduced, b)?;
            let fresh = reduced.exact_div(&common, b)?;
            // The input is square-free here. Removing the gcd leaves
            // exactly the roots absent from the previous product.
            if !fresh.is_constant() {
                chains.push(Sturm::sequence(&fresh, b)?);
                basis = basis.mul(&fresh, b)?;
            }
            known_roots(&reduced, &mut rational, b)?;
            known_roots(&common, &mut rational, b)?;
            known_roots(&fresh, &mut rational, b)?;
            b.reserve(128)?;
            factors.insert(reduced);
        }
        let roots = if basis.is_constant() {
            vec![]
        } else {
            let chain = Sturm {
                basis: &basis,
                chains,
            };
            let bound = root_bound(&factors, b)?;
            let mut roots = chain.separate(bound, &mut rational, &factors, b)?;
            reduce_definitions(&mut roots, b)?;
            roots
        };
        Ok(Self {
            basis,
            roots,
            power_images: Vec::new(),
            levels: Vec::new(),
            scales: Vec::new(),
            power_relations: Vec::new(),
            quadratics: Vec::new(),
        })
    }
}

pub(crate) fn known_roots(p: &Poly, out: &mut BTreeSet<Q>, b: &mut Budget) -> Result<()> {
    match p.coefficients() {
        [c, d] => {
            out.insert(c.neg().div(d, b)?);
        }
        [c, d, a] => {
            let discriminant = d.mul(d, b)?.sub(&Q::from(4).mul(a, b)?.mul(c, b)?, b)?;
            if let Some(s) = discriminant.exact_sqrt(b)? {
                let twice = Q::from(2).mul(a, b)?;
                out.insert(s.sub(d, b)?.div(&twice, b)?);
                out.insert(s.neg().sub(d, b)?.div(&twice, b)?);
            }
        }
        _ => {}
    }
    Ok(())
}

/// Dyadic form of the Fujiwara bound. Coefficients arrive in descending
/// degree, excluding the lead. The shift bounds division by the lead.
/// With |a_(n-k)/a_n| <= 2^(k*e), at |x| >= 2^(e+1) the lower terms
/// divided by the leading term sum in magnitude to at most 1/2+...+1/2^n < 1.
fn radius<'a>(terms: impl Iterator<Item = &'a Q>, shift: i128) -> Option<i128> {
    terms
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .map(|(i, c)| {
            let power = c.upper_exponent() + shift;
            1 - (-power).div_euclid(i as i128 + 1)
        })
        .max()
}

fn dyadic(power: i128, b: &mut Budget) -> Result<Q> {
    let power = i64::try_from(power).map_err(|_| math_kernel::Resource::IntegerBits)?;
    Q::from(2).pow(power, b)
}

/// Each root of the basis belongs to at least one monic factor.
fn root_bound(factors: &BTreeSet<Poly>, b: &mut Budget) -> Result<Q> {
    let mut exponent = None;
    for p in factors {
        b.work(p.coefficients().len() as u64)?;
        exponent = exponent.max(radius(p.coefficients().iter().rev().skip(1), 0));
    }
    dyadic(exponent.unwrap_or(0), b)
}

struct Sturm<'a> {
    basis: &'a Poly,
    chains: Vec<Vec<Poly>>,
}

#[derive(Clone)]
struct End {
    value: Q,
    changes: usize,
}

pub(crate) fn sturm_sequence(p: &Poly, b: &mut Budget) -> Result<Vec<Poly>> {
    b.reserve(2 * size_of::<Vec<Poly>>())?;
    let mut a = p.clone();
    let mut d = p.derivative(b)?;
    let mut chain = vec![a.clone()];
    while !d.is_zero() {
        b.reserve(2 * size_of::<Poly>())?;
        chain.push(d.clone());
        let (_, r) = a.div_rem(&d, b)?;
        a = d;
        d = r.neg(b)?;
        if let Some(lead) = d.leading() {
            d = d.scale(&Q::one().div(&lead.abs(), b)?, b)?;
        }
    }
    Ok(chain)
}

pub(crate) fn sturm_variations(chain: &[Poly], value: &Q, b: &mut Budget) -> Result<usize> {
    let mut changes = 0;
    let mut last = Ordering::Equal;
    for p in chain {
        let sign = p.eval(value, b)?.sign();
        if sign != Ordering::Equal {
            if last != Ordering::Equal && last != sign {
                changes += 1;
            }
            last = sign;
        }
    }
    Ok(changes)
}

impl Sturm<'_> {
    fn sequence(p: &Poly, b: &mut Budget) -> Result<Vec<Poly>> {
        sturm_sequence(p, b)
    }

    fn endpoint(&self, value: Q, b: &mut Budget) -> Result<End> {
        // A drop in the sum counts each distinct root once. No variation
        // crosses a chain boundary, including when a remainder vanishes.
        let mut changes = 0;
        for chain in &self.chains {
            changes += sturm_variations(chain, &value, b)?;
        }
        Ok(End { value, changes })
    }
    fn split(&self, lo: &End, hi: &End, known: &mut BTreeSet<Q>, b: &mut Budget) -> Result<End> {
        let mut mid = lo.value.midpoint(&hi.value, b)?;
        // Never feed a root as an endpoint to the variation count.
        while self.basis.eval(&mid, b)?.is_zero() {
            b.reserve(128)?;
            known.insert(mid.clone());
            mid = lo.value.midpoint(&mid, b)?;
        }
        self.endpoint(mid, b)
    }

    fn separate(
        &self,
        bound: Q,
        known: &mut BTreeSet<Q>,
        factors: &BTreeSet<Poly>,
        b: &mut Budget,
    ) -> Result<Vec<Boundary>> {
        let mut roots = Vec::new();
        let mut stack = vec![(self.endpoint(bound.neg(), b)?, self.endpoint(bound, b)?)];
        while let Some((lo, hi)) = stack.pop() {
            b.work(1)?;
            let count = lo
                .changes
                .checked_sub(hi.changes)
                .ok_or(Error::Invariant("increasing Sturm variations"))?;
            if count == 0 {
                continue;
            }
            b.reserve(2 * size_of::<Boundary>())?;
            if count == 1 {
                roots.push(self.isolated(lo, hi, known, factors, b)?);
                continue;
            }
            let mid = self.split(&lo, &hi, known, b)?;
            stack.push((mid.clone(), hi));
            stack.push((lo, mid));
        }
        Ok(roots)
    }

    fn isolated(
        &self,
        mut lo: End,
        mut hi: End,
        known: &BTreeSet<Q>,
        factors: &BTreeSet<Poly>,
        b: &mut Budget,
    ) -> Result<Boundary> {
        use std::ops::Bound::Excluded;
        // Move both sides inwards. Strict gaps leave a rational sample
        // between any two neighboring boxes, even at very close roots.
        if let Some(q) = known
            .range((Excluded(&lo.value), Excluded(&hi.value)))
            .next()
        {
            return Ok(Boundary::Exact(q.clone()));
        }
        // Sturm already proved there is exactly one root. It is simple
        // because the basis is square-free, so a sign test now suffices.
        let basis = self.basis;
        let before = basis.eval(&lo.value, b)?.sign();
        let (mut moved_left, mut moved_right) = (false, false);
        while !moved_left || !moved_right {
            let mid = lo.value.midpoint(&hi.value, b)?;
            match basis.eval(&mid, b)?.sign() {
                Ordering::Equal => return Ok(Boundary::Exact(mid)),
                s if s == before => {
                    lo.value = mid;
                    moved_left = true;
                }
                _ => {
                    hi.value = mid;
                    moved_right = true;
                }
            }
        }
        let mut polynomial = self.basis;
        for factor in factors {
            if factor.degree() < polynomial.degree()
                && factor.eval(&lo.value, b)?.sign() != factor.eval(&hi.value, b)?.sign()
            {
                polynomial = factor;
            }
        }
        if polynomial.degree() > Some(2)
            && let Some(q) = on_grid(polynomial, &lo.value, &hi.value, b)?
        {
            return Ok(Boundary::Exact(q));
        }
        Ok(Boundary::Isolated {
            lower: lo.value,
            upper: hi.value,
            polynomial: polynomial.clone(),
        })
    }
}

/// Require a strict isolating interval for a square-free polynomial.
/// A sign change can also cover three or more distinct real roots.
pub(crate) fn unique_sign(p: &Poly, range: &crate::Enclosure, b: &mut Budget) -> Result<Ordering> {
    let lo = range.lower();
    let hi = range.upper();
    let invalid =
        Error::Unsupported("expected exactly one root strictly between non-root endpoints");
    if p.is_constant() || lo >= hi {
        return Err(invalid);
    }
    let before = p.eval(lo, b)?.sign();
    let after = p.eval(hi, b)?.sign();
    if before.is_eq() || after != before.reverse() {
        return Err(invalid);
    }
    let chain = sturm_sequence(p, b)?;
    let left = sturm_variations(&chain, lo, b)?;
    let right = sturm_variations(&chain, hi, b)?;
    if left.checked_sub(right) != Some(1) {
        return Err(invalid);
    }
    Ok(before)
}

/// Clearing denominators gives leading coefficient B. The first
/// nonzero coefficient at the low end becomes ±C after removing powers
/// of x. For a nonzero rational root r, both B*r and -C/r are integers.
/// Both maps increase on an interval strictly to one side of zero.
enum Grid {
    Direct(Q),
    Reciprocal(Q),
}

impl Grid {
    fn index(&self, x: &Q, b: &mut Budget) -> Result<Q> {
        match self {
            Self::Direct(scale) => x.mul(scale, b),
            Self::Reciprocal(scale) => scale.div(x, b),
        }
    }

    fn value(&self, index: &Q, b: &mut Budget) -> Result<Q> {
        match self {
            Self::Direct(scale) => index.div(scale, b),
            Self::Reciprocal(scale) => scale.div(index, b),
        }
    }

    fn choose(p: &Poly, lo: &mut Q, hi: &mut Q, before: Ordering, b: &mut Budget) -> Result<Self> {
        let scale = Q::common_denominator(p.coefficients(), b)?;
        if scale.is_one() {
            return Ok(Self::Direct(scale));
        }
        let c = p
            .coefficients()
            .iter()
            .find(|q| !q.is_zero())
            .ok_or(Error::Invariant("empty grid polynomial"))?;
        if lo.sign() != hi.sign() {
            // Zero itself has already been tested. Bound 1/|r| by
            // reversing the polynomial. Since |c| >= 2^(e-2), the
            // reciprocal leading coefficient is at most 2^(2-e).
            let e = radius(p.coefficients().iter().skip(1), 2 - c.upper_exponent())
                .ok_or(Error::Invariant("no nonzero root"))?;
            let gap = dyadic(-e, b)?;
            if c.sign() == before {
                *lo = gap;
            } else {
                *hi = gap.neg();
            }
        }
        // The ratio of grid widths is |c| / |lo*hi|. Prefer the
        // reciprocal only when the bit lengths prove a gain.
        if c.upper_exponent() <= lo.upper_exponent() + hi.upper_exponent() - 4 {
            return Ok(Self::Reciprocal(c.abs().mul(&scale, b)?.neg()));
        }
        Ok(Self::Direct(scale))
    }
}

/// A monic square-free polynomial has one root in (lo, hi). Use
/// floor even at a negative left index and test only interior points.
pub(crate) fn on_grid(p: &Poly, lo: &Q, hi: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if lo.sign().is_lt() && hi.sign().is_gt() && p.coefficient(0).is_zero() {
        return Ok(Some(Q::zero()));
    }
    if let Some(q) = lo.simplest_inside(hi, b)?
        && p.eval(&q, b)?.is_zero()
    {
        return Ok(Some(q));
    }
    let before = p.eval(lo, b)?.sign();
    let (mut lo, mut hi) = (lo.clone(), hi.clone());
    let grid = Grid::choose(p, &mut lo, &mut hi, before, b)?;
    let mut left = grid.index(&lo, b)?.floor(b)?;
    let mut right = grid.index(&hi, b)?.ceil(b)?;
    // Rounded endpoints may be outside the isolator. Preserve the
    // original polynomial's left sign throughout the search.
    loop {
        let mid = left.midpoint(&right, b)?.floor(b)?;
        if mid <= left {
            return Ok(None);
        }
        let candidate = grid.value(&mid, b)?;
        match p.eval(&candidate, b)?.sign() {
            Ordering::Equal => return Ok(Some(candidate)),
            s if s == before => left = mid,
            _ => right = mid,
        }
    }
}

/// After recovering rational points, remove their linear factors from
/// the other definitions. For example, a cubic with one rational zero
/// can then display both remaining real roots as exact square roots.
fn reduce_definitions(roots: &mut [Boundary], b: &mut Budget) -> Result<()> {
    use std::collections::BTreeMap;
    if !roots.iter().any(|r| matches!(r, Boundary::Exact(_))) {
        return Ok(());
    }
    let mut reduced = BTreeMap::new();
    for cut in roots.iter() {
        let Boundary::Isolated { polynomial, .. } = cut else {
            continue;
        };
        if polynomial.degree() <= Some(2) || reduced.contains_key(polynomial) {
            continue;
        }
        let mut rem = polynomial.clone();
        for other in roots.iter() {
            b.work(1)?;
            if let Boundary::Exact(q) = other
                && let Some(cofactor) = rem.divide_linear(q, b)?
            {
                rem = cofactor;
            }
            if rem.degree() <= Some(2) {
                break;
            }
        }
        b.reserve(128)?;
        reduced.insert(polynomial.clone(), rem);
    }
    for cut in roots {
        if let Boundary::Isolated { polynomial, .. } = cut
            && let Some(smaller) = reduced.get(polynomial)
        {
            *polynomial = smaller.clone();
        }
    }
    Ok(())
}
