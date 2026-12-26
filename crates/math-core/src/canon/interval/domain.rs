//! A union of intervals with polynomial endpoints, minus finitely many points.

use super::real_set::{Bound, Interval, RealPoint, RealSet};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum EndSpec {
    NegInf,
    PosInf,
    Poly(UniPoly),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DomIv {
    pub(crate) lo: EndSpec,
    pub(crate) lo_incl: bool,
    pub(crate) hi: EndSpec,
    pub(crate) hi_incl: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct VarDom {
    pub(crate) ivs: Vec<DomIv>,
    pub(crate) excl: Vec<UniPoly>,
    pub(crate) is_int: bool,
}

impl VarDom {
    pub(crate) fn all_reals() -> Self {
        Self::single(EndSpec::NegInf, false, EndSpec::PosInf, false)
    }

    pub(crate) fn all_ints() -> Self {
        Self {
            is_int: true,
            ..Self::all_reals()
        }
    }

    pub(crate) fn single(lo: EndSpec, lo_incl: bool, hi: EndSpec, hi_incl: bool) -> Self {
        Self {
            ivs: vec![DomIv {
                lo,
                lo_incl,
                hi,
                hi_incl,
            }],
            excl: Vec::new(),
            is_int: false,
        }
    }

    pub(crate) fn const_iv(lo: Option<(Rat, bool)>, hi: Option<(Rat, bool)>) -> Self {
        let finite = |(r, incl)| (EndSpec::Poly(UniPoly::constant(r)), incl);
        let (lo, li) = lo.map_or((EndSpec::NegInf, false), finite);
        let (hi, ri) = hi.map_or((EndSpec::PosInf, false), finite);
        Self::single(lo, li, hi, ri)
    }

    /// Intersect one interval with a half-line. For moving bounds the
    /// order must be independent of the parameter, or a new split is needed.
    pub(crate) fn tighten(&mut self, op: crate::ast::RelOp, poly: UniPoly) -> Option<()> {
        use crate::ast::RelOp;
        let [iv] = self.ivs.as_mut_slice() else {
            return None;
        };
        let (end, incl, lower) = match op {
            RelOp::Gt | RelOp::Ge => (&mut iv.lo, &mut iv.lo_incl, true),
            RelOp::Lt | RelOp::Le => (&mut iv.hi, &mut iv.hi_incl, false),
            RelOp::Neq => {
                if !self.excl.contains(&poly) {
                    self.excl.push(poly);
                }
                return Some(());
            }
            RelOp::Eq => return None,
        };
        let closed = matches!(op, RelOp::Le | RelOp::Ge);
        if let EndSpec::Poly(old) = &*end {
            let diff = poly.checked_sub(old).ok()?;
            if diff.degree().is_some_and(|d| d > 0) {
                return None;
            }
            let delta = diff.coeff(0);
            if delta.is_zero() {
                *incl &= closed;
                return Some(());
            }
            if delta.is_positive() != lower {
                return Some(());
            }
        }
        *end = EndSpec::Poly(poly);
        *incl = closed;
        Some(())
    }

    pub(crate) fn finite_polys(&self) -> Vec<&UniPoly> {
        let mut out = Vec::new();
        for iv in &self.ivs {
            for end in [&iv.lo, &iv.hi] {
                if let EndSpec::Poly(p) = end {
                    out.push(p);
                }
            }
        }
        out.extend(&self.excl);
        out
    }

    /// Membership of p in D(p) can change where p equals a boundary or an exclusion.
    pub(crate) fn parameter_cuts(&self, out: &mut Vec<UniPoly>) -> Option<()> {
        let p = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
        for end in self.finite_polys() {
            let diff = p.checked_sub(end).ok()?;
            if diff.degree().is_some_and(|d| d > 0) {
                let cut = diff.monic().ok()?;
                if !out.contains(&cut) {
                    out.push(cut);
                }
            }
        }
        Some(())
    }

    /// Membership on the diagonal `p ∈ D(p)`, before any integer projection.
    pub(crate) fn contains_real(&self, p: &QuadSurd) -> Option<bool> {
        self.eval_at(p, std::convert::identity)?.contains(p)
    }

    pub(crate) fn contains(&self, p: &QuadSurd) -> Option<bool> {
        if self.is_int && (!p.b().is_zero() || !p.a().is_integer()) {
            return Some(false);
        }
        self.contains_real(p)
    }

    /// Specialize the continuous domain; integer queries restrict this set to the lattice.
    pub(crate) fn eval_at<T: RealPoint>(
        &self,
        p: &QuadSurd,
        lift: fn(QuadSurd) -> T,
    ) -> Option<RealSet<T>> {
        let bound = |end: &EndSpec, incl| match end {
            EndSpec::NegInf => Some(Bound::NegInf),
            EndSpec::PosInf => Some(Bound::PosInf),
            EndSpec::Poly(poly) => Some(Bound::Finite {
                val: lift(poly.eval_surd(p).ok()?),
                incl,
            }),
        };
        let mut raw = Vec::with_capacity(self.ivs.len());
        for iv in &self.ivs {
            raw.push(Interval {
                lo: bound(&iv.lo, iv.lo_incl)?,
                hi: bound(&iv.hi, iv.hi_incl)?,
            });
        }
        let mut set = RealSet::from_raw(raw)?;
        for ex in &self.excl {
            set = set.diff(&RealSet::point(lift(ex.eval_surd(p).ok()?)))?;
        }
        Some(set)
    }
}
