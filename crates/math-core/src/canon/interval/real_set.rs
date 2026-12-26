//! Finite unions of real intervals. Ordering may fail for unsupported algebraic
//! numbers. Each caller supplies its own exact comparison and cell membership.

use core::cmp::Ordering::{self, Equal, Greater, Less};

use crate::canon::surd::QuadSurd;

pub(crate) trait RealPoint: Clone {
    fn compare(&self, other: &Self) -> Option<Ordering>;
}

impl RealPoint for QuadSurd {
    fn compare(&self, other: &Self) -> Option<Ordering> {
        self.cmp_real(other).ok()
    }
}

pub(crate) trait LatticePoint: RealPoint {
    fn integer(n: i64) -> Self;

    /// Return the floor and whether the endpoint itself is integral.
    fn integer_part(&self) -> Option<(i64, bool)> {
        let compare = |k| self.compare(&Self::integer(k));
        let (mut lo, mut hi) = match compare(0)? {
            Equal => return Some((0, true)),
            Less => (-1_i64, 0_i64),
            Greater => (0_i64, 1_i64),
        };
        // Bracket near zero first, without imposing a fixed coordinate window.
        while compare(lo)? == Less {
            hi = lo;
            lo = lo.checked_mul(2)?;
        }
        while compare(hi)? != Less {
            if hi == i64::MAX {
                return (compare(hi)? == Equal).then_some((hi, true));
            }
            lo = hi;
            hi = hi.saturating_mul(2);
        }
        while lo + 1 < hi {
            let mid = lo.midpoint(hi);
            match compare(mid)? {
                Equal => return Some((mid, true)),
                Less => hi = mid,
                Greater => lo = mid,
            }
        }
        Some((lo, compare(lo)? == Equal))
    }
}

impl LatticePoint for QuadSurd {
    fn integer(n: i64) -> Self {
        Self::from_rat(&crate::num::Rat::from_i64(n))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Card {
    Finite(usize),
    Infinite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Bound<T> {
    NegInf,
    PosInf,
    Finite { val: T, incl: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Interval<T> {
    pub(crate) lo: Bound<T>,
    pub(crate) hi: Bound<T>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RealSet<T> {
    pub(crate) ivs: Vec<Interval<T>>,
}

use Bound::{Finite, NegInf, PosInf};

impl<T: RealPoint> Bound<T> {
    fn position(&self, other: &Self) -> Option<Ordering> {
        match (self, other) {
            (NegInf, NegInf) | (PosInf, PosInf) => Some(Equal),
            (NegInf, _) | (_, PosInf) => Some(Less),
            (PosInf, _) | (_, NegInf) => Some(Greater),
            (Finite { val: a, .. }, Finite { val: b, .. }) => a.compare(b),
        }
    }

    fn closed(&self) -> bool {
        matches!(self, Finite { incl: true, .. })
    }

    fn opposite(&self) -> Self {
        match self {
            Finite { val, incl } => Finite {
                val: val.clone(),
                incl: !incl,
            },
            NegInf => NegInf,
            PosInf => PosInf,
        }
    }
}

impl<T: RealPoint> Interval<T> {
    fn nonempty(&self) -> Option<bool> {
        Some(match self.lo.position(&self.hi)? {
            Less => true,
            Equal => self.lo.closed() && self.hi.closed(),
            Greater => false,
        })
    }

    fn joins(&self, next: &Self) -> Option<bool> {
        Some(match self.hi.position(&next.lo)? {
            Less => false,
            Equal => self.hi.closed() || next.lo.closed(),
            Greater => true,
        })
    }
}

impl<T: LatticePoint> Interval<T> {
    /// Outer `None` is arithmetic failure, inner `None` an unbounded interval.
    pub(crate) fn integer_span(&self) -> Option<Option<std::ops::RangeInclusive<i64>>> {
        let (Finite { val: a, incl: l }, Finite { val: b, incl: r }) = (&self.lo, &self.hi) else {
            return Some(None);
        };
        let (lo, exact_lo) = a.integer_part()?;
        let (hi, exact_hi) = b.integer_part()?;
        let first = lo.checked_add(i64::from(!exact_lo || !l))?;
        let last = hi.checked_sub(i64::from(exact_hi && !r))?;
        Some(Some(first..=last))
    }
}

impl<T: LatticePoint> RealSet<T> {
    pub(crate) fn int_card(&self) -> Option<Card> {
        let mut total = 0_usize;
        for iv in &self.ivs {
            let Some(span) = iv.integer_span()? else {
                return Some(Card::Infinite);
            };
            if !span.is_empty() {
                let count = span.end().checked_sub(*span.start())?.checked_add(1)?;
                total = total.checked_add(usize::try_from(count).ok()?)?;
            }
        }
        Some(Card::Finite(total))
    }

    pub(crate) fn int_members(&self, limit: usize) -> Option<Vec<i64>> {
        let mut out = Vec::new();
        for iv in &self.ivs {
            for n in iv.integer_span()?? {
                if out.len() >= limit {
                    return None;
                }
                out.push(n);
            }
        }
        Some(out)
    }
}

impl<T: RealPoint> RealSet<T> {
    /// The exact real set defined by `x op value`.
    pub(crate) fn relation(op: crate::ast::RelOp, value: T) -> Option<Self> {
        use crate::ast::RelOp;
        let iv = match op {
            RelOp::Eq => return Some(Self::point(value)),
            RelOp::Neq => return Self::point(value).complement(),
            RelOp::Gt | RelOp::Ge => Interval {
                lo: Finite {
                    val: value,
                    incl: op == RelOp::Ge,
                },
                hi: PosInf,
            },
            RelOp::Lt | RelOp::Le => Interval {
                lo: NegInf,
                hi: Finite {
                    val: value,
                    incl: op == RelOp::Le,
                },
            },
        };
        Self::from_raw(vec![iv])
    }

    pub(crate) fn empty() -> Self {
        Self { ivs: Vec::new() }
    }

    pub(crate) fn all() -> Self {
        Self {
            ivs: vec![Interval {
                lo: NegInf,
                hi: PosInf,
            }],
        }
    }

    pub(crate) fn point(val: T) -> Self {
        let lo = Finite { val, incl: true };
        Self {
            ivs: vec![Interval { hi: lo.clone(), lo }],
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.ivs.is_empty()
    }

    pub(crate) fn from_raw(raw: Vec<Interval<T>>) -> Option<Self> {
        let mut sorted: Vec<Interval<T>> = Vec::with_capacity(raw.len());
        for iv in raw {
            if !iv.nonempty()? {
                continue;
            }
            let mut i = sorted.len();
            while i > 0 {
                let prev = &sorted[i - 1].lo;
                let order = prev
                    .position(&iv.lo)?
                    .then(iv.lo.closed().cmp(&prev.closed()));
                if order != Greater {
                    break;
                }
                i -= 1;
            }
            sorted.insert(i, iv);
        }
        let mut ivs: Vec<Interval<T>> = Vec::with_capacity(sorted.len());
        for iv in sorted {
            if let Some(last) = ivs.last_mut()
                && last.joins(&iv)?
            {
                let order = iv
                    .hi
                    .position(&last.hi)?
                    .then(iv.hi.closed().cmp(&last.hi.closed()));
                if order == Greater {
                    last.hi = iv.hi;
                }
            } else {
                ivs.push(iv);
            }
        }
        Some(Self { ivs })
    }

    /// `open[i]` describes the open cell immediately before `points[i]`;
    /// the trailing flag describes the final ray.
    pub(crate) fn from_cells(points: &[T], included: &[bool], open: &[bool]) -> Option<Self> {
        if included.len() != points.len() || open.len() != points.len() + 1 {
            return None;
        }
        let mut ivs = Vec::new();
        let mut start = open[0].then_some(NegInf);
        for (i, val) in points.iter().enumerate() {
            if i > 0 && points[i - 1].compare(val)? != Less {
                return None;
            }
            let here = included[i];
            let right = open[i + 1];
            if open[i] && here && right {
                continue;
            }
            let bound = || Finite {
                val: val.clone(),
                incl: here,
            };
            if let Some(lo) = start.take() {
                ivs.push(Interval { lo, hi: bound() });
            } else if here && !right {
                ivs.push(Interval {
                    lo: bound(),
                    hi: bound(),
                });
            }
            start = right.then(bound);
        }
        if let Some(lo) = start {
            ivs.push(Interval { lo, hi: PosInf });
        }
        Some(Self { ivs })
    }

    pub(crate) fn union(&self, other: &Self) -> Option<Self> {
        Self::from_raw(self.ivs.iter().chain(&other.ivs).cloned().collect())
    }

    pub(crate) fn complement(&self) -> Option<Self> {
        let mut ivs = Vec::new();
        let mut lo = NegInf;
        for iv in &self.ivs {
            let gap = Interval {
                lo,
                hi: iv.lo.opposite(),
            };
            if gap.nonempty()? {
                ivs.push(gap);
            }
            lo = iv.hi.opposite();
        }
        if !matches!(lo, PosInf) {
            ivs.push(Interval { lo, hi: PosInf });
        }
        Some(Self { ivs })
    }

    pub(crate) fn intersect(&self, other: &Self) -> Option<Self> {
        self.complement()?.union(&other.complement()?)?.complement()
    }

    pub(crate) fn diff(&self, other: &Self) -> Option<Self> {
        self.complement()?.union(other)?.complement()
    }

    pub(crate) fn is_subset_of(&self, other: &Self) -> Option<bool> {
        Some(self.diff(other)?.is_empty())
    }

    pub(crate) fn equals(&self, other: &Self) -> Option<bool> {
        Some(self.is_subset_of(other)? && other.is_subset_of(self)?)
    }

    pub(crate) fn contains(&self, point: &T) -> Option<bool> {
        for iv in &self.ivs {
            if let Finite { val, incl } = &iv.lo {
                let ord = point.compare(val)?;
                if ord == Less || (ord == Equal && !incl) {
                    return Some(false);
                }
            }
            if let Finite { val, incl } = &iv.hi {
                let ord = point.compare(val)?;
                if ord == Greater || (ord == Equal && !incl) {
                    continue;
                }
            }
            return Some(true);
        }
        Some(false)
    }

    pub(crate) fn card(&self) -> Option<Card> {
        for iv in &self.ivs {
            if iv.lo.position(&iv.hi)? != Equal {
                return Some(Card::Infinite);
            }
        }
        Some(Card::Finite(self.ivs.len()))
    }
}
