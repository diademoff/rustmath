//! Exact 1D `RealSet` boolean algebra over `RadicalNum`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::alg::cmp_radical;
use super::ir::{Card, RBound, RadicalNum, RealIv, RealSet};

impl RealSet {
    pub(super) fn empty() -> Self {
        Self { ivs: Vec::new() }
    }

    pub(super) fn all() -> Self {
        Self {
            ivs: vec![RealIv {
                lo: RBound::NegInf,
                hi: RBound::PosInf,
            }],
        }
    }

    pub(super) fn point(val: RadicalNum) -> Self {
        Self {
            ivs: vec![RealIv {
                lo: RBound::Finite {
                    val: val.clone(),
                    incl: true,
                },
                hi: RBound::Finite { val, incl: true },
            }],
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ivs.is_empty()
    }

    /// Canonicalizes a raw list of valid intervals into sorted disjoint form.
    pub(super) fn from_raw(mut raw: Vec<RealIv>) -> Option<Self> {
        let mut valid = Vec::with_capacity(raw.len());
        for iv in raw.drain(..) {
            if iv_nonempty(&iv)? {
                valid.push(iv);
            }
        }
        for i in 1..valid.len() {
            let mut j = i;
            while j > 0 && cmp_lo(&valid[j - 1].lo, &valid[j].lo)? == Ordering::Greater {
                valid.swap(j - 1, j);
                j -= 1;
            }
        }
        let mut out: Vec<RealIv> = Vec::with_capacity(valid.len());
        for iv in valid {
            if let Some(prev) = out.last_mut()
                && touches_or_overlaps(prev, &iv)?
            {
                if cmp_hi(&iv.hi, &prev.hi)? == Ordering::Greater {
                    prev.hi = iv.hi;
                }
                continue;
            }
            out.push(iv);
        }
        Some(Self { ivs: out })
    }

    pub(super) fn union(&self, other: &Self) -> Option<Self> {
        let mut raw = self.ivs.clone();
        raw.extend(other.ivs.iter().cloned());
        Self::from_raw(raw)
    }

    pub(super) fn complement(&self) -> Option<Self> {
        if self.ivs.is_empty() {
            return Some(Self::all());
        }
        let mut out = Vec::new();
        let mut cur_lo = RBound::NegInf;
        for iv in &self.ivs {
            match &iv.lo {
                RBound::NegInf => {}
                RBound::Finite { val, incl } => {
                    let hi = RBound::Finite {
                        val: val.clone(),
                        incl: !*incl,
                    };
                    let seg = RealIv { lo: cur_lo, hi };
                    if iv_nonempty(&seg)? {
                        out.push(seg);
                    }
                }
                RBound::PosInf => return None,
            }
            cur_lo = match &iv.hi {
                RBound::PosInf => return Some(Self { ivs: out }),
                RBound::Finite { val, incl } => RBound::Finite {
                    val: val.clone(),
                    incl: !*incl,
                },
                RBound::NegInf => return None,
            };
        }
        let tail = RealIv {
            lo: cur_lo,
            hi: RBound::PosInf,
        };
        if iv_nonempty(&tail)? {
            out.push(tail);
        }
        Some(Self { ivs: out })
    }

    pub(super) fn intersect(&self, other: &Self) -> Option<Self> {
        let c1 = self.complement()?;
        let c2 = other.complement()?;
        c1.union(&c2)?.complement()
    }

    pub(super) fn diff(&self, other: &Self) -> Option<Self> {
        self.intersect(&other.complement()?)
    }

    pub(super) fn is_subset_of(&self, other: &Self) -> Option<bool> {
        Some(self.diff(other)?.is_empty())
    }

    pub(super) fn equals(&self, other: &Self) -> Option<bool> {
        Some(self.is_subset_of(other)? && other.is_subset_of(self)?)
    }

    pub(super) fn contains(&self, pt: &RadicalNum) -> Option<bool> {
        for iv in &self.ivs {
            let above = match &iv.lo {
                RBound::NegInf => true,
                RBound::PosInf => false,
                RBound::Finite { val, incl } => match cmp_radical(pt, val)? {
                    Ordering::Greater => true,
                    Ordering::Equal => *incl,
                    Ordering::Less => false,
                },
            };
            let below = match &iv.hi {
                RBound::PosInf => true,
                RBound::NegInf => false,
                RBound::Finite { val, incl } => match cmp_radical(pt, val)? {
                    Ordering::Less => true,
                    Ordering::Equal => *incl,
                    Ordering::Greater => false,
                },
            };
            if above && below {
                return Some(true);
            }
        }
        Some(false)
    }

    pub(super) fn card(&self) -> Option<Card> {
        if self.ivs.is_empty() {
            return Some(Card::Finite(0));
        }
        for iv in &self.ivs {
            let (RBound::Finite { val: l, .. }, RBound::Finite { val: r, .. }) = (&iv.lo, &iv.hi)
            else {
                return Some(Card::Infinite);
            };
            if cmp_radical(l, r)? != Ordering::Equal {
                return Some(Card::Infinite);
            }
        }
        Some(Card::Finite(self.ivs.len()))
    }
}

fn iv_nonempty(iv: &RealIv) -> Option<bool> {
    match (&iv.lo, &iv.hi) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(false),
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(true),
        (RBound::Finite { val: l, incl: li }, RBound::Finite { val: r, incl: ri }) => {
            Some(match cmp_radical(l, r)? {
                Ordering::Less => true,
                Ordering::Equal => *li && *ri,
                Ordering::Greater => false,
            })
        }
    }
}

fn cmp_lo(a: &RBound, b: &RBound) -> Option<Ordering> {
    match (a, b) {
        (RBound::NegInf, RBound::NegInf) | (RBound::PosInf, RBound::PosInf) => {
            Some(Ordering::Equal)
        }
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(Ordering::Less),
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(Ordering::Greater),
        (RBound::Finite { val: va, incl: ia }, RBound::Finite { val: vb, incl: ib }) => {
            Some(cmp_radical(va, vb)?.then_with(|| (!*ia).cmp(&(!*ib))))
        }
    }
}

fn cmp_hi(a: &RBound, b: &RBound) -> Option<Ordering> {
    match (a, b) {
        (RBound::NegInf, RBound::NegInf) | (RBound::PosInf, RBound::PosInf) => {
            Some(Ordering::Equal)
        }
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(Ordering::Less),
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(Ordering::Greater),
        (RBound::Finite { val: va, incl: ia }, RBound::Finite { val: vb, incl: ib }) => {
            Some(cmp_radical(va, vb)?.then_with(|| ia.cmp(ib)))
        }
    }
}

fn touches_or_overlaps(prev: &RealIv, next: &RealIv) -> Option<bool> {
    match (&prev.hi, &next.lo) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(true),
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(false),
        (RBound::Finite { val: a, incl: ia }, RBound::Finite { val: b, incl: ib }) => {
            Some(match cmp_radical(a, b)? {
                Ordering::Greater => true,
                Ordering::Equal => *ia || *ib,
                Ordering::Less => false,
            })
        }
    }
}
