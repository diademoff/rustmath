//! Independent TCB canonical `RealSet` interval-union algebra and membership test.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::ir::{Card, RBound, RadNum, RealIv, RealSet};
use super::num::cmp_rad;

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

    pub(super) fn point(val: RadNum) -> Self {
        Self {
            ivs: vec![point_iv(val)],
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ivs.is_empty()
    }

    pub(super) fn cardinality(&self) -> Card {
        if self.ivs.is_empty() {
            return Card::Finite(0);
        }
        for iv in &self.ivs {
            match (&iv.lo, &iv.hi) {
                (RBound::Finite { val: a, incl: true }, RBound::Finite { val: b, incl: true })
                    if cmp_rad(a, b) == Some(Ordering::Equal) => {}
                _ => return Card::Infinite,
            }
        }
        Card::Finite(self.ivs.len())
    }

    /// Exact point membership `x in self`.
    pub(super) fn contains(&self, x: &RadNum) -> Option<bool> {
        for iv in &self.ivs {
            let above_lo = match &iv.lo {
                RBound::NegInf => true,
                RBound::PosInf => false,
                RBound::Finite { val, incl } => match cmp_rad(x, val)? {
                    Ordering::Greater => true,
                    Ordering::Equal => *incl,
                    Ordering::Less => false,
                },
            };
            let below_hi = match &iv.hi {
                RBound::PosInf => true,
                RBound::NegInf => false,
                RBound::Finite { val, incl } => match cmp_rad(x, val)? {
                    Ordering::Less => true,
                    Ordering::Equal => *incl,
                    Ordering::Greater => false,
                },
            };
            if above_lo && below_hi {
                return Some(true);
            }
        }
        Some(false)
    }

    pub(super) fn from_cells(pts: &[RadNum], pt_in: &[bool], iv_in: &[bool]) -> Option<Self> {
        if pts.len() != pt_in.len() || iv_in.len() != pts.len() + 1 {
            return None;
        }
        let mut raw = Vec::new();
        for (i, &holds) in iv_in.iter().enumerate() {
            if holds {
                let lo = bound_after(pts, i);
                let hi = bound_before(pts, i);
                raw.push(RealIv { lo, hi });
            }
            if i < pts.len() && pt_in[i] {
                raw.push(point_iv(pts[i].clone()));
            }
        }
        Self::from_raw(raw)
    }

    pub(super) fn from_raw(raw: Vec<RealIv>) -> Option<Self> {
        let mut valid = Vec::with_capacity(raw.len());
        for iv in raw {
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
        let mut merged: Vec<RealIv> = Vec::with_capacity(valid.len());
        for iv in valid {
            if let Some(last) = merged.last_mut()
                && touches_or_overlaps(&last.hi, &iv.lo)?
            {
                if cmp_hi(&iv.hi, &last.hi)? == Ordering::Greater {
                    last.hi = iv.hi;
                }
                continue;
            }
            merged.push(iv);
        }
        Some(Self { ivs: merged })
    }

    pub(super) fn union(&self, other: &Self) -> Option<Self> {
        let mut raw = self.ivs.clone();
        raw.extend(other.ivs.iter().cloned());
        Self::from_raw(raw)
    }

    pub(super) fn intersect(&self, other: &Self) -> Option<Self> {
        let mut raw = Vec::new();
        for a in &self.ivs {
            for b in &other.ivs {
                let lo = if cmp_lo(&a.lo, &b.lo)? == Ordering::Greater {
                    a.lo.clone()
                } else {
                    b.lo.clone()
                };
                let hi = if cmp_hi(&a.hi, &b.hi)? == Ordering::Less {
                    a.hi.clone()
                } else {
                    b.hi.clone()
                };
                let cand = RealIv { lo, hi };
                if iv_nonempty(&cand)? {
                    raw.push(cand);
                }
            }
        }
        Self::from_raw(raw)
    }

    pub(super) fn complement(&self) -> Option<Self> {
        let mut raw = Vec::new();
        let mut cursor = RBound::NegInf;
        for iv in &self.ivs {
            match &iv.lo {
                RBound::NegInf => {}
                RBound::Finite { val, incl } => {
                    raw.push(RealIv {
                        lo: cursor,
                        hi: RBound::Finite {
                            val: val.clone(),
                            incl: !*incl,
                        },
                    });
                }
                RBound::PosInf => return None,
            }
            match &iv.hi {
                RBound::PosInf => return Self::from_raw(raw),
                RBound::Finite { val, incl } => {
                    cursor = RBound::Finite {
                        val: val.clone(),
                        incl: !*incl,
                    };
                }
                RBound::NegInf => return None,
            }
        }
        raw.push(RealIv {
            lo: cursor,
            hi: RBound::PosInf,
        });
        Self::from_raw(raw)
    }

    pub(super) fn subtract(&self, other: &Self) -> Option<Self> {
        self.intersect(&other.complement()?)
    }

    pub(super) fn equals(&self, other: &Self) -> Option<bool> {
        if self.ivs.len() != other.ivs.len() {
            return Some(false);
        }
        for (a, b) in self.ivs.iter().zip(&other.ivs) {
            if cmp_lo(&a.lo, &b.lo)? != Ordering::Equal || cmp_hi(&a.hi, &b.hi)? != Ordering::Equal
            {
                return Some(false);
            }
        }
        Some(true)
    }
}

fn bound_after(pts: &[RadNum], idx: usize) -> RBound {
    if idx == 0 {
        RBound::NegInf
    } else {
        RBound::Finite {
            val: pts[idx - 1].clone(),
            incl: false,
        }
    }
}

fn bound_before(pts: &[RadNum], idx: usize) -> RBound {
    if idx == pts.len() {
        RBound::PosInf
    } else {
        RBound::Finite {
            val: pts[idx].clone(),
            incl: false,
        }
    }
}

fn point_iv(val: RadNum) -> RealIv {
    RealIv {
        lo: RBound::Finite {
            val: val.clone(),
            incl: true,
        },
        hi: RBound::Finite { val, incl: true },
    }
}

fn iv_nonempty(iv: &RealIv) -> Option<bool> {
    match (&iv.lo, &iv.hi) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(false),
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(true),
        (RBound::Finite { val: a, incl: ai }, RBound::Finite { val: b, incl: bi }) => {
            Some(match cmp_rad(a, b)? {
                Ordering::Less => true,
                Ordering::Equal => *ai && *bi,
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
            Some(cmp_rad(va, vb)?.then_with(|| (!*ia).cmp(&(!*ib))))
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
            Some(cmp_rad(va, vb)?.then_with(|| ia.cmp(ib)))
        }
    }
}

fn touches_or_overlaps(hi: &RBound, lo: &RBound) -> Option<bool> {
    match (hi, lo) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(true),
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(false),
        (RBound::Finite { val: vh, incl: ih }, RBound::Finite { val: vl, incl: il }) => {
            Some(match cmp_rad(vh, vl)? {
                Ordering::Greater => true,
                Ordering::Equal => *ih || *il,
                Ordering::Less => false,
            })
        }
    }
}
