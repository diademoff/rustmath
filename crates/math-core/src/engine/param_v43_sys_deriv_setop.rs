//! Exact 1D `RealSet` interval-boolean algebra and integer-point counting over `RadNum`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::num::{RadNum, cmp_rad, int_to_rat};
use super::roots::{ceil_rad_i64, floor_rad_i64};

#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub(super) enum RBound {
    NegInf,
    PosInf,
    Finite { val: RadNum, incl: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RealIv {
    pub(super) lo: RBound,
    pub(super) hi: RBound,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Card {
    Finite(usize),
    Infinite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RealSet {
    pub(super) ivs: Vec<RealIv>,
}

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
                    let seg = RealIv {
                        lo: cur_lo,
                        hi: RBound::Finite {
                            val: val.clone(),
                            incl: !*incl,
                        },
                    };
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
        self.complement()?.union(&other.complement()?)?.complement()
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

    pub(super) fn contains(&self, pt: &RadNum) -> Option<bool> {
        for iv in &self.ivs {
            if bound_above(&iv.lo, pt)? && bound_below(&iv.hi, pt)? {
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
            if cmp_rad(l, r)? != Ordering::Equal {
                return Some(Card::Infinite);
            }
        }
        Some(Card::Finite(self.ivs.len()))
    }

    pub(super) fn int_card(&self) -> Option<Card> {
        let mut total = 0usize;
        for iv in &self.ivs {
            let Some((first, last)) = iv_int_span(iv)? else {
                return Some(Card::Infinite);
            };
            if last >= first {
                let count = usize::try_from(last.checked_sub(first)?.checked_add(1)?).ok()?;
                total = total.checked_add(count)?;
            }
        }
        Some(Card::Finite(total))
    }

    pub(super) fn int_members(&self, limit: usize) -> Option<Vec<i64>> {
        let mut out = Vec::new();
        for iv in &self.ivs {
            let (first, last) = iv_int_span(iv)??;
            for k in first..=last {
                if out.len() >= limit {
                    return None;
                }
                out.push(k);
            }
        }
        Some(out)
    }

    pub(super) fn from_cells(pts: &[RadNum], pt_in: &[bool], open_in: &[bool]) -> Option<Self> {
        if open_in.len() != pts.len() + 1 || pt_in.len() != pts.len() {
            return None;
        }
        let mut raw = Vec::new();
        for (i, &hold) in open_in.iter().enumerate() {
            if hold {
                let lo = if i == 0 {
                    RBound::NegInf
                } else {
                    RBound::Finite {
                        val: pts[i - 1].clone(),
                        incl: false,
                    }
                };
                let hi = if i == pts.len() {
                    RBound::PosInf
                } else {
                    RBound::Finite {
                        val: pts[i].clone(),
                        incl: false,
                    }
                };
                raw.push(RealIv { lo, hi });
            }
        }
        for (i, &hold) in pt_in.iter().enumerate() {
            if hold {
                raw.push(RealIv {
                    lo: RBound::Finite {
                        val: pts[i].clone(),
                        incl: true,
                    },
                    hi: RBound::Finite {
                        val: pts[i].clone(),
                        incl: true,
                    },
                });
            }
        }
        Self::from_raw(raw)
    }
}

fn bound_above(lo: &RBound, pt: &RadNum) -> Option<bool> {
    match lo {
        RBound::NegInf => Some(true),
        RBound::PosInf => Some(false),
        RBound::Finite { val, incl } => Some(match cmp_rad(pt, val)? {
            Ordering::Greater => true,
            Ordering::Equal => *incl,
            Ordering::Less => false,
        }),
    }
}

fn bound_below(hi: &RBound, pt: &RadNum) -> Option<bool> {
    match hi {
        RBound::PosInf => Some(true),
        RBound::NegInf => Some(false),
        RBound::Finite { val, incl } => Some(match cmp_rad(pt, val)? {
            Ordering::Less => true,
            Ordering::Equal => *incl,
            Ordering::Greater => false,
        }),
    }
}

fn iv_int_span(iv: &RealIv) -> Option<Option<(i64, i64)>> {
    let (
        RBound::Finite {
            val: lo,
            incl: lo_in,
        },
        RBound::Finite {
            val: hi,
            incl: hi_in,
        },
    ) = (&iv.lo, &iv.hi)
    else {
        return Some(None);
    };
    let c = ceil_rad_i64(lo)?;
    let first = if !*lo_in && cmp_rad(lo, &RadNum::from_rat(&int_to_rat(c)))? == Ordering::Equal {
        c.checked_add(1)?
    } else {
        c
    };
    let f = floor_rad_i64(hi)?;
    let last = if !*hi_in && cmp_rad(hi, &RadNum::from_rat(&int_to_rat(f)))? == Ordering::Equal {
        f.checked_sub(1)?
    } else {
        f
    };
    Some(Some((first, last)))
}

fn iv_nonempty(iv: &RealIv) -> Option<bool> {
    match (&iv.lo, &iv.hi) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(false),
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(true),
        (RBound::Finite { val: l, incl: li }, RBound::Finite { val: r, incl: ri }) => {
            Some(match cmp_rad(l, r)? {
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

fn touches_or_overlaps(prev: &RealIv, next: &RealIv) -> Option<bool> {
    match (&prev.hi, &next.lo) {
        (RBound::PosInf, _) | (_, RBound::NegInf) => Some(true),
        (RBound::NegInf, _) | (_, RBound::PosInf) => Some(false),
        (RBound::Finite { val: a, incl: ia }, RBound::Finite { val: b, incl: ib }) => {
            Some(match cmp_rad(a, b)? {
                Ordering::Greater => true,
                Ordering::Equal => *ia || *ib,
                Ordering::Less => false,
            })
        }
    }
}
