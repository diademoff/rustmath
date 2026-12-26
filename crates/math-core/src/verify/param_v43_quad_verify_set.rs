//! Independent TCB 1D `VSet` boolean algebra over `VRadical`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::alg::cmp_vrad;
use super::ir::{VBound, VCard, VIv, VRadical, VSet};

impl VSet {
    pub(super) fn empty() -> Self {
        Self { ivs: Vec::new() }
    }

    pub(super) fn all() -> Self {
        Self {
            ivs: vec![VIv {
                lo: VBound::NegInf,
                hi: VBound::PosInf,
            }],
        }
    }

    pub(super) fn point(val: VRadical) -> Self {
        Self {
            ivs: vec![VIv {
                lo: VBound::Finite {
                    val: val.clone(),
                    incl: true,
                },
                hi: VBound::Finite { val, incl: true },
            }],
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ivs.is_empty()
    }

    pub(super) fn from_raw(mut raw: Vec<VIv>) -> Option<Self> {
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
        let mut out: Vec<VIv> = Vec::with_capacity(valid.len());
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
        let mut cur_lo = VBound::NegInf;
        for iv in &self.ivs {
            match &iv.lo {
                VBound::NegInf => {}
                VBound::Finite { val, incl } => {
                    let seg = VIv {
                        lo: cur_lo,
                        hi: VBound::Finite {
                            val: val.clone(),
                            incl: !*incl,
                        },
                    };
                    if iv_nonempty(&seg)? {
                        out.push(seg);
                    }
                }
                VBound::PosInf => return None,
            }
            cur_lo = match &iv.hi {
                VBound::PosInf => return Some(Self { ivs: out }),
                VBound::Finite { val, incl } => VBound::Finite {
                    val: val.clone(),
                    incl: !*incl,
                },
                VBound::NegInf => return None,
            };
        }
        let tail = VIv {
            lo: cur_lo,
            hi: VBound::PosInf,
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

    pub(super) fn contains(&self, pt: &VRadical) -> Option<bool> {
        for iv in &self.ivs {
            let above = match &iv.lo {
                VBound::NegInf => true,
                VBound::PosInf => false,
                VBound::Finite { val, incl } => match cmp_vrad(pt, val)? {
                    Ordering::Greater => true,
                    Ordering::Equal => *incl,
                    Ordering::Less => false,
                },
            };
            let below = match &iv.hi {
                VBound::PosInf => true,
                VBound::NegInf => false,
                VBound::Finite { val, incl } => match cmp_vrad(pt, val)? {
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

    pub(super) fn card(&self) -> Option<VCard> {
        if self.ivs.is_empty() {
            return Some(VCard::Finite(0));
        }
        for iv in &self.ivs {
            let (VBound::Finite { val: l, .. }, VBound::Finite { val: r, .. }) = (&iv.lo, &iv.hi)
            else {
                return Some(VCard::Infinite);
            };
            if cmp_vrad(l, r)? != Ordering::Equal {
                return Some(VCard::Infinite);
            }
        }
        Some(VCard::Finite(self.ivs.len()))
    }
}

fn iv_nonempty(iv: &VIv) -> Option<bool> {
    match (&iv.lo, &iv.hi) {
        (VBound::PosInf, _) | (_, VBound::NegInf) => Some(false),
        (VBound::NegInf, _) | (_, VBound::PosInf) => Some(true),
        (VBound::Finite { val: l, incl: li }, VBound::Finite { val: r, incl: ri }) => {
            Some(match cmp_vrad(l, r)? {
                Ordering::Less => true,
                Ordering::Equal => *li && *ri,
                Ordering::Greater => false,
            })
        }
    }
}

fn cmp_lo(a: &VBound, b: &VBound) -> Option<Ordering> {
    match (a, b) {
        (VBound::NegInf, VBound::NegInf) | (VBound::PosInf, VBound::PosInf) => {
            Some(Ordering::Equal)
        }
        (VBound::NegInf, _) | (_, VBound::PosInf) => Some(Ordering::Less),
        (VBound::PosInf, _) | (_, VBound::NegInf) => Some(Ordering::Greater),
        (VBound::Finite { val: va, incl: ia }, VBound::Finite { val: vb, incl: ib }) => {
            Some(cmp_vrad(va, vb)?.then_with(|| (!*ia).cmp(&(!*ib))))
        }
    }
}

fn cmp_hi(a: &VBound, b: &VBound) -> Option<Ordering> {
    match (a, b) {
        (VBound::NegInf, VBound::NegInf) | (VBound::PosInf, VBound::PosInf) => {
            Some(Ordering::Equal)
        }
        (VBound::NegInf, _) | (_, VBound::PosInf) => Some(Ordering::Less),
        (VBound::PosInf, _) | (_, VBound::NegInf) => Some(Ordering::Greater),
        (VBound::Finite { val: va, incl: ia }, VBound::Finite { val: vb, incl: ib }) => {
            Some(cmp_vrad(va, vb)?.then_with(|| ia.cmp(ib)))
        }
    }
}

fn touches_or_overlaps(prev: &VIv, next: &VIv) -> Option<bool> {
    match (&prev.hi, &next.lo) {
        (VBound::PosInf, _) | (_, VBound::NegInf) => Some(true),
        (VBound::NegInf, _) | (_, VBound::PosInf) => Some(false),
        (VBound::Finite { val: a, incl: ia }, VBound::Finite { val: b, incl: ib }) => {
            Some(match cmp_vrad(a, b)? {
                Ordering::Greater => true,
                Ordering::Equal => *ia || *ib,
                Ordering::Less => false,
            })
        }
    }
}
