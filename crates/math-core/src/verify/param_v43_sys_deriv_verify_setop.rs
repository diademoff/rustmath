//! Independent TCB 1D `VRealSet` interval-boolean algebra and integer counting over `VRad`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::num::{VRad, ceil_vrad_i64, cmp_vrad, floor_vrad_i64, v_int_to_rat};

#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub(super) enum VRBound {
    NegInf,
    PosInf,
    Finite { val: VRad, incl: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VRealIv {
    pub(super) lo: VRBound,
    pub(super) hi: VRBound,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum VCard {
    Finite(usize),
    Infinite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VRealSet {
    pub(super) ivs: Vec<VRealIv>,
}

impl VRealSet {
    pub(super) fn empty() -> Self {
        Self { ivs: Vec::new() }
    }

    pub(super) fn all() -> Self {
        Self {
            ivs: vec![VRealIv {
                lo: VRBound::NegInf,
                hi: VRBound::PosInf,
            }],
        }
    }

    pub(super) fn point(val: VRad) -> Self {
        Self {
            ivs: vec![VRealIv {
                lo: VRBound::Finite {
                    val: val.clone(),
                    incl: true,
                },
                hi: VRBound::Finite { val, incl: true },
            }],
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ivs.is_empty()
    }

    pub(super) fn from_raw(mut raw: Vec<VRealIv>) -> Option<Self> {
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
        let mut out: Vec<VRealIv> = Vec::with_capacity(valid.len());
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
        let (mut out, mut cur_lo) = (Vec::new(), VRBound::NegInf);
        for iv in &self.ivs {
            match &iv.lo {
                VRBound::NegInf => {}
                VRBound::Finite { val, incl } => {
                    let seg = VRealIv {
                        lo: cur_lo,
                        hi: VRBound::Finite {
                            val: val.clone(),
                            incl: !*incl,
                        },
                    };
                    if iv_nonempty(&seg)? {
                        out.push(seg);
                    }
                }
                VRBound::PosInf => return None,
            }
            cur_lo = match &iv.hi {
                VRBound::PosInf => return Some(Self { ivs: out }),
                VRBound::Finite { val, incl } => VRBound::Finite {
                    val: val.clone(),
                    incl: !*incl,
                },
                VRBound::NegInf => return None,
            };
        }
        let tail = VRealIv {
            lo: cur_lo,
            hi: VRBound::PosInf,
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

    pub(super) fn contains(&self, pt: &VRad) -> Option<bool> {
        for iv in &self.ivs {
            if bound_above(&iv.lo, pt)? && bound_below(&iv.hi, pt)? {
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
            let (VRBound::Finite { val: l, .. }, VRBound::Finite { val: r, .. }) = (&iv.lo, &iv.hi)
            else {
                return Some(VCard::Infinite);
            };
            if cmp_vrad(l, r)? != Ordering::Equal {
                return Some(VCard::Infinite);
            }
        }
        Some(VCard::Finite(self.ivs.len()))
    }

    pub(super) fn int_card(&self) -> Option<VCard> {
        let mut total = 0usize;
        for iv in &self.ivs {
            let Some((first, last)) = iv_int_span(iv)? else {
                return Some(VCard::Infinite);
            };
            if last >= first {
                total = total
                    .checked_add(usize::try_from(last.checked_sub(first)?.checked_add(1)?).ok()?)?;
            }
        }
        Some(VCard::Finite(total))
    }

    pub(super) fn from_cells(pts: &[VRad], pt_in: &[bool], open_in: &[bool]) -> Option<Self> {
        if open_in.len() != pts.len() + 1 || pt_in.len() != pts.len() {
            return None;
        }
        let mut raw = Vec::new();
        for (i, &hold) in open_in.iter().enumerate() {
            if hold {
                let lo = if i == 0 {
                    VRBound::NegInf
                } else {
                    VRBound::Finite {
                        val: pts[i - 1].clone(),
                        incl: false,
                    }
                };
                let hi = if i == pts.len() {
                    VRBound::PosInf
                } else {
                    VRBound::Finite {
                        val: pts[i].clone(),
                        incl: false,
                    }
                };
                raw.push(VRealIv { lo, hi });
            }
        }
        for (i, &hold) in pt_in.iter().enumerate() {
            if hold {
                raw.push(VRealIv {
                    lo: VRBound::Finite {
                        val: pts[i].clone(),
                        incl: true,
                    },
                    hi: VRBound::Finite {
                        val: pts[i].clone(),
                        incl: true,
                    },
                });
            }
        }
        Self::from_raw(raw)
    }
}

fn bound_above(lo: &VRBound, pt: &VRad) -> Option<bool> {
    match lo {
        VRBound::NegInf => Some(true),
        VRBound::PosInf => Some(false),
        VRBound::Finite { val, incl } => Some(match cmp_vrad(pt, val)? {
            Ordering::Greater => true,
            Ordering::Equal => *incl,
            Ordering::Less => false,
        }),
    }
}

fn bound_below(hi: &VRBound, pt: &VRad) -> Option<bool> {
    match hi {
        VRBound::PosInf => Some(true),
        VRBound::NegInf => Some(false),
        VRBound::Finite { val, incl } => Some(match cmp_vrad(pt, val)? {
            Ordering::Less => true,
            Ordering::Equal => *incl,
            Ordering::Greater => false,
        }),
    }
}

fn iv_int_span(iv: &VRealIv) -> Option<Option<(i64, i64)>> {
    let (
        VRBound::Finite { val: lo, incl: li },
        VRBound::Finite {
            val: hi,
            incl: hi_i,
        },
    ) = (&iv.lo, &iv.hi)
    else {
        return Some(None);
    };
    let c = ceil_vrad_i64(lo)?;
    let first = if !*li && cmp_vrad(lo, &VRad::from_rat(&v_int_to_rat(c)))? == Ordering::Equal {
        c.checked_add(1)?
    } else {
        c
    };
    let f = floor_vrad_i64(hi)?;
    let last = if !*hi_i && cmp_vrad(hi, &VRad::from_rat(&v_int_to_rat(f)))? == Ordering::Equal {
        f.checked_sub(1)?
    } else {
        f
    };
    Some(Some((first, last)))
}

fn iv_nonempty(iv: &VRealIv) -> Option<bool> {
    match (&iv.lo, &iv.hi) {
        (VRBound::PosInf, _) | (_, VRBound::NegInf) => Some(false),
        (VRBound::NegInf, _) | (_, VRBound::PosInf) => Some(true),
        (VRBound::Finite { val: l, incl: li }, VRBound::Finite { val: r, incl: ri }) => {
            Some(match cmp_vrad(l, r)? {
                Ordering::Less => true,
                Ordering::Equal => *li && *ri,
                Ordering::Greater => false,
            })
        }
    }
}

fn cmp_lo(a: &VRBound, b: &VRBound) -> Option<Ordering> {
    match (a, b) {
        (VRBound::NegInf, VRBound::NegInf) | (VRBound::PosInf, VRBound::PosInf) => {
            Some(Ordering::Equal)
        }
        (VRBound::NegInf, _) | (_, VRBound::PosInf) => Some(Ordering::Less),
        (VRBound::PosInf, _) | (_, VRBound::NegInf) => Some(Ordering::Greater),
        (VRBound::Finite { val: va, incl: ia }, VRBound::Finite { val: vb, incl: ib }) => {
            Some(cmp_vrad(va, vb)?.then_with(|| (!*ia).cmp(&(!*ib))))
        }
    }
}

fn cmp_hi(a: &VRBound, b: &VRBound) -> Option<Ordering> {
    match (a, b) {
        (VRBound::NegInf, VRBound::NegInf) | (VRBound::PosInf, VRBound::PosInf) => {
            Some(Ordering::Equal)
        }
        (VRBound::NegInf, _) | (_, VRBound::PosInf) => Some(Ordering::Less),
        (VRBound::PosInf, _) | (_, VRBound::NegInf) => Some(Ordering::Greater),
        (VRBound::Finite { val: va, incl: ia }, VRBound::Finite { val: vb, incl: ib }) => {
            Some(cmp_vrad(va, vb)?.then_with(|| ia.cmp(ib)))
        }
    }
}

fn touches_or_overlaps(prev: &VRealIv, next: &VRealIv) -> Option<bool> {
    match (&prev.hi, &next.lo) {
        (VRBound::PosInf, _) | (_, VRBound::NegInf) => Some(true),
        (VRBound::NegInf, _) | (_, VRBound::PosInf) => Some(false),
        (VRBound::Finite { val: a, incl: ia }, VRBound::Finite { val: b, incl: ib }) => {
            Some(match cmp_vrad(a, b)? {
                Ordering::Greater => true,
                Ordering::Equal => *ia || *ib,
                Ordering::Less => false,
            })
        }
    }
}
