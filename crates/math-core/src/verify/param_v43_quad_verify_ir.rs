//! Independent TCB intermediate representation for parametric quantifier,
//! cardinality, range-inclusion, and root-location verification.
#![forbid(unsafe_code)]

use crate::ast::{RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Exact real number `base + coeff * sqrt(rad)` over one `Q(sqrt(d))` field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VRadical {
    pub(super) base: QuadSurd,
    pub(super) coeff: QuadSurd,
    pub(super) rad: QuadSurd,
}

impl VRadical {
    pub(super) fn from_surd(value: QuadSurd) -> Self {
        Self {
            base: value,
            coeff: QuadSurd::from_rat(&Rat::zero()),
            rad: QuadSurd::from_rat(&Rat::one()),
        }
    }

    pub(super) fn from_rat(value: &Rat) -> Self {
        Self::from_surd(QuadSurd::from_rat(value))
    }

    pub(super) fn new(base: QuadSurd, coeff: QuadSurd, rad: QuadSurd) -> Option<Self> {
        let rs = rad.sign_real().ok()?;
        if rs == core::cmp::Ordering::Less {
            return None;
        }
        if coeff.is_zero() || rs == core::cmp::Ordering::Equal {
            return Some(Self::from_surd(base));
        }
        if rad.b().is_zero() && rad.a().is_one() {
            return Some(Self::from_surd(base.checked_add(&coeff).ok()?));
        }
        Some(Self { base, coeff, rad })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub(super) enum VBound {
    NegInf,
    PosInf,
    Finite { val: VRadical, incl: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VIv {
    pub(super) lo: VBound,
    pub(super) hi: VBound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VSet {
    pub(super) ivs: Vec<VIv>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum VCard {
    Finite(usize),
    Infinite,
}

#[derive(Clone, Debug)]
pub(super) enum VEnd {
    NegInf,
    PosInf,
    Poly(UniPoly),
}

#[derive(Clone, Debug)]
pub(super) struct VDomIv {
    pub(super) lo: VEnd,
    pub(super) lo_incl: bool,
    pub(super) hi: VEnd,
    pub(super) hi_incl: bool,
}

#[derive(Clone, Debug)]
pub(super) struct VDom {
    pub(super) ivs: Vec<VDomIv>,
    pub(super) excl: Vec<UniPoly>,
}

impl VDom {
    pub(super) fn all_reals() -> Self {
        Self {
            ivs: vec![VDomIv {
                lo: VEnd::NegInf,
                lo_incl: false,
                hi: VEnd::PosInf,
                hi_incl: false,
            }],
            excl: Vec::new(),
        }
    }

    pub(super) fn single(lo: VEnd, lo_incl: bool, hi: VEnd, hi_incl: bool) -> Self {
        Self {
            ivs: vec![VDomIv {
                lo,
                lo_incl,
                hi,
                hi_incl,
            }],
            excl: Vec::new(),
        }
    }

    pub(super) fn const_iv(lo: Option<(Rat, bool)>, hi: Option<(Rat, bool)>) -> Self {
        let (lo_s, lo_i) = match lo {
            Some((r, inc)) => (VEnd::Poly(UniPoly::constant(r)), inc),
            None => (VEnd::NegInf, false),
        };
        let (hi_s, hi_i) = match hi {
            Some((r, inc)) => (VEnd::Poly(UniPoly::constant(r)), inc),
            None => (VEnd::PosInf, false),
        };
        Self::single(lo_s, lo_i, hi_s, hi_i)
    }

    pub(super) fn finite_polys(&self) -> Vec<&UniPoly> {
        let mut out = Vec::new();
        for iv in &self.ivs {
            if let VEnd::Poly(p) = &iv.lo {
                out.push(p);
            }
            if let VEnd::Poly(p) = &iv.hi {
                out.push(p);
            }
        }
        for ex in &self.excl {
            out.push(ex);
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VBiPoly {
    pub(super) coeffs: Vec<UniPoly>,
}

impl VBiPoly {
    pub(super) fn one() -> Self {
        Self {
            coeffs: vec![UniPoly::one()],
        }
    }

    pub(super) fn from_coeffs(mut coeffs: Vec<UniPoly>) -> Self {
        while coeffs.last().is_some_and(UniPoly::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub(super) fn from_multi(poly: &MultiPoly, x: &SymbolId, param: &SymbolId) -> Option<Self> {
        let grouped = poly.coeffs_in(x);
        let deg = grouped.keys().next_back().copied().unwrap_or(0);
        if deg > 4 {
            return None;
        }
        let mut coeffs = Vec::with_capacity(usize::try_from(deg).ok()? + 1);
        for k in 0..=deg {
            let c_poly = grouped.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
            let uni = UniPoly::from_expr(&c_poly.to_expr(), param).ok()??;
            coeffs.push(uni);
        }
        Some(Self::from_coeffs(coeffs))
    }

    pub(super) fn deg_x(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    pub(super) fn coeff(&self, k: usize) -> UniPoly {
        self.coeffs.get(k).cloned().unwrap_or_else(UniPoly::zero)
    }
}

#[derive(Clone, Debug)]
pub(super) enum VPred {
    RatRel {
        op: RelOp,
        num: VBiPoly,
        den: VBiPoly,
    },
    FactoredRel {
        op: RelOp,
        num_factors: Vec<(VBiPoly, u32)>,
        den_factors: Vec<(VBiPoly, u32)>,
    },
    And(Vec<VPred>),
    Or(Vec<VPred>),
    Not(Box<VPred>),
    Implies(Box<VPred>, Box<VPred>),
    True,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VQuant {
    ForAll,
    Exists,
    NotExists,
    ExistsUnique,
}

#[derive(Clone, Debug)]
pub(super) enum VRootCons {
    Distinct,
    CmpBound {
        root_idx: u8,
        op: RelOp,
        bound: UniPoly,
    },
}

#[derive(Clone, Debug)]
pub(super) enum VNode {
    Quant1D {
        kind: VQuant,
        dom: VDom,
        body: VPred,
    },
    CardConst {
        dom: VDom,
        body: VPred,
        op: RelOp,
        target: usize,
    },
    CardCmp {
        dom1: VDom,
        body1: VPred,
        op: RelOp,
        dom2: VDom,
        body2: VPred,
    },
    EvenCardConst {
        shift: UniPoly,
        x_dom: VDom,
        u_poly: VBiPoly,
        op: RelOp,
        target: usize,
    },
    EvenCardCmp {
        shift: UniPoly,
        x_dom1: VDom,
        x_dom2: VDom,
        u_poly: VBiPoly,
        op: RelOp,
    },
    SetSubset {
        lhs_dom: VDom,
        lhs_body: VPred,
        nonempty: bool,
        rhs_dom: VDom,
        rhs_body: VPred,
    },
    SetEq {
        lhs_dom: VDom,
        lhs_body: VPred,
        rhs_dom: VDom,
        rhs_body: VPred,
    },
    RangeSubset {
        target: VDomIv,
        dom: VDom,
        num: VBiPoly,
        den: VBiPoly,
    },
    RootLoc {
        quad: VBiPoly,
        constraints: Vec<VRootCons>,
    },
    And(Vec<VNode>),
    Or(Vec<VNode>),
}

#[derive(Clone, Debug)]
pub(super) struct VTask {
    pub(super) param: SymbolId,
    pub(super) param_dom: VDom,
    pub(super) node: VNode,
}
