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

use crate::canon::interval::real_set;
pub(super) use real_set::Card as VCard;
pub(super) type VBound = real_set::Bound<VRadical>;
pub(super) type VIv = real_set::Interval<VRadical>;
pub(super) type VSet = real_set::RealSet<VRadical>;

impl real_set::RealPoint for VRadical {
    fn compare(&self, other: &Self) -> Option<core::cmp::Ordering> {
        super::alg::cmp_vrad(self, other)
    }
}

pub(super) use crate::canon::interval::domain::{DomIv as VDomIv, EndSpec as VEnd, VarDom as VDom};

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
