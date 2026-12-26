//! Intermediate representation for 1D parametric quantifier, cardinality,
//! range-inclusion, and root-location queries.
#![forbid(unsafe_code)]

use crate::ast::{RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Exact real number `base + coeff * sqrt(rad)` where `base, coeff, rad` lie
/// in the same quadratic field `Q(sqrt(d))` and `rad >= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RadicalNum {
    pub(super) base: QuadSurd,
    pub(super) coeff: QuadSurd,
    pub(super) rad: QuadSurd,
}

impl RadicalNum {
    /// Wraps a `QuadSurd` with zero outer radical part.
    pub(super) fn from_surd(value: QuadSurd) -> Self {
        Self {
            base: value,
            coeff: QuadSurd::from_rat(&Rat::zero()),
            rad: QuadSurd::from_rat(&Rat::one()),
        }
    }

    /// Wraps a rational number.
    pub(super) fn from_rat(value: &Rat) -> Self {
        Self::from_surd(QuadSurd::from_rat(value))
    }

    /// Builds `base + coeff * sqrt(rad)`, failing when `rad < 0`.
    pub(super) fn new(base: QuadSurd, coeff: QuadSurd, rad: QuadSurd) -> Option<Self> {
        let rsign = rad.sign_real().ok()?;
        if rsign == core::cmp::Ordering::Less {
            return None;
        }
        if coeff.is_zero() || rsign == core::cmp::Ordering::Equal {
            return Some(Self::from_surd(base));
        }
        if rad.b().is_zero() && rad.a().is_one() {
            let sum = base.checked_add(&coeff).ok()?;
            return Some(Self::from_surd(sum));
        }
        Some(Self { base, coeff, rad })
    }
}

/// Real interval endpoint over `RadicalNum`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub(super) enum RBound {
    NegInf,
    PosInf,
    Finite { val: RadicalNum, incl: bool },
}

/// Non-empty real interval over `RadicalNum`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RealIv {
    pub(super) lo: RBound,
    pub(super) hi: RBound,
}

/// Canonical sorted, disjoint, coalesced finite union of real intervals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RealSet {
    pub(super) ivs: Vec<RealIv>,
}

/// Cardinality of a 1D real set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Card {
    Finite(usize),
    Infinite,
}

/// Domain endpoint for `x` that may be infinite, constant, or polynomial in `param`.
#[derive(Clone, Debug)]
pub(super) enum EndSpec {
    NegInf,
    PosInf,
    Poly(UniPoly),
}

/// One interval of a variable domain specification.
#[derive(Clone, Debug)]
pub(super) struct DomIv {
    pub(super) lo: EndSpec,
    pub(super) lo_incl: bool,
    pub(super) hi: EndSpec,
    pub(super) hi_incl: bool,
}

/// Domain `D(param) subseteq R`: union of intervals minus excluded points.
#[derive(Clone, Debug)]
pub(super) struct VarDom {
    pub(super) ivs: Vec<DomIv>,
    pub(super) excl: Vec<UniPoly>,
}

impl VarDom {
    /// Full real line `(-inf, +inf)`.
    pub(super) fn all_reals() -> Self {
        Self {
            ivs: vec![DomIv {
                lo: EndSpec::NegInf,
                lo_incl: false,
                hi: EndSpec::PosInf,
                hi_incl: false,
            }],
            excl: Vec::new(),
        }
    }

    /// Single interval `(lo, hi)` with inclusivity flags.
    pub(super) fn single(lo: EndSpec, lo_incl: bool, hi: EndSpec, hi_incl: bool) -> Self {
        Self {
            ivs: vec![DomIv {
                lo,
                lo_incl,
                hi,
                hi_incl,
            }],
            excl: Vec::new(),
        }
    }

    /// Single constant rational interval.
    pub(super) fn const_iv(lo: Option<(Rat, bool)>, hi: Option<(Rat, bool)>) -> Self {
        let (lo_s, lo_i) = match lo {
            Some((r, inc)) => (EndSpec::Poly(UniPoly::constant(r)), inc),
            None => (EndSpec::NegInf, false),
        };
        let (hi_s, hi_i) = match hi {
            Some((r, inc)) => (EndSpec::Poly(UniPoly::constant(r)), inc),
            None => (EndSpec::PosInf, false),
        };
        Self::single(lo_s, lo_i, hi_s, hi_i)
    }

    /// Collects all finite polynomial endpoints and excluded points in `param`.
    pub(super) fn finite_polys(&self) -> Vec<&UniPoly> {
        let mut out = Vec::new();
        for iv in &self.ivs {
            if let EndSpec::Poly(p) = &iv.lo {
                out.push(p);
            }
            if let EndSpec::Poly(p) = &iv.hi {
                out.push(p);
            }
        }
        for ex in &self.excl {
            out.push(ex);
        }
        out
    }
}

/// Polynomial in `x` with coefficients in `Q[param]`, stored dense low-to-high.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BiPoly {
    pub(super) coeffs: Vec<UniPoly>,
}

impl BiPoly {
    /// Constant polynomial `1`.
    pub(super) fn one() -> Self {
        Self {
            coeffs: vec![UniPoly::one()],
        }
    }

    /// Builds a trimmed `BiPoly` from low-to-high `UniPoly` coefficients.
    pub(super) fn from_coeffs(mut coeffs: Vec<UniPoly>) -> Self {
        while coeffs.last().is_some_and(UniPoly::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    /// Converts a bivariate `MultiPoly` in `(x, param)` into a `BiPoly` in `x`.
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

    /// Degree in `x`, or `None` for zero.
    pub(super) fn deg_x(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    /// Coefficient of `x^k`, or zero if past the end.
    pub(super) fn coeff(&self, k: usize) -> UniPoly {
        self.coeffs.get(k).cloned().unwrap_or_else(UniPoly::zero)
    }
}

/// Boolean predicate in `x` with parameter `param`.
#[derive(Clone, Debug)]
pub(super) enum BodyPred {
    /// Rational relation `den != 0 && num / den op 0` with `deg_x <= 2`.
    RatRel {
        op: RelOp,
        num: BiPoly,
        den: BiPoly,
    },
    /// Factored rational relation `prod(num_i^e_i) / prod(den_j^f_j) op 0`, each `deg_x <= 2`.
    FactoredRel {
        op: RelOp,
        num_factors: Vec<(BiPoly, u32)>,
        den_factors: Vec<(BiPoly, u32)>,
    },
    And(Vec<BodyPred>),
    Or(Vec<BodyPred>),
    Not(Box<BodyPred>),
    Implies(Box<BodyPred>, Box<BodyPred>),
    True,
}

/// 1D quantifier kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum QuantKind {
    ForAll,
    Exists,
    NotExists,
    ExistsUnique,
}

/// Constraint on ordered roots `r_1 <= r_2` of a parametric quadratic.
#[derive(Clone, Debug)]
pub(super) enum RootConstraint {
    Distinct,
    CmpBound {
        root_idx: u8,
        op: RelOp,
        bound: UniPoly,
    },
}

/// Top-level query node over one free parameter `param`.
#[derive(Clone, Debug)]
pub(super) enum QueryNode {
    Quant1D {
        kind: QuantKind,
        dom: VarDom,
        body: BodyPred,
    },
    CardConst {
        dom: VarDom,
        body: BodyPred,
        op: RelOp,
        target: usize,
    },
    CardCmp {
        dom1: VarDom,
        body1: BodyPred,
        op: RelOp,
        dom2: VarDom,
        body2: BodyPred,
    },
    /// Root count of `A(p) u^2 + B(p) u + C(p) = 0` where `u = (x - shift(p))^2`.
    EvenCardConst {
        shift: UniPoly,
        x_dom: VarDom,
        u_poly: BiPoly,
        op: RelOp,
        target: usize,
    },
    /// Compare root counts on two `x`-domains for `u = (x - shift(p))^2`.
    EvenCardCmp {
        shift: UniPoly,
        x_dom1: VarDom,
        x_dom2: VarDom,
        u_poly: BiPoly,
        op: RelOp,
    },
    SetSubset {
        lhs_dom: VarDom,
        lhs_body: BodyPred,
        nonempty: bool,
        rhs_dom: VarDom,
        rhs_body: BodyPred,
    },
    SetEq {
        lhs_dom: VarDom,
        lhs_body: BodyPred,
        rhs_dom: VarDom,
        rhs_body: BodyPred,
    },
    RangeSubset {
        target: DomIv,
        dom: VarDom,
        num: BiPoly,
        den: BiPoly,
    },
    RootLoc {
        quad: BiPoly,
        constraints: Vec<RootConstraint>,
    },
    And(Vec<QueryNode>),
    Or(Vec<QueryNode>),
}

/// Complete single-parameter query ready for exact 1D CAD cell scanning.
#[derive(Clone, Debug)]
pub(super) struct QueryTask {
    pub(super) param: SymbolId,
    pub(super) param_dom: VarDom,
    pub(super) node: QueryNode,
}
