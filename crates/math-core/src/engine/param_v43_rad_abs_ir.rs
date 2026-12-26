//! Intermediate representation for v4.3.0 parametric radical and absolute-value
//! queries and case-split problems.
#![forbid(unsafe_code)]

use crate::ast::{RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Exact real number `base + coeff * sqrt(rad)` where `base, coeff, rad` lie
/// in the same quadratic field `Q(sqrt(d))` and `rad >= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RadNum {
    pub(super) base: QuadSurd,
    pub(super) coeff: QuadSurd,
    pub(super) rad: QuadSurd,
}

impl RadNum {
    /// Wraps a `QuadSurd` with zero outer radical part.
    pub(super) fn from_surd(value: QuadSurd) -> Self {
        Self {
            base: value,
            coeff: QuadSurd::from_rat(&Rat::zero()),
            rad: QuadSurd::from_rat(&Rat::one()),
        }
    }

    /// Wraps an exact rational number.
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
        if base.b().is_zero() && coeff.b().is_zero() && rad.b().is_zero() {
            let root = QuadSurd::from_sqrt_rat(rad.a()).ok()?;
            let scaled = root.checked_mul(&coeff).ok()?;
            let sum = base.checked_add(&scaled).ok()?;
            return Some(Self::from_surd(sum));
        }
        Some(Self { base, coeff, rad })
    }

    /// Returns the exact `QuadSurd` when `coeff == 0`.
    pub(super) fn as_surd(&self) -> Option<&QuadSurd> {
        self.coeff.is_zero().then_some(&self.base)
    }
}

/// Real interval endpoint over `RadNum`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub(super) enum RBound {
    NegInf,
    PosInf,
    Finite { val: RadNum, incl: bool },
}

/// Non-empty real interval over `RadNum`.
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

/// Exact cardinality of a 1D real set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Card {
    Finite(usize),
    Infinite,
}

/// Polynomial in `x` with coefficients in `Q[param]`, stored low-to-high.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BiPoly {
    pub(super) coeffs: Vec<UniPoly>,
}

impl BiPoly {
    /// Zero polynomial.
    pub(super) fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    /// Constant polynomial `1`.
    pub(super) fn one() -> Self {
        Self {
            coeffs: vec![UniPoly::one()],
        }
    }

    /// Constant polynomial in `x` equal to `c(param)`.
    pub(super) fn from_param(c: UniPoly) -> Self {
        Self::from_coeffs(vec![c])
    }

    /// Trims trailing zero coefficients.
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

    /// Degree in `x`, or `None` for the zero polynomial.
    pub(super) fn deg_x(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    /// True for the zero polynomial.
    pub(super) fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    /// Coefficient of `x^k`, or zero past the end.
    pub(super) fn coeff(&self, k: usize) -> UniPoly {
        self.coeffs.get(k).cloned().unwrap_or_else(UniPoly::zero)
    }

    /// Leading coefficient in `x`.
    pub(super) fn lead(&self) -> Option<&UniPoly> {
        self.coeffs.last()
    }
}

/// Domain endpoint for `x` that may be infinite or polynomial in `param`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum EndSpec {
    NegInf,
    PosInf,
    Poly(UniPoly),
}

/// One interval of a variable domain specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DomIv {
    pub(super) lo: EndSpec,
    pub(super) lo_incl: bool,
    pub(super) hi: EndSpec,
    pub(super) hi_incl: bool,
}

/// Domain `D(param) subseteq R`: union of intervals minus excluded points.
#[derive(Clone, Debug, PartialEq, Eq)]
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

/// Expression over `(x, param)` built from `BiPoly`, `Abs`, `Sqrt`, and field ops.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum RadAbsExpr {
    Poly(BiPoly),
    Abs(Box<RadAbsExpr>),
    Sqrt(Box<RadAbsExpr>),
    Add(Vec<RadAbsExpr>),
    Mul(Vec<RadAbsExpr>),
    Div(Box<RadAbsExpr>, Box<RadAbsExpr>),
}

/// Atomic relation `lhs <op> rhs` in `(x, param)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RelAtom {
    pub(super) op: RelOp,
    pub(super) lhs: RadAbsExpr,
    pub(super) rhs: RadAbsExpr,
}

/// Boolean predicate in `x` with parameter `param`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(dead_code)]
pub(super) enum Pred {
    Atom(RelAtom),
    And(Vec<Pred>),
    Or(Vec<Pred>),
    Implies(Box<Pred>, Box<Pred>),
    Iff(Box<Pred>, Box<Pred>),
    Not(Box<Pred>),
    True,
    False,
}

/// Top-level query mode for solving FOR `param`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum QueryKind {
    ForAll,
    Exists,
    NotExists,
    ExistsUnique,
    CardCmp(RelOp, usize),
    NonEmptySubset(VarDom),
    SetEqDom(VarDom),
    /// 2D diamond/circle count: `u = |x| >= 0`, `v = (d - c1*u)/c2 >= 0`, weighted multiplicity.
    WeightedSym2D {
        c1: Rat,
        c2: Rat,
        d_poly: UniPoly,
        op: RelOp,
        target: usize,
    },
}

/// Complete single-parameter Part B query task.
#[derive(Clone, Debug)]
pub(super) struct QueryTask {
    pub(super) param: SymbolId,
    pub(super) param_dom: VarDom,
    pub(super) x_dom: VarDom,
    pub(super) body: Pred,
    pub(super) kind: QueryKind,
}

/// Part A parametric case-split task in `(var, param)`.
#[derive(Clone, Debug)]
pub(super) struct SplitTask {
    pub(super) var: SymbolId,
    pub(super) param: SymbolId,
    pub(super) param_dom: VarDom,
    pub(super) x_dom: VarDom,
    pub(super) rel: RelAtom,
    pub(super) is_eq: bool,
}
