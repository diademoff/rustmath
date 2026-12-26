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

use crate::canon::interval::real_set;
pub(super) use real_set::Card;
pub(super) type RBound = real_set::Bound<RadNum>;
pub(super) type RealIv = real_set::Interval<RadNum>;
pub(super) type RealSet = real_set::RealSet<RadNum>;

impl real_set::RealPoint for RadNum {
    fn compare(&self, other: &Self) -> Option<core::cmp::Ordering> {
        super::num::cmp_rad(self, other)
    }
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

pub(super) use crate::canon::interval::domain::{EndSpec, VarDom};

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
