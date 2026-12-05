//! M3 calculus constructors and infinity predicates for [`Expr`].

use super::{Expr, LimitDir, MathConst, SymbolId};
use crate::num::Int;

/// Highest derivative order accepted by both the engine and verifier.
pub const MAX_DERIV_ORDER: u8 = 6;

impl Expr {
    /// Builds a derivative of `body` with respect to `var`.
    #[must_use]
    pub fn deriv(body: Self, var: Option<SymbolId>, order: u8) -> Self {
        Self::Deriv {
            body: Box::new(body),
            var,
            order,
        }
    }

    /// Builds a limit of `body` at `point` in direction `dir`.
    #[must_use]
    pub fn limit(body: Self, var: Option<SymbolId>, point: Self, dir: LimitDir) -> Self {
        Self::Limit {
            body: Box::new(body),
            var,
            point: Box::new(point),
            dir,
        }
    }

    /// Builds an indefinite (`bounds: None`) or definite integral.
    #[must_use]
    pub fn integral(body: Self, var: Option<SymbolId>, bounds: Option<(Self, Self)>) -> Self {
        Self::Integral {
            body: Box::new(body),
            var,
            bounds: bounds.map(|(lower, upper)| (Box::new(lower), Box::new(upper))),
        }
    }

    /// Builds an evaluation bar `body|_lower^upper`.
    #[must_use]
    pub fn eval_bar(body: Self, var: Option<SymbolId>, lower: Self, upper: Self) -> Self {
        Self::EvalBar {
            body: Box::new(body),
            var,
            lower: Box::new(lower),
            upper: Box::new(upper),
        }
    }

    /// Builds positive infinity.
    #[must_use]
    pub fn infinity() -> Self {
        Self::Const(MathConst::Infinity)
    }

    /// Builds negative infinity as `-1 * Infinity`.
    #[must_use]
    pub fn neg_infinity() -> Self {
        Self::Mul(vec![Self::int(-1), Self::infinity()])
    }

    /// Returns true when this node is positive infinity.
    #[must_use]
    pub fn is_pos_infinity(&self) -> bool {
        matches!(self, Self::Const(MathConst::Infinity))
    }

    /// Returns true when this node is negative infinity.
    #[must_use]
    pub fn is_neg_infinity(&self) -> bool {
        matches!(
            self,
            Self::Mul(items)
                if matches!(items.as_slice(),
                    [Self::Int(value), Self::Const(MathConst::Infinity)]
                    if *value == Int::from_i64(-1))
        )
    }
}
