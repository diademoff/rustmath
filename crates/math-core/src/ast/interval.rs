//! Real interval endpoints, bounds and canonical intervals.

use core::fmt;

use super::{Expr, Unsupported};

/// Real interval endpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Endpoint {
    /// Negative infinity.
    NegInf,
    /// A finite exact expression.
    Finite(Expr),
    /// Positive infinity.
    PosInf,
}

/// Interval bound. Infinite bounds are always exclusive.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Bound {
    endpoint: Endpoint,
    inclusive: bool,
}

impl Bound {
    /// Builds `(-inf`.
    #[must_use]
    pub fn neg_inf() -> Self {
        Self {
            endpoint: Endpoint::NegInf,
            inclusive: false,
        }
    }

    /// Builds `+inf)`.
    #[must_use]
    pub fn pos_inf() -> Self {
        Self {
            endpoint: Endpoint::PosInf,
            inclusive: false,
        }
    }

    /// Builds an open finite bound.
    #[must_use]
    pub fn open(value: Expr) -> Self {
        Self {
            endpoint: Endpoint::Finite(value),
            inclusive: false,
        }
    }

    /// Builds a closed finite bound.
    #[must_use]
    pub fn closed(value: Expr) -> Self {
        Self {
            endpoint: Endpoint::Finite(value),
            inclusive: true,
        }
    }

    /// Returns the endpoint.
    #[must_use]
    pub fn endpoint(&self) -> &Endpoint {
        &self.endpoint
    }

    /// Returns whether the bound includes its finite endpoint.
    #[must_use]
    pub fn is_inclusive(&self) -> bool {
        self.inclusive
    }
}

/// Canonical non-empty real interval.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Interval {
    lower: Bound,
    upper: Bound,
}

impl Interval {
    /// Returns true when `(lower, upper)` satisfies the structural infinity invariants.
    #[must_use]
    pub(crate) fn bounds_valid(lower: &Bound, upper: &Bound) -> bool {
        !(matches!(lower.endpoint(), Endpoint::PosInf)
            || matches!(upper.endpoint(), Endpoint::NegInf)
            || (lower.is_inclusive() && !matches!(lower.endpoint(), Endpoint::Finite(_)))
            || (upper.is_inclusive() && !matches!(upper.endpoint(), Endpoint::Finite(_))))
    }

    /// Builds an interval, rejecting structurally invalid infinities.
    ///
    /// # Errors
    ///
    /// Returns [`Unsupported::OutOfScope`] when the lower endpoint is `+inf`,
    /// the upper endpoint is `-inf`, or an infinite bound is inclusive.
    pub fn new(lower: Bound, upper: Bound) -> Result<Self, Unsupported> {
        if !Self::bounds_valid(&lower, &upper) {
            return Err(Unsupported::OutOfScope("invalid_interval"));
        }
        Ok(Self { lower, upper })
    }

    /// Returns the whole real line `(-inf, +inf)`.
    #[must_use]
    pub fn all_reals() -> Self {
        Self {
            lower: Bound::neg_inf(),
            upper: Bound::pos_inf(),
        }
    }

    /// Returns the degenerate interval `[value, value]`.
    #[must_use]
    pub fn point(value: Expr) -> Self {
        Self {
            lower: Bound::closed(value.clone()),
            upper: Bound::closed(value),
        }
    }

    /// Returns the lower bound.
    #[must_use]
    pub fn lower(&self) -> &Bound {
        &self.lower
    }

    /// Returns the upper bound.
    #[must_use]
    pub fn upper(&self) -> &Bound {
        &self.upper
    }
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if self.lower.is_inclusive() { "[" } else { "(" })?;
        write_endpoint(f, &self.lower)?;
        f.write_str(", ")?;
        write_endpoint(f, &self.upper)?;
        f.write_str(if self.upper.is_inclusive() { "]" } else { ")" })
    }
}

fn write_endpoint(f: &mut fmt::Formatter<'_>, bound: &Bound) -> fmt::Result {
    match bound.endpoint() {
        Endpoint::NegInf => f.write_str("-inf"),
        Endpoint::Finite(value) => write!(f, "{value}"),
        Endpoint::PosInf => f.write_str("+inf"),
    }
}
