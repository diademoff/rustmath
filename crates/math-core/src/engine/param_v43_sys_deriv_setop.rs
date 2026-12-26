//! Interval endpoints ordered by the solver's radical arithmetic.

use super::num::{RadNum, cmp_rad};
use crate::canon::interval::real_set;

pub(super) use real_set::Card;
pub(super) type RBound = real_set::Bound<RadNum>;
pub(super) type RealIv = real_set::Interval<RadNum>;
pub(super) type RealSet = real_set::RealSet<RadNum>;

impl real_set::RealPoint for RadNum {
    fn compare(&self, other: &Self) -> Option<core::cmp::Ordering> {
        cmp_rad(self, other)
    }
}

impl real_set::LatticePoint for RadNum {
    fn integer(n: i64) -> Self {
        Self::from_rat(&super::num::int_to_rat(n))
    }
}
