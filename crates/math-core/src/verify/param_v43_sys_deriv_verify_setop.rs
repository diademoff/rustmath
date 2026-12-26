//! Interval endpoints ordered by the checker's independent radical arithmetic.

use super::num::{VRad, cmp_vrad};
use crate::canon::interval::real_set;

pub(super) use real_set::Card as VCard;
pub(super) type VRBound = real_set::Bound<VRad>;
pub(super) type VRealSet = real_set::RealSet<VRad>;

impl real_set::RealPoint for VRad {
    fn compare(&self, other: &Self) -> Option<core::cmp::Ordering> {
        cmp_vrad(self, other)
    }
}

impl real_set::LatticePoint for VRad {
    fn integer(n: i64) -> Self {
        Self::from_rat(&super::num::v_int_to_rat(n))
    }
}
