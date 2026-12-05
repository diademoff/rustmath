//! Parameterized M1-M3, M4-pending, and stress problem family modules.

pub mod helpers;
pub mod m1_arith;
pub mod m1_linear;
pub mod m1_quad;
pub mod m2_eq_alg;
pub mod m2_eq_trans;
pub mod m2_expr;
pub mod m2_ineq;
pub mod m2_param;
pub mod m2_systems;
pub mod m3_area;
pub mod m3_deriv;
pub mod m3_int_def;
pub mod m3_int_indef;
pub mod m3_limits;
pub mod m3_trig;
pub mod m4_pending;
pub mod stress;

use crate::registry::FamilySpec;

/// Collects every static [`FamilySpec`] from all tier modules.
#[must_use]
pub fn register_all_families() -> Vec<&'static FamilySpec> {
    let groups: &[&[FamilySpec]] = &[
        m1_arith::FAMILIES,
        m1_linear::FAMILIES,
        m1_quad::FAMILIES,
        m2_expr::FAMILIES,
        m2_eq_alg::FAMILIES,
        m2_eq_trans::FAMILIES,
        m2_ineq::FAMILIES,
        m2_param::FAMILIES,
        m2_systems::FAMILIES,
        m3_trig::FAMILIES,
        m3_deriv::FAMILIES,
        m3_limits::FAMILIES,
        m3_int_indef::FAMILIES,
        m3_int_def::FAMILIES,
        m3_area::FAMILIES,
        m4_pending::FAMILIES,
        stress::FAMILIES,
    ];
    groups.iter().flat_map(|slice| slice.iter()).collect()
}
