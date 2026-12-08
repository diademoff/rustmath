//! Parameterized M1-M3, M4-pending, and stress problem family modules.

pub mod helpers;
pub mod m1_arith;
pub mod m1_linear;
pub mod m1_quad;
pub mod m2_eq_alg;
pub mod m2_eq_trans;
pub mod m2_expr;
pub mod m2_extra;
pub mod m2_ineq;
pub mod m2_param;
pub mod m2_sys_nonlinear;
pub mod m2_systems;
pub mod m3_area;
pub mod m3_deriv;
pub mod m3_extra;
pub mod m3_int_def;
pub mod m3_int_indef;
pub mod m3_limits;
pub mod m3_trig;
pub mod m3_trig_eq;
pub mod m4_complex_comb;
pub mod m4_conics_funcs;
pub mod m4_extra;
pub mod m4_matrix;
pub mod m4_matrix_vec;
pub mod m4_odes;
pub mod m4_series;
pub mod m4_vector;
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
        m2_extra::FAMILIES,
        m2_ineq::FAMILIES,
        m2_param::FAMILIES,
        m2_systems::FAMILIES,
        m2_sys_nonlinear::FAMILIES,
        m3_trig::FAMILIES,
        m3_trig_eq::FAMILIES,
        m3_deriv::FAMILIES,
        m3_limits::FAMILIES,
        m3_int_indef::FAMILIES,
        m3_int_def::FAMILIES,
        m3_area::FAMILIES,
        m3_extra::FAMILIES,
        m4_complex_comb::FAMILIES,
        m4_matrix::FAMILIES,
        m4_vector::FAMILIES,
        m4_series::FAMILIES,
        m4_conics_funcs::FAMILIES,
        m4_extra::FAMILIES,
        m4_odes::FAMILIES,
        stress::FAMILIES,
    ];
    groups.iter().flat_map(|slice| slice.iter()).collect()
}
