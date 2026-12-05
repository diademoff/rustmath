//! Independent M4 verification coverage for series, conics, function
//! analysis, and ODEs, including adversarial forgeries.
#![allow(clippy::too_many_lines, unused_imports)]

#[path = "verify_m4_pt2/conic_basic.rs"]
mod conic_basic;
#[path = "verify_m4_pt2/conic_degenerate.rs"]
mod conic_degenerate;
#[path = "verify_m4_pt2/conic_hyperbola.rs"]
mod conic_hyperbola;
#[path = "verify_m4_pt2/conic_rotated.rs"]
mod conic_rotated;
#[path = "verify_m4_pt2/func_asymptotes.rs"]
mod func_asymptotes;
#[path = "verify_m4_pt2/func_basic.rs"]
mod func_basic;
#[path = "verify_m4_pt2/func_guards.rs"]
mod func_guards;
#[path = "verify_m4_pt2/ode_explicit.rs"]
mod ode_explicit;
#[path = "verify_m4_pt2/ode_implicit.rs"]
mod ode_implicit;
#[path = "verify_m4_pt2/series_basic.rs"]
mod series_basic;
#[path = "verify_m4_pt2/series_convergence.rs"]
mod series_convergence;
#[path = "verify_m4_pt2/series_leibniz.rs"]
mod series_leibniz;
#[path = "verify_m4_pt2/series_radius.rs"]
mod series_radius;
#[path = "verify_m4_pt2/support.rs"]
mod support;
