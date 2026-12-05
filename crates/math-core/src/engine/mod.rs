//! Deterministic planner, rule/kernel runner and public `solve` API.

mod abs_eq;
mod alg_eq;
mod api;
mod classifier;
mod classifier_m3;
mod classify_helpers;
mod deriv;
mod deriv_rules;
mod eq_kernels;
mod eq_kernels_trans;
mod ineq_extra;
mod ineq_param;
mod ineq_param_quad;
mod ineq_roots;
mod ineq_trans;
mod inequality;
mod kernels;
mod log_eq;
mod m1_kernels;
mod parametric;
mod parametric_helpers;
mod plan;
mod plan_m2;
mod plan_m3;
mod poly_extract;
mod radical_eq;
mod rational_eq;
mod runner;
mod runner_helpers;
mod systems;
mod systems_methods;
mod systems_param;
mod systems_param_helpers;
mod transcendental_eq;

pub use api::solve;
