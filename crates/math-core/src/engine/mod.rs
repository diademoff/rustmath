//! Deterministic planner, rule/kernel runner and public `solve` API.

mod abs_eq;
mod alg_eq;
mod api;
mod classifier;
mod classify_helpers;
mod eq_kernels;
mod ineq_extra;
mod ineq_param;
mod ineq_trans;
mod inequality;
mod kernels;
mod log_eq;
mod m1_kernels;
mod parametric;
mod plan;
mod poly_extract;
mod radical_eq;
mod rational_eq;
mod runner;
mod systems;
mod systems_methods;
mod systems_param;
mod transcendental_eq;

pub use api::solve;
