//! Deterministic planner, rule/kernel runner and public `solve` API.

mod alg_eq;
mod api;
mod classifier;
mod eq_kernels;
mod kernels;
mod plan;
mod poly_extract;
mod radical_eq;
mod rational_eq;
mod runner;

pub use api::solve;
