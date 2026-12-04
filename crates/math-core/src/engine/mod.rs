//! Deterministic planner, rule/kernel runner and public `solve` API.

mod api;
mod classifier;
mod kernels;
mod plan;
mod poly_extract;
mod runner;

pub use api::solve;
