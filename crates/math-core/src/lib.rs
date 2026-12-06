//! Core crate for the RustMath solver.
//!
//! Provides exact numbers, the 143-kind wire AST, the canonical `Expr` IR, the
//! keyboard-protocol parser and the normative solver/report types.

pub mod ast;
pub mod canon;
pub mod display_ast;
pub mod engine;
pub mod num;
pub mod parser;
pub mod poly;
pub mod rules;
pub mod verify;

#[cfg(kani)]
mod kani_proofs;

pub use ast::*;
pub use canon::{canon, canon_expand};
pub use engine::{solve, solve_with_report};
pub use parser::{MAX_PARSE_DEPTH, parse_protocol};
pub use verify::verify;
