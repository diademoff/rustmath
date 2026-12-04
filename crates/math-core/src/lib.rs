//! Core crate for the RustMath solver.
//!
//! Provides exact numbers, the 143-kind wire AST, the canonical `Expr` IR and the
//! normative solver/report types. Parser and solver land in later tasks.

pub mod ast;
pub mod num;

pub use ast::*;
