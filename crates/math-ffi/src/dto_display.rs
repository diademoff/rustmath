//! Presentation DTOs for display trees and text/math fragments.
//!
//! The display AST and `TextSpan` already are flat, serde-tagged value types
//! owned by lower crates, so they are re-exported here under FFI-facing names.

pub use math_core::display_ast::{
    AtomKind, BinomKindDto, DelimKind, DiffRole, DisplayNode, DisplayNodeKind, EndpointDto,
    IntervalItemDto, LimitDirDto, MatrixDelim, RelOpDto, StackDelim, UnaryOp,
};
pub use math_steps::TextSpan as TextSpanDto;
