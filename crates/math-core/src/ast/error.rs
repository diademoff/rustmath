//! Parse and conversion errors.

use core::fmt;

/// Failure produced while parsing or converting a `CoreNode`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ParseError {
    /// Stable machine-readable code.
    pub code: &'static str,
    /// Byte offset in the original input, when meaningful.
    pub byte_offset: usize,
    /// Human-readable diagnostic.
    pub message: String,
}

impl ParseError {
    /// Builds an error with the given code and context.
    #[must_use]
    pub fn new(code: &'static str, byte_offset: usize, message: impl Into<String>) -> Self {
        Self {
            code,
            byte_offset,
            message: message.into(),
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at byte {}: {}",
            self.code, self.byte_offset, self.message
        )
    }
}

impl std::error::Error for ParseError {}
