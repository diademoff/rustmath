//! Presentation-tree node shared by the wire protocol and [`Expr::Opaque`].

use core::fmt;

use super::CoreNodeType;

/// A node of the 143-kind wire AST.
///
/// `value` holds leaf text (`CONSTANT`, `VARIABLE`, `TEXT`, ...); `children` keeps
/// the presentation structure losslessly.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub struct CoreNode {
    /// Node kind.
    pub kind: CoreNodeType,
    /// Optional leaf text.
    pub value: Option<String>,
    /// Ordered child nodes.
    pub children: Vec<CoreNode>,
}

impl CoreNode {
    /// Builds a node with text and no children.
    #[must_use]
    pub fn leaf(kind: CoreNodeType, value: impl Into<String>) -> Self {
        Self {
            kind,
            value: Some(value.into()),
            children: Vec::new(),
        }
    }

    /// Builds a node with children and no text.
    #[must_use]
    pub fn branch(kind: CoreNodeType, children: Vec<Self>) -> Self {
        Self {
            kind,
            value: None,
            children,
        }
    }

    /// Builds an empty node with neither text nor children.
    #[must_use]
    pub fn empty(kind: CoreNodeType) -> Self {
        Self {
            kind,
            value: None,
            children: Vec::new(),
        }
    }
}

impl fmt::Display for CoreNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.kind.as_str())?;
        if let Some(value) = &self.value {
            write!(f, "({value})")?;
        }
        if !self.children.is_empty() {
            f.write_str("[")?;
            for (index, child) in self.children.iter().enumerate() {
                if index > 0 {
                    f.write_str(",")?;
                }
                write!(f, "{child}")?;
            }
            f.write_str("]")?;
        }
        Ok(())
    }
}
