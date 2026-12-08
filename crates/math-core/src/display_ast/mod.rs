//! Presentation-only display AST.
//!
//! This module decides how an [`Expr`](crate::ast::Expr) should *look*. It never
//! participates in equality, canonicalization, verification or solving, and
//! nothing outside the presentation layer may depend on its types.

mod answer;
mod convert;
mod convert_ext;
mod diff;
mod order;

use serde::{Deserialize, Serialize};

pub use answer::{bound_to_endpoint_dto, interval_set_to_display, interval_to_dto};
pub use convert::{expr_to_display, expr_to_display_with_opts};
pub use diff::annotate_step_diff;
pub use order::sort_roots_for_display;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DisplayOpts {
    pub augmented_col: Option<u8>,
    pub stack_delim: StackDelim,
    pub mixed_answers: bool,
}

impl Default for DisplayOpts {
    fn default() -> Self {
        Self {
            augmented_col: None,
            stack_delim: StackDelim::Brace,
            mixed_answers: false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DiffRole {
    Added,
    Removed,
    Changed,
    Context,
    Substituted,
    Cancelled,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DisplayNode {
    pub node: DisplayNodeKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diff: Option<DiffRole>,
}

impl DisplayNode {
    #[must_use]
    pub fn new(node: DisplayNodeKind) -> Self {
        Self { node, diff: None }
    }

    #[must_use]
    pub fn with_diff(node: DisplayNodeKind, diff: DiffRole) -> Self {
        Self {
            node,
            diff: Some(diff),
        }
    }

    #[must_use]
    pub fn atom(kind: AtomKind, text: impl Into<String>) -> Self {
        Self::new(DisplayNodeKind::Atom {
            kind,
            text: text.into(),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AtomKind {
    Number,
    Symbol,
    Const,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnaryOp {
    Neg,
    PlusMinus,
    Factorial,
    Overline,
    Percent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DelimKind {
    Paren,
    Abs,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LimitDirDto {
    Both,
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MatrixDelim {
    Bracket,
    Bar,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StackDelim {
    Brace,
    Bracket,
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BinomKindDto {
    Choose,
    Perm,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RelOpDto {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum EndpointDto {
    Finite { value: DisplayNode, inclusive: bool },
    NegInf,
    PosInf,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IntervalItemDto {
    pub lower: EndpointDto,
    pub upper: EndpointDto,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum DisplayNodeKind {
    Atom {
        kind: AtomKind,
        text: String,
    },
    Sub {
        base: Box<DisplayNode>,
        index: Box<DisplayNode>,
    },
    Unary {
        op: UnaryOp,
        arg: Box<DisplayNode>,
    },
    PlusMinus {
        left: Box<DisplayNode>,
        right: Box<DisplayNode>,
    },
    Add {
        terms: Vec<DisplayNode>,
    },
    Mul {
        factors: Vec<DisplayNode>,
    },
    Frac {
        num: Box<DisplayNode>,
        den: Box<DisplayNode>,
    },
    Pow {
        base: Box<DisplayNode>,
        exp: Box<DisplayNode>,
    },
    Root {
        degree: Option<Box<DisplayNode>>,
        radicand: Box<DisplayNode>,
    },
    Delimited {
        kind: DelimKind,
        inner: Box<DisplayNode>,
    },
    Func {
        name: String,
        order: u8,
        base: Option<Box<DisplayNode>>,
        exp: Option<Box<DisplayNode>>,
        args: Vec<DisplayNode>,
    },
    Deriv {
        order: u8,
        var: Option<String>,
        body: Box<DisplayNode>,
    },
    Prime {
        order: u8,
        base: Box<DisplayNode>,
    },
    Limit {
        var: Option<String>,
        point: Box<DisplayNode>,
        dir: LimitDirDto,
        body: Box<DisplayNode>,
    },
    Integral {
        lower: Option<Box<DisplayNode>>,
        upper: Option<Box<DisplayNode>>,
        body: Box<DisplayNode>,
        var: Option<String>,
    },
    EvalBar {
        body: Box<DisplayNode>,
        var: Option<String>,
        lower: Box<DisplayNode>,
        upper: Box<DisplayNode>,
    },
    Sigma {
        var: String,
        lower: Box<DisplayNode>,
        upper: Box<DisplayNode>,
        body: Box<DisplayNode>,
    },
    Matrix {
        delim: MatrixDelim,
        augmented_col: Option<u8>,
        rows: Vec<Vec<DisplayNode>>,
    },
    Stack {
        delim: StackDelim,
        rows: Vec<DisplayNode>,
    },
    IntervalSet {
        items: Vec<IntervalItemDto>,
    },
    Binom {
        kind: BinomKindDto,
        n: Box<DisplayNode>,
        r: Box<DisplayNode>,
    },
    Rel {
        op: RelOpDto,
        left: Box<DisplayNode>,
        right: Box<DisplayNode>,
    },
    Mixed {
        whole: Box<DisplayNode>,
        num: Box<DisplayNode>,
        den: Box<DisplayNode>,
    },
}
