//! Canonical symbolic IR.

use core::fmt;

use std::collections::BTreeSet;

use super::{CoreNode, SymbolId};
use crate::num::{Int, Rat};

/// Maximum node count accepted for one expression.
pub const MAX_EXPR_NODES: usize = 4_096;

/// Closed mathematical constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MathConst {
    /// Pi.
    Pi,
    /// Euler's number.
    E,
    /// Imaginary unit.
    I,
}

/// Functions kept typed in the IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum FuncKind {
    /// Square root.
    Sqrt,
    /// Absolute value.
    Abs,
    /// Root with explicit degree and radicand.
    Root,
    /// Natural logarithm.
    Ln,
    /// Base-10 logarithm.
    Log10,
    /// Logarithm with explicit base.
    Log,
}

/// Comparison operators kept typed in the IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum RelOp {
    /// `=`.
    Eq,
    /// `!=`.
    Neq,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

impl RelOp {
    /// Returns the protocol symbol of the operator.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "=",
            Self::Neq => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

/// Canonical algebraic IR for M1 and M2.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Expr {
    /// Exact integer.
    Int(Int),
    /// Exact non-integer rational.
    Rat(Rat),
    /// Mathematical constant.
    Const(MathConst),
    /// Free variable.
    Symbol(SymbolId),
    /// Power `base ^ exponent`.
    Pow(Box<Expr>, Box<Expr>),
    /// Product.
    Mul(Vec<Expr>),
    /// Sum.
    Add(Vec<Expr>),
    /// Typed function application.
    Func(FuncKind, Vec<Expr>),
    /// Relation between two expressions.
    Rel(RelOp, Box<Expr>, Box<Expr>),
    /// Ordered list of equations.
    System(Vec<Expr>),
    /// Unconverted presentation subtree, preserved byte-identically.
    Opaque(CoreNode),
}

impl Expr {
    /// Builds an integer literal.
    #[must_use]
    pub fn int(value: i64) -> Self {
        Self::Int(Int::from_i64(value))
    }

    /// Builds a reduced rational, or a visible division when the denominator is zero.
    #[must_use]
    pub fn rat(num: i64, den: i64) -> Self {
        match Rat::new(Int::from_i64(num), Int::from_i64(den)) {
            Ok(value) if value.is_integer() => Self::Int(value.numer()),
            Ok(value) => Self::Rat(value),
            // shortcut: zero denominators are not representable as `Rat`; keep the division visible.
            Err(_) => Self::Mul(vec![
                Self::int(num),
                Self::pow(Self::int(den), Self::int(-1)),
            ]),
        }
    }

    /// Builds a mathematical constant.
    #[must_use]
    pub fn constant(value: MathConst) -> Self {
        Self::Const(value)
    }

    /// Builds a free variable.
    #[must_use]
    pub fn sym(name: &str) -> Self {
        Self::Symbol(SymbolId::new(name))
    }

    /// Builds a sum.
    #[must_use]
    pub fn add(terms: Vec<Self>) -> Self {
        Self::Add(terms)
    }

    /// Builds a product.
    #[must_use]
    pub fn mul(factors: Vec<Self>) -> Self {
        Self::Mul(factors)
    }

    /// Builds a power.
    #[must_use]
    pub fn pow(base: Self, exponent: Self) -> Self {
        Self::Pow(Box::new(base), Box::new(exponent))
    }

    /// Builds a typed function application.
    #[must_use]
    pub fn func(kind: FuncKind, args: Vec<Self>) -> Self {
        Self::Func(kind, args)
    }

    /// Builds an explicit root `degree` of `radicand`.
    #[must_use]
    pub fn root(degree: Self, radicand: Self) -> Self {
        Self::func(FuncKind::Root, vec![degree, radicand])
    }

    /// Builds the natural logarithm.
    #[must_use]
    pub fn ln(arg: Self) -> Self {
        Self::func(FuncKind::Ln, vec![arg])
    }

    /// Builds the base-10 logarithm.
    #[must_use]
    pub fn log10(arg: Self) -> Self {
        Self::func(FuncKind::Log10, vec![arg])
    }

    /// Builds `log(arg, base)` with the argument first.
    #[must_use]
    pub fn log(arg: Self, base: Self) -> Self {
        Self::func(FuncKind::Log, vec![arg, base])
    }

    /// Builds a relation.
    #[must_use]
    pub fn rel(op: RelOp, left: Self, right: Self) -> Self {
        Self::Rel(op, Box::new(left), Box::new(right))
    }

    /// Builds an equation system.
    #[must_use]
    pub fn system(equations: Vec<Self>) -> Self {
        Self::System(equations)
    }

    /// Wraps a presentation subtree.
    #[must_use]
    pub fn opaque(node: CoreNode) -> Self {
        Self::Opaque(node)
    }

    /// Returns true if any subterm is opaque.
    #[must_use]
    pub fn contains_opaque(&self) -> bool {
        match self {
            Self::Opaque(_) => true,
            Self::Pow(base, exponent) => base.contains_opaque() || exponent.contains_opaque(),
            Self::Mul(items) | Self::Add(items) | Self::System(items) => {
                items.iter().any(Self::contains_opaque)
            }
            Self::Func(_, items) => items.iter().any(Self::contains_opaque),
            Self::Rel(_, left, right) => left.contains_opaque() || right.contains_opaque(),
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Symbol(_) => false,
        }
    }

    /// Collects every free variable in sorted order.
    #[must_use]
    pub fn free_symbols(&self) -> BTreeSet<SymbolId> {
        let mut symbols = BTreeSet::new();
        self.collect_symbols(&mut symbols);
        symbols
    }

    /// Returns the structural depth; leaves have depth 1.
    #[must_use]
    pub fn depth(&self) -> usize {
        match self {
            Self::Pow(base, exponent) => 1 + base.depth().max(exponent.depth()),
            Self::Mul(items) | Self::Add(items) | Self::System(items) => 1 + sequence_depth(items),
            Self::Func(_, args) => 1 + sequence_depth(args),
            Self::Rel(_, left, right) => 1 + left.depth().max(right.depth()),
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Symbol(_) | Self::Opaque(_) => 1,
        }
    }

    /// Returns the total number of structural nodes.
    #[must_use]
    pub fn node_count(&self) -> usize {
        match self {
            Self::Pow(base, exponent) => 1 + base.node_count() + exponent.node_count(),
            Self::Mul(items) | Self::Add(items) | Self::System(items) => {
                1 + items.iter().map(Self::node_count).sum::<usize>()
            }
            Self::Func(_, args) => 1 + args.iter().map(Self::node_count).sum::<usize>(),
            Self::Rel(_, left, right) => 1 + left.node_count() + right.node_count(),
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Symbol(_) | Self::Opaque(_) => 1,
        }
    }

    fn collect_symbols(&self, symbols: &mut BTreeSet<SymbolId>) {
        match self {
            Self::Symbol(name) => {
                symbols.insert(name.clone());
            }
            Self::Pow(base, exponent) => {
                base.collect_symbols(symbols);
                exponent.collect_symbols(symbols);
            }
            Self::Mul(items) | Self::Add(items) | Self::System(items) => {
                for item in items {
                    item.collect_symbols(symbols);
                }
            }
            Self::Func(_, args) => {
                for arg in args {
                    arg.collect_symbols(symbols);
                }
            }
            Self::Rel(_, left, right) => {
                left.collect_symbols(symbols);
                right.collect_symbols(symbols);
            }
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Opaque(_) => {}
        }
    }
}

fn sequence_depth(items: &[Expr]) -> usize {
    items.iter().map(Expr::depth).max().unwrap_or(0)
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(value) => write!(f, "{value}"),
            Self::Rat(value) => write!(f, "{value}"),
            Self::Const(MathConst::Pi) => f.write_str("pi"),
            Self::Const(MathConst::E) => f.write_str("e"),
            Self::Const(MathConst::I) => f.write_str("i"),
            Self::Symbol(name) => write!(f, "{name}"),
            Self::Pow(base, exponent) => write!(f, "{base}^{exponent}"),
            Self::Mul(items) => write_sequence(f, items, "*"),
            Self::Add(items) => write_sequence(f, items, "+"),
            Self::Func(kind, args) => {
                let name = match kind {
                    FuncKind::Sqrt => "sqrt",
                    FuncKind::Abs => "abs",
                    FuncKind::Root => "root",
                    FuncKind::Ln => "ln",
                    FuncKind::Log10 => "log10",
                    FuncKind::Log => "log",
                };
                write!(f, "{name}(")?;
                write_sequence(f, args, ",")?;
                f.write_str(")")
            }
            Self::Rel(op, left, right) => write!(f, "{left} {} {right}", op.as_str()),
            Self::System(items) => {
                f.write_str("system(")?;
                write_sequence(f, items, ", ")?;
                f.write_str(")")
            }
            Self::Opaque(node) => write!(f, "{node}"),
        }
    }
}

fn write_sequence(f: &mut fmt::Formatter<'_>, items: &[Expr], separator: &str) -> fmt::Result {
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            f.write_str(separator)?;
        }
        write!(f, "{item}")?;
    }
    Ok(())
}
