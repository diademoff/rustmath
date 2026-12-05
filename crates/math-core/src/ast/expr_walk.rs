//! Structural traversal and display for [`Expr`].

use core::fmt;

use std::collections::BTreeSet;

use super::{Expr, FuncKind, MathConst, SymbolId};

impl Expr {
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
            Self::Deriv { body, .. } => body.contains_opaque(),
            Self::Limit { body, point, .. } => body.contains_opaque() || point.contains_opaque(),
            Self::Integral { body, bounds, .. } => {
                body.contains_opaque()
                    || bounds.as_ref().is_some_and(|(lower, upper)| {
                        lower.contains_opaque() || upper.contains_opaque()
                    })
            }
            Self::EvalBar {
                body, lower, upper, ..
            } => body.contains_opaque() || lower.contains_opaque() || upper.contains_opaque(),
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Symbol(_) => false,
        }
    }

    /// Collects every free variable in sorted order.
    ///
    /// Calculus scoping follows evaluation semantics: `Deriv` and indefinite
    /// `Integral` produce expressions in `var` (so `var` stays free), while
    /// `Limit`, definite `Integral`, and `EvalBar` bind `var` in `body` only.
    #[must_use]
    pub fn free_symbols(&self) -> BTreeSet<SymbolId> {
        let mut symbols = BTreeSet::new();
        self.collect_symbols(&mut symbols);
        symbols
    }

    /// Returns true if `pred` holds for any immediate child expression.
    #[must_use]
    pub fn any_child(&self, mut pred: impl FnMut(&Self) -> bool) -> bool {
        match self {
            Self::Pow(base, exponent) => pred(base) || pred(exponent),
            Self::Mul(items) | Self::Add(items) | Self::System(items) | Self::Func(_, items) => {
                items.iter().any(pred)
            }
            Self::Rel(_, left, right) => pred(left) || pred(right),
            Self::Deriv { body, .. } => pred(body),
            Self::Limit { body, point, .. } => pred(body) || pred(point),
            Self::Integral { body, bounds, .. } => {
                pred(body)
                    || bounds
                        .as_ref()
                        .is_some_and(|(lower, upper)| pred(lower) || pred(upper))
            }
            Self::EvalBar {
                body, lower, upper, ..
            } => pred(body) || pred(lower) || pred(upper),
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Symbol(_) | Self::Opaque(_) => {
                false
            }
        }
    }

    /// Returns the structural depth; leaves have depth 1.
    #[must_use]
    pub fn depth(&self) -> usize {
        match self {
            Self::Pow(base, exponent) => 1 + base.depth().max(exponent.depth()),
            Self::Mul(items) | Self::Add(items) | Self::System(items) => 1 + sequence_depth(items),
            Self::Func(_, args) => 1 + sequence_depth(args),
            Self::Rel(_, left, right) => 1 + left.depth().max(right.depth()),
            Self::Deriv { body, .. } => 1 + body.depth(),
            Self::Limit { body, point, .. } => 1 + body.depth().max(point.depth()),
            Self::Integral { body, bounds, .. } => {
                1 + bounds.as_ref().map_or(body.depth(), |(lower, upper)| {
                    body.depth().max(lower.depth()).max(upper.depth())
                })
            }
            Self::EvalBar {
                body, lower, upper, ..
            } => 1 + body.depth().max(lower.depth()).max(upper.depth()),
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
            Self::Deriv { body, .. } => 1 + body.node_count(),
            Self::Limit { body, point, .. } => 1 + body.node_count() + point.node_count(),
            Self::Integral { body, bounds, .. } => {
                1 + body.node_count()
                    + bounds
                        .as_ref()
                        .map_or(0, |(lower, upper)| lower.node_count() + upper.node_count())
            }
            Self::EvalBar {
                body, lower, upper, ..
            } => 1 + body.node_count() + lower.node_count() + upper.node_count(),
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
            Self::Deriv { body, var, .. } => {
                body.collect_symbols(symbols);
                if let Some(name) = var {
                    symbols.insert(name.clone());
                }
            }
            Self::Limit {
                body, var, point, ..
            } => {
                collect_scoped(body, var, symbols);
                point.collect_symbols(symbols);
            }
            Self::Integral { body, var, bounds } => match bounds {
                Some((lower, upper)) => {
                    collect_scoped(body, var, symbols);
                    lower.collect_symbols(symbols);
                    upper.collect_symbols(symbols);
                }
                None => {
                    body.collect_symbols(symbols);
                    if let Some(name) = var {
                        symbols.insert(name.clone());
                    }
                }
            },
            Self::EvalBar {
                body,
                var,
                lower,
                upper,
            } => {
                collect_scoped(body, var, symbols);
                lower.collect_symbols(symbols);
                upper.collect_symbols(symbols);
            }
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Opaque(_) => {}
        }
    }
}

fn collect_scoped(body: &Expr, var: &Option<SymbolId>, symbols: &mut BTreeSet<SymbolId>) {
    let mut inner = BTreeSet::new();
    body.collect_symbols(&mut inner);
    if let Some(name) = var {
        inner.remove(name);
    }
    symbols.extend(inner);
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
            Self::Const(MathConst::Infinity) => f.write_str("inf"),
            Self::Symbol(name) => write!(f, "{name}"),
            Self::Pow(base, exponent) => write!(f, "{base}^{exponent}"),
            Self::Mul(items) => write_sequence(f, items, "*"),
            Self::Add(items) => write_sequence(f, items, "+"),
            Self::Func(kind, args) => {
                write!(f, "{}(", func_name(*kind))?;
                write_sequence(f, args, ",")?;
                f.write_str(")")
            }
            Self::Rel(op, left, right) => write!(f, "{left} {} {right}", op.as_str()),
            Self::System(items) => {
                f.write_str("system(")?;
                write_sequence(f, items, ", ")?;
                f.write_str(")")
            }
            Self::Deriv { .. }
            | Self::Limit { .. }
            | Self::Integral { .. }
            | Self::EvalBar { .. } => write_calculus(self, f),
            Self::Opaque(node) => write!(f, "{node}"),
        }
    }
}

fn write_calculus(expr: &Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        Expr::Deriv { body, var, order } => match (var, order) {
            (Some(name), 1) => write!(f, "d/d{name}({body})"),
            (Some(name), order) => write!(f, "d^{order}/d{name}^{order}({body})"),
            (None, 1) => write!(f, "d({body})"),
            (None, order) => write!(f, "d^{order}({body})"),
        },
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => {
            let arrow = match dir {
                super::LimitDir::Both => "->",
                super::LimitDir::Left => "->-",
                super::LimitDir::Right => "->+",
            };
            match var {
                Some(name) => write!(f, "lim({body}, {name}{arrow}{point})"),
                None => write!(f, "lim({body}, {arrow}{point})"),
            }
        }
        Expr::Integral { body, var, bounds } => match (var, bounds) {
            (Some(name), Some((lower, upper))) => {
                write!(f, "integral({body}, {name}, {lower}, {upper})")
            }
            (None, Some((lower, upper))) => write!(f, "integral({body}, {lower}, {upper})"),
            (Some(name), None) => write!(f, "integral({body}, {name})"),
            (None, None) => write!(f, "integral({body})"),
        },
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => match var {
            Some(name) => write!(f, "evalbar({body}, {name}, {lower}, {upper})"),
            None => write!(f, "evalbar({body}, {lower}, {upper})"),
        },
        _ => Ok(()),
    }
}

fn func_name(kind: FuncKind) -> &'static str {
    match kind {
        FuncKind::Sqrt => "sqrt",
        FuncKind::Abs => "abs",
        FuncKind::Root => "root",
        FuncKind::Ln => "ln",
        FuncKind::Log10 => "log10",
        FuncKind::Log => "log",
        FuncKind::Sin => "sin",
        FuncKind::Cos => "cos",
        FuncKind::Tan => "tan",
        FuncKind::Cot => "cot",
        FuncKind::Sec => "sec",
        FuncKind::Csc => "csc",
        FuncKind::Asin => "asin",
        FuncKind::Acos => "acos",
        FuncKind::Atan => "atan",
        FuncKind::Acot => "acot",
        FuncKind::Asec => "asec",
        FuncKind::Acsc => "acsc",
        FuncKind::Sinh => "sinh",
        FuncKind::Cosh => "cosh",
        FuncKind::Tanh => "tanh",
        FuncKind::Coth => "coth",
        FuncKind::Sech => "sech",
        FuncKind::Csch => "csch",
        FuncKind::Asinh => "asinh",
        FuncKind::Acosh => "acosh",
        FuncKind::Atanh => "atanh",
        FuncKind::Acoth => "acoth",
        FuncKind::Asech => "asech",
        FuncKind::Acsch => "acsch",
        FuncKind::Sign => "sign",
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
