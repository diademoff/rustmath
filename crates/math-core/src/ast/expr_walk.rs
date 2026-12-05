//! Structural traversal for [`Expr`].

use std::collections::BTreeSet;

use super::{Expr, SymbolId};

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
            Self::Sum {
                body, lower, upper, ..
            } => body.contains_opaque() || lower.contains_opaque() || upper.contains_opaque(),
            Self::Matrix(rows) => rows.iter().flatten().any(Self::contains_opaque),
            Self::Det(inner) => inner.contains_opaque(),
            Self::FuncCall { args, .. } => args.iter().any(Self::contains_opaque),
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
            Self::Sum {
                body, lower, upper, ..
            } => pred(body) || pred(lower) || pred(upper),
            Self::Matrix(rows) => rows.iter().flatten().any(&mut pred),
            Self::Det(inner) => pred(inner),
            Self::FuncCall { args, .. } => args.iter().any(pred),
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
            Self::Sum {
                body, lower, upper, ..
            } => 1 + body.depth().max(lower.depth()).max(upper.depth()),
            Self::Matrix(rows) => 1 + matrix_depth(rows),
            Self::Det(inner) => 1 + inner.depth(),
            Self::FuncCall { args, .. } => 1 + sequence_depth(args),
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
            Self::Sum {
                body, lower, upper, ..
            } => 1 + body.node_count() + lower.node_count() + upper.node_count(),
            Self::Matrix(rows) => 1 + matrix_node_count(rows),
            Self::Det(inner) => 1 + inner.node_count(),
            Self::FuncCall { args, .. } => 1 + args.iter().map(Self::node_count).sum::<usize>(),
            Self::Int(_) | Self::Rat(_) | Self::Const(_) | Self::Symbol(_) | Self::Opaque(_) => 1,
        }
    }

    fn collect_symbols(&self, symbols: &mut BTreeSet<SymbolId>) {
        if collect_m4_symbols(self, symbols) || collect_scoped_symbols(self, symbols) {
            return;
        }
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
            Self::Limit { .. } | Self::Integral { .. } | Self::EvalBar { .. } => {}
            Self::Int(_)
            | Self::Rat(_)
            | Self::Const(_)
            | Self::Opaque(_)
            | Self::Sum { .. }
            | Self::Matrix(_)
            | Self::Det(_)
            | Self::FuncCall { .. } => {}
        }
    }
}

fn collect_scoped_symbols(expr: &Expr, symbols: &mut BTreeSet<SymbolId>) -> bool {
    match expr {
        Expr::Limit {
            body, var, point, ..
        } => {
            collect_scoped(body, var, symbols);
            point.collect_symbols(symbols);
        }
        Expr::Integral { body, var, bounds } => match bounds {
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
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => {
            collect_scoped(body, var, symbols);
            lower.collect_symbols(symbols);
            upper.collect_symbols(symbols);
        }
        _ => return false,
    }
    true
}

fn collect_m4_symbols(expr: &Expr, symbols: &mut BTreeSet<SymbolId>) -> bool {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            collect_scoped(body, &Some(var.clone()), symbols);
            lower.collect_symbols(symbols);
            upper.collect_symbols(symbols);
        }
        Expr::Matrix(rows) => {
            for cell in rows.iter().flatten() {
                cell.collect_symbols(symbols);
            }
        }
        Expr::Det(inner) => inner.collect_symbols(symbols),
        Expr::FuncCall { name, args, .. } => {
            symbols.insert(name.clone());
            for arg in args {
                arg.collect_symbols(symbols);
            }
        }
        _ => return false,
    }
    true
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

fn matrix_depth(rows: &[Vec<Expr>]) -> usize {
    rows.iter()
        .map(|row| sequence_depth(row))
        .max()
        .unwrap_or(0)
}

fn matrix_node_count(rows: &[Vec<Expr>]) -> usize {
    rows.iter().flatten().map(Expr::node_count).sum::<usize>()
}
