//! Independent 1-variable, min/max, and root-set AST parsers for `opt_v43_verify`.
//!
//! Strictly self-contained TCB module (independent of solver, canonicalizer, and factorizer).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};

/// Optimization objective flavor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OptKind {
    Min,
    Max,
    ArgMin,
    ArgMax,
}

impl OptKind {
    pub(super) fn is_min(self) -> bool {
        matches!(self, Self::Min | Self::ArgMin)
    }

    pub(super) fn is_arg(self) -> bool {
        matches!(self, Self::ArgMin | Self::ArgMax)
    }

    pub(super) fn from_name(name: &str) -> Option<Self> {
        match name {
            "opt_min" => Some(Self::Min),
            "opt_max" => Some(Self::Max),
            "opt_argmin" => Some(Self::ArgMin),
            "opt_argmax" => Some(Self::ArgMax),
            _ => None,
        }
    }
}

/// 1-variable interval endpoints `(expr, is_closed)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct OptBounds {
    pub(super) lo: Option<(Expr, bool)>,
    pub(super) hi: Option<(Expr, bool)>,
}

/// 1-variable optimization domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum OptDomain {
    Interval(OptBounds),
    Nat,
    RealExclPoles,
}

/// Parsed 1-variable optimization problem.
#[derive(Clone, Debug)]
pub(super) struct UnivarOpt {
    pub(super) kind: OptKind,
    pub(super) var: SymbolId,
    pub(super) domain: OptDomain,
    pub(super) obj: Expr,
}

/// Parsed multivariable or constrained optimization problem.
#[derive(Clone, Debug)]
pub(super) struct MultivarOpt {
    pub(super) kind: OptKind,
    pub(super) vars: Vec<SymbolId>,
    pub(super) eqs: Vec<Expr>,
    pub(super) ineqs: Vec<Expr>,
    pub(super) neqs: Vec<Expr>,
    pub(super) obj: Expr,
}

/// Fast structural predicate detecting any optimization operator in `expr`.
pub(super) fn is_opt_expr(expr: &Expr) -> bool {
    if let Expr::FuncCall { name, order: 0, .. } = expr
        && matches!(
            name.as_str(),
            "opt_min" | "opt_max" | "opt_argmin" | "opt_argmax" | "max2" | "min2"
        )
    {
        return true;
    }
    expr.any_child(is_opt_expr)
}

/// Parses a 1-variable optimization call `opt_*(dom_spec, obj)`.
pub(super) fn parse_univar_opt(expr: &Expr) -> Option<UnivarOpt> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [spec, obj] = args.as_slice() else {
        return None;
    };
    if matches!(
        obj,
        Expr::FuncCall { name, .. } if name.as_str() == "set_builder"
    ) {
        return None;
    }
    let (var, domain) = parse_univar_domain(spec)?;
    let syms = obj.free_symbols();
    if !syms.is_empty() && syms.iter().any(|s| s != &var) {
        return None;
    }
    Some(UnivarOpt {
        kind,
        var,
        domain,
        obj: obj.clone(),
    })
}

/// Parses a 1-variable domain specification (`x`, `set_in(x, ...)`, `a < x < b`, `x > c`).
pub(super) fn parse_univar_domain(spec: &Expr) -> Option<(SymbolId, OptDomain)> {
    if let Expr::Symbol(var) = spec {
        return Some((var.clone(), OptDomain::Interval(OptBounds::default())));
    }
    if let Some((var, bounds)) = parse_chained_rel(spec) {
        return Some((var, OptDomain::Interval(bounds)));
    }
    if let Expr::Rel(op, l, r) = spec {
        let (var, bounds) = parse_single_bound(*op, l, r)?;
        return Some((var, OptDomain::Interval(bounds)));
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = spec
        && name.as_str() == "set_in"
        && args.len() == 2
        && let Expr::Symbol(var) = &args[0]
    {
        let domain = parse_set_expr(&args[1])?;
        return Some((var.clone(), domain));
    }
    None
}

fn parse_set_expr(set_expr: &Expr) -> Option<OptDomain> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = set_expr
    else {
        return None;
    };
    match (name.as_str(), args.as_slice()) {
        ("set_R", _) => Some(OptDomain::Interval(OptBounds::default())),
        ("set_N", _) => Some(OptDomain::Nat),
        ("interval_cc", [a, b]) => Some(OptDomain::Interval(OptBounds {
            lo: Some((a.clone(), true)),
            hi: Some((b.clone(), true)),
        })),
        ("interval_oo", [a, b]) => Some(OptDomain::Interval(OptBounds {
            lo: Some((a.clone(), false)),
            hi: Some((b.clone(), false)),
        })),
        ("interval_co", [a, b]) => Some(OptDomain::Interval(OptBounds {
            lo: Some((a.clone(), true)),
            hi: Some((b.clone(), false)),
        })),
        ("interval_oc", [a, b]) => Some(OptDomain::Interval(OptBounds {
            lo: Some((a.clone(), false)),
            hi: Some((b.clone(), true)),
        })),
        ("set_diff", [Expr::FuncCall { name, .. }, _]) if name.as_str() == "set_R" => {
            Some(OptDomain::RealExclPoles)
        }
        _ => None,
    }
}

/// Parses a left-associative chained inequality `a < x < b` or `a <= x <= b`.
pub(super) fn parse_chained_rel(expr: &Expr) -> Option<(SymbolId, OptBounds)> {
    let Expr::Rel(op2, left, hi) = expr else {
        return None;
    };
    let Expr::Rel(op1, lo, mid) = left.as_ref() else {
        return None;
    };
    let Expr::Symbol(var) = mid.as_ref() else {
        return None;
    };
    if !lo.free_symbols().is_empty() || !hi.free_symbols().is_empty() {
        return None;
    }
    match (op1, op2) {
        (RelOp::Lt | RelOp::Le, RelOp::Lt | RelOp::Le) => Some((
            var.clone(),
            OptBounds {
                lo: Some((lo.as_ref().clone(), *op1 == RelOp::Le)),
                hi: Some((hi.as_ref().clone(), *op2 == RelOp::Le)),
            },
        )),
        (RelOp::Gt | RelOp::Ge, RelOp::Gt | RelOp::Ge) => Some((
            var.clone(),
            OptBounds {
                lo: Some((hi.as_ref().clone(), *op2 == RelOp::Ge)),
                hi: Some((lo.as_ref().clone(), *op1 == RelOp::Ge)),
            },
        )),
        _ => None,
    }
}

fn parse_single_bound(op: RelOp, l: &Expr, r: &Expr) -> Option<(SymbolId, OptBounds)> {
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (var, bound, eff) = match (l, r) {
        (Expr::Symbol(v), c) if c.free_symbols().is_empty() => (v, c, op),
        (c, Expr::Symbol(v)) if c.free_symbols().is_empty() => (v, c, flip_rel(op)),
        _ => return None,
    };
    let closed = matches!(eff, RelOp::Ge | RelOp::Le);
    let bounds = if matches!(eff, RelOp::Gt | RelOp::Ge) {
        OptBounds {
            lo: Some((bound.clone(), closed)),
            hi: None,
        }
    } else {
        OptBounds {
            lo: None,
            hi: Some((bound.clone(), closed)),
        }
    };
    Some((var.clone(), bounds))
}

/// Flips a comparison operator direction.
pub(super) fn flip_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

/// Parses `opt_min/opt_max(set_list(...)) op rhs` or `min2/max2(a, b) op rhs`.
pub(super) fn parse_minmax_rel(expr: &Expr) -> Option<(bool, RelOp, Vec<Expr>, Expr)> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    if let Some((is_min, items)) = as_minmax_list(l) {
        return Some((is_min, *op, items, r.as_ref().clone()));
    }
    if let Some((is_min, items)) = as_minmax_list(r) {
        return Some((is_min, flip_rel(*op), items, l.as_ref().clone()));
    }
    None
}

fn as_minmax_list(expr: &Expr) -> Option<(bool, Vec<Expr>)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    match (name.as_str(), args.as_slice()) {
        ("min2", [a, b]) => Some((true, vec![a.clone(), b.clone()])),
        ("max2", [a, b]) => Some((false, vec![a.clone(), b.clone()])),
        ("opt_min", [inner]) => Some((true, as_set_list(inner)?)),
        ("opt_max", [inner]) => Some((false, as_set_list(inner)?)),
        _ => None,
    }
}

/// Parses `opt_*(set_list(e1, e2, ...))`.
pub(super) fn parse_set_list_opt(expr: &Expr) -> Option<(OptKind, Vec<Expr>)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [inner] = args.as_slice() else {
        return None;
    };
    Some((kind, as_set_list(inner)?))
}

fn as_set_list(expr: &Expr) -> Option<Vec<Expr>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    (name.as_str() == "set_list" && args.len() >= 2).then(|| args.clone())
}

/// Parses root-set optimization:
/// - `opt_min/opt_max(set_builder(set_in(x, set_R(0)), cond))`
/// - `opt_argmin(eq, |x - c|)`
pub(super) type RootSetOptSpec = (OptKind, SymbolId, Expr, Option<Expr>, Vec<Expr>);

pub(super) fn parse_root_set_opt(expr: &Expr) -> Option<RootSetOptSpec> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    if let [
        Expr::FuncCall {
            name: sb,
            order: 0,
            args: sb_args,
        },
    ] = args.as_slice()
        && sb.as_str() == "set_builder"
        && let [spec, cond] = sb_args.as_slice()
        && let Some((var, OptDomain::Interval(b))) = parse_univar_domain(spec)
        && b.lo.is_none()
        && b.hi.is_none()
    {
        return split_root_set_cond(kind, var, cond);
    }
    if let [cond @ Expr::Rel(RelOp::Eq, _, _), obj] = args.as_slice()
        && kind == OptKind::ArgMin
        && let Expr::Func(FuncKind::Abs, abs_args) = obj
        && let [inner] = abs_args.as_slice()
        && let Some((var, center)) = parse_var_minus_const(inner)
    {
        return Some((kind, var, cond.clone(), Some(center), Vec::new()));
    }
    None
}

fn split_root_set_cond(kind: OptKind, var: SymbolId, cond: &Expr) -> Option<RootSetOptSpec> {
    match cond {
        Expr::Rel(RelOp::Eq, _, _) => Some((kind, var, cond.clone(), None, Vec::new())),
        Expr::System(rows) if rows.len() >= 2 => {
            let mut eq = None;
            let mut filters = Vec::new();
            for row in rows {
                if matches!(row, Expr::Rel(RelOp::Eq, _, _)) && eq.is_none() {
                    eq = Some(row.clone());
                } else if matches!(row, Expr::Rel(..)) {
                    filters.push(row.clone());
                } else {
                    return None;
                }
            }
            Some((kind, var, eq?, None, filters))
        }
        _ => None,
    }
}

fn parse_var_minus_const(expr: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let neg = |e: &Expr| Expr::mul(vec![Expr::int(-1), e.clone()]);
    match (a, b) {
        (Expr::Symbol(v), c) if c.free_symbols().is_empty() => Some((v.clone(), neg(c))),
        (c, Expr::Symbol(v)) if c.free_symbols().is_empty() => Some((v.clone(), neg(c))),
        _ => None,
    }
}
