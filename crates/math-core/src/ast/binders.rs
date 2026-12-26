//! Structural views of protocol calls and explicitly typed binders.

use super::{Expr, SymbolId};

pub(crate) fn call_args<'a>(expr: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == tag && args.len() == arity => Some(args),
        _ => None,
    }
}

/// Separate a membership guard from the other conjunct without dropping its domain.
pub(crate) fn membership_conjunction(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let terms = match expr {
        Expr::System(items) => items.as_slice(),
        _ => call_args(expr, "and_rel", 2)?,
    };
    let [l, r] = terms else { return None };
    [(l, r), (r, l)]
        .into_iter()
        .find(|(guard, _)| call_args(guard, "set_in", 2).is_some())
}

pub(crate) fn tuple_vars(expr: &Expr) -> Option<Vec<SymbolId>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "tuple_expr" || args.len() < 2 {
        return None;
    }
    let mut vars = Vec::with_capacity(args.len());
    for arg in args {
        let Expr::Symbol(s) = arg else { return None };
        if vars.contains(s) {
            return None;
        }
        vars.push(s.clone());
    }
    Some(vars)
}

pub(crate) fn real_tuple(binder: &Expr) -> Option<Vec<SymbolId>> {
    if let Some([tuple, domain]) = call_args(binder, "set_in", 2) {
        let vars = tuple_vars(tuple)?;
        let dimension = if let Expr::Pow(base, exponent) = domain {
            call_args(base, "set_R", 1)?;
            let Expr::Int(n) = exponent.as_ref() else {
                return None;
            };
            usize::try_from(n.to_i64()?).ok()?
        } else {
            call_args(domain, "set_R2", 1)?;
            2
        };
        return (vars.len() == dimension).then_some(vars);
    }
    tuple_vars(binder)
}

/// Consecutive real existential binders denote the same product as a real tuple.
/// A restricted binder, shadowing or a change of quantifier ends that equivalence.
pub(crate) fn real_exists(mut expr: &Expr) -> Option<(Vec<SymbolId>, &Expr)> {
    let mut vars = Vec::new();
    while let Some([binder, body]) = call_args(expr, "exists_rel", 2) {
        let scalar = match call_args(binder, "set_in", 2) {
            Some([var, domain]) if call_args(domain, "set_R", 1).is_some() => var,
            _ => binder,
        };
        if let Expr::Symbol(s) = scalar {
            if vars.contains(s) {
                return None;
            }
            vars.push(s.clone());
        } else {
            let tuple = real_tuple(binder)?;
            if tuple.iter().any(|s| vars.contains(s)) {
                return None;
            }
            vars.extend(tuple);
        }
        expr = body;
    }
    (vars.len() >= 2).then_some((vars, expr))
}
