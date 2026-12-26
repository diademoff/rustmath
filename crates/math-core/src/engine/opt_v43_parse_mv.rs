//! Multivariable optimization AST parser and witness encoders for `opt_v43`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, RelOp, SymbolId};

use super::parse::{MultivarOpt, OptKind};

/// Parses multivariable or constrained optimization from any supported protocol shape.
pub(super) fn parse_multivar_opt(expr: &Expr) -> Option<MultivarOpt> {
    if let Expr::Rel(RelOp::Eq, lhs, rhs) = expr
        && let Some(lhs_vars) = parse_tuple_vars(lhs)
        && let Some(mut mv) = parse_multivar_opt(rhs)
        && mv.kind.is_arg()
        && lhs_vars.len() == mv.vars.len()
    {
        mv.vars = lhs_vars;
        return Some(mv);
    }
    if let Expr::System(items) = expr
        && items.len() >= 2
        && let Some((kind, vars, obj)) = items.last().and_then(parse_bare_opt_call)
    {
        let mut mv = MultivarOpt {
            kind,
            vars,
            eqs: Vec::new(),
            ineqs: Vec::new(),
            neqs: Vec::new(),
            obj,
        };
        for item in &items[..items.len() - 1] {
            push_constraint(item, &mut mv)?;
        }
        return Some(mv);
    }
    parse_multivar_opt_call(expr)
}

fn parse_multivar_opt_call(expr: &Expr) -> Option<MultivarOpt> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    match args.as_slice() {
        [
            Expr::FuncCall {
                name: sb,
                order: 0,
                args: sb_args,
            },
        ] if sb.as_str() == "set_builder" && sb_args.len() == 2 => {
            build_set_builder_mv(kind, None, &sb_args[0], &sb_args[1])
        }
        [
            dom,
            Expr::FuncCall {
                name: sb,
                order: 0,
                args: sb_args,
            },
        ] if sb.as_str() == "set_builder" && sb_args.len() == 2 => {
            build_set_builder_mv(kind, Some(parse_tuple_vars(dom)?), &sb_args[0], &sb_args[1])
        }
        [dom, obj] => build_dom_mv(kind, dom, obj),
        _ => None,
    }
}

fn build_set_builder_mv(
    kind: OptKind,
    explicit_vars: Option<Vec<SymbolId>>,
    obj: &Expr,
    cond: &Expr,
) -> Option<MultivarOpt> {
    if matches!(obj, Expr::FuncCall { name, .. } if name.as_str() == "set_in") {
        return None;
    }
    let vars = explicit_vars.unwrap_or_else(|| {
        let mut s = obj.free_symbols();
        s.extend(cond.free_symbols());
        s.into_iter().collect()
    });
    let mut mv = MultivarOpt {
        kind,
        vars,
        eqs: Vec::new(),
        ineqs: Vec::new(),
        neqs: Vec::new(),
        obj: obj.clone(),
    };
    push_constraint(cond, &mut mv)?;
    Some(mv)
}

fn build_dom_mv(kind: OptKind, dom: &Expr, obj: &Expr) -> Option<MultivarOpt> {
    let mut vars = BTreeSet::new();
    let mut mv = MultivarOpt {
        kind,
        vars: Vec::new(),
        eqs: Vec::new(),
        ineqs: Vec::new(),
        neqs: Vec::new(),
        obj: obj.clone(),
    };
    if let Some(tuple_vars) = parse_tuple_vars(dom) {
        mv.vars = tuple_vars;
        return Some(mv);
    }
    match dom {
        Expr::System(items) => {
            for item in items {
                if !collect_membership_vars(item, &mut vars) {
                    push_constraint(item, &mut mv)?;
                }
            }
        }
        Expr::Rel(RelOp::Eq, _, _) => push_constraint(dom, &mut mv)?,
        _ => return None,
    }
    if vars.is_empty() {
        vars.extend(obj.free_symbols());
        for c in mv.eqs.iter().chain(&mv.ineqs).chain(&mv.neqs) {
            vars.extend(c.free_symbols());
        }
    }
    mv.vars = vars.into_iter().collect();
    (!mv.vars.is_empty()).then_some(mv)
}

fn parse_bare_opt_call(expr: &Expr) -> Option<(OptKind, Vec<SymbolId>, Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [dom, obj] = args.as_slice() else {
        return None;
    };
    let vars = match dom {
        Expr::Symbol(s) => vec![s.clone()],
        other => parse_tuple_vars(other)?,
    };
    Some((kind, vars, obj.clone()))
}

fn collect_membership_vars(item: &Expr, vars: &mut BTreeSet<SymbolId>) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = item
    else {
        return false;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return false;
    }
    match &args[0] {
        Expr::Symbol(s) => {
            vars.insert(s.clone());
            true
        }
        other => parse_tuple_vars(other).is_some_and(|vs| {
            vars.extend(vs);
            true
        }),
    }
}

fn push_constraint(item: &Expr, mv: &mut MultivarOpt) -> Option<()> {
    match item {
        Expr::System(rows) => rows.iter().try_for_each(|r| push_constraint(r, mv)),
        Expr::Rel(RelOp::Eq, _, _) => {
            mv.eqs.push(item.clone());
            Some(())
        }
        Expr::Rel(RelOp::Neq, _, _) => {
            mv.neqs.push(item.clone());
            Some(())
        }
        Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _) => {
            mv.ineqs.push(item.clone());
            Some(())
        }
        _ => None,
    }
}

/// Extracts ordered variable names from `tuple_expr(x, y, ...)`.
pub(super) fn parse_tuple_vars(expr: &Expr) -> Option<Vec<SymbolId>> {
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
    args.iter()
        .map(|a| match a {
            Expr::Symbol(s) => Some(s.clone()),
            _ => None,
        })
        .collect()
}

/// Formats a multivariable witness assignment map into `System([v = val, ...])`.
pub(super) fn encode_witness_map(env: &BTreeMap<SymbolId, Expr>) -> Expr {
    let rows: Vec<Expr> = env
        .iter()
        .map(|(k, v)| Expr::rel(RelOp::Eq, Expr::Symbol(k.clone()), v.clone()))
        .collect();
    Expr::system(rows)
}

/// Formats a multivariable optimization output `(claimed, step_args)`.
pub(super) fn encode_mv_result(
    mv: &MultivarOpt,
    val: Expr,
    env: &BTreeMap<SymbolId, Expr>,
    extra: Vec<Expr>,
) -> Option<(Expr, Vec<Expr>)> {
    if mv.kind.is_arg() {
        let claimed = if mv.vars.len() == 1 {
            env.get(&mv.vars[0])?.clone()
        } else {
            let mut coords = Vec::with_capacity(mv.vars.len());
            for v in &mv.vars {
                coords.push(env.get(v)?.clone());
            }
            Expr::func_call(SymbolId::new("tuple_expr"), 0, coords)
        };
        let mut args = vec![val];
        args.extend(extra);
        Some((claimed, args))
    } else {
        let mut args = vec![encode_witness_map(env)];
        args.extend(extra);
        Some((val, args))
    }
}
