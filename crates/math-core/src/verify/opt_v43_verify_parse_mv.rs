//! Independent multivariable optimization parser, witness evaluation, and
//! domain/relation helpers for `opt_v43_verify`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BaseSet, Domain, Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;

use super::super::{
    calc_deriv_equiv, domain_check, domain_check_const, eval, exact_eval, multisurd,
    trig_v43_interval_verify,
};
use super::parse::{MultivarOpt, OptBounds, OptKind};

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
        && let Some(last) = items.last()
        && let Some((kind, vars, obj)) = parse_bare_opt_call(last)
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
            let vars = parse_tuple_vars(dom)?;
            build_set_builder_mv(kind, Some(vars), &sb_args[0], &sb_args[1])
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
    if matches!(
        obj,
        Expr::FuncCall { name, .. } if name.as_str() == "set_in"
    ) {
        return None;
    }
    let vars = explicit_vars.unwrap_or_else(|| {
        let mut s: BTreeSet<SymbolId> = obj.free_symbols();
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
        Expr::Rel(RelOp::Eq, _, _) => {
            push_constraint(dom, &mut mv)?;
        }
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
        Expr::System(rows) => {
            for r in rows {
                push_constraint(r, mv)?;
            }
            Some(())
        }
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

/// Parses a witness map `System([v1 = val1, v2 = val2, ...])` or single `v = val`.
pub(super) fn parse_witness_map(expr: &Expr) -> Option<BTreeMap<SymbolId, Expr>> {
    let mut out = BTreeMap::new();
    match expr {
        Expr::System(rows) if !rows.is_empty() => {
            for row in rows {
                let Expr::Rel(RelOp::Eq, l, r) = row else {
                    return None;
                };
                let Expr::Symbol(s) = l.as_ref() else {
                    return None;
                };
                if !r.free_symbols().is_empty() {
                    return None;
                }
                out.insert(s.clone(), r.as_ref().clone());
            }
            Some(out)
        }
        Expr::Rel(RelOp::Eq, l, r) => {
            let Expr::Symbol(s) = l.as_ref() else {
                return None;
            };
            if !r.free_symbols().is_empty() {
                return None;
            }
            out.insert(s.clone(), r.as_ref().clone());
            Some(out)
        }
        _ => None,
    }
}

/// Simultaneous substitution of every symbol in `env` into `expr`.
pub(super) fn subst_many(expr: &Expr, env: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => env.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| subst_many(e, env)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| subst_many(e, env)).collect()),
        Expr::Pow(b, e) => Expr::pow(subst_many(b, env), subst_many(e, env)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(|a| subst_many(a, env)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, subst_many(l, env), subst_many(r, env)),
        Expr::System(xs) => Expr::system(xs.iter().map(|e| subst_many(e, env)).collect()),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|a| subst_many(a, env)).collect(),
        ),
        other => other.clone(),
    }
}

/// Checks whether closed constant `pt` belongs to `bounds`.
pub(super) fn point_in_opt_bounds(pt: &Expr, bounds: &OptBounds) -> Option<bool> {
    if !pt.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(pt, BaseSet::Real).is_err()
    {
        return Some(false);
    }
    if let Some((lo, closed)) = &bounds.lo {
        let ord = trig_v43_interval_verify::cmp_const_real(pt, lo)?;
        if ord == Ordering::Less || (ord == Ordering::Equal && !closed) {
            return Some(false);
        }
    }
    if let Some((hi, closed)) = &bounds.hi {
        let ord = trig_v43_interval_verify::cmp_const_real(pt, hi)?;
        if ord == Ordering::Greater || (ord == Ordering::Equal && !closed) {
            return Some(false);
        }
    }
    Some(true)
}

/// Certifies that `expr` evaluated at `var = pt` is defined over `R` and equals `target`.
pub(super) fn eval_matches(expr: &Expr, var: &SymbolId, pt: &Expr, target: &Expr) -> bool {
    if !pt.free_symbols().is_empty() || !target.free_symbols().is_empty() {
        return false;
    }
    let raw = domain_check::substitute_expr(expr, var, pt);
    eval_closed_matches(&raw, target)
}

/// Certifies that a closed real expression `raw` is defined over `R` and equals `target`.
pub(super) fn eval_closed_matches(raw: &Expr, target: &Expr) -> bool {
    if !raw.free_symbols().is_empty() || !target.free_symbols().is_empty() {
        return false;
    }
    let simplified = simplify_abs_prime_powers(&trig_v43_interval_verify::simplify_const(raw, 0));
    let target_s = simplify_abs_prime_powers(&trig_v43_interval_verify::simplify_const(target, 0));
    if domain_check_const::reject_unsatisfiable_const(&simplified, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&target_s, BaseSet::Real).is_err()
    {
        return false;
    }
    trig_v43_interval_verify::const_eq(&simplified, &target_s)
        || eval::eval_diff_is_zero(&simplified, &target_s)
        || multisurd::constant_radical_equal(&simplified, &target_s)
        || calc_deriv_equiv::equivalent_in_domain(&simplified, &target_s, &Domain::real())
}

fn simplify_abs_prime_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = simplify_abs_prime_powers(&args[0]);
            if let Some(pp) = multisurd::eval_prime_power(&inner, 0) {
                return if pp.coeff.is_negative() {
                    Expr::mul(vec![Expr::int(-1), inner])
                } else {
                    inner
                };
            }
            Expr::func(FuncKind::Abs, vec![inner])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(simplify_abs_prime_powers).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(simplify_abs_prime_powers).collect()),
        Expr::Pow(b, e) => Expr::pow(simplify_abs_prime_powers(b), simplify_abs_prime_powers(e)),
        other => other.clone(),
    }
}

/// Checks if a single relation holds at closed `env`.
pub(super) fn rel_holds_at_env(rel: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let sl = trig_v43_interval_verify::simplify_const(&subst_many(l, env), 0);
    let sr = trig_v43_interval_verify::simplify_const(&subst_many(r, env), 0);
    if !sl.free_symbols().is_empty()
        || !sr.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
    {
        return false;
    }
    if matches!(op, RelOp::Eq) {
        return eval_closed_matches(&sl, &sr);
    }
    let Some(ord) = trig_v43_interval_verify::cmp_const_real(&sl, &sr) else {
        return false;
    };
    match op {
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
        RelOp::Eq => ord == Ordering::Equal,
    }
}

/// Converts a rational to its canonical `Expr` form.
pub(super) fn rat_to_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

/// Extracts an exact positive integer from a closed `Expr`.
pub(super) fn exact_pos_int(expr: &Expr) -> Option<i64> {
    let r = exact_eval::constant_rational(expr)?;
    r.is_integer()
        .then(|| r.numer().to_i64())
        .flatten()
        .filter(|&v| v >= 1)
}
