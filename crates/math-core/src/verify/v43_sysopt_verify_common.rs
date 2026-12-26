//! Independent TCB shared primitives for `v43_sysopt_verify`.
//!
//! Strict TCB isolation: independent verification primitives only.
//! or polynomial factorizers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{BaseSet, Expr, RelOp, Root, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::poly::unipoly::UniPoly;

use super::super::{domain_check_const, sturm, trig_v43_interval_verify};

pub(super) type VTuple = BTreeMap<SymbolId, Expr>;

pub(super) fn v_rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn v_const_rat(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |acc, x| acc.checked_add(&v_const_rat(x)?).ok()),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |acc, x| acc.checked_mul(&v_const_rat(x)?).ok()),
        Expr::Pow(b, ex) => {
            let bv = v_const_rat(b)?;
            let ev = v_const_rat(ex)?;
            if !ev.is_integer() {
                return None;
            }
            let k = i32::try_from(ev.numer().to_i64()?).ok()?;
            if k.unsigned_abs() > 16 || (bv.is_zero() && k <= 0) {
                return None;
            }
            bv.checked_pow(k).ok()
        }
        _ => None,
    }
}

pub(super) fn v_diff(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])])
}

pub(super) fn v_sub_many(expr: &Expr, env: &VTuple) -> Expr {
    match expr {
        Expr::Symbol(s) => env.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| v_sub_many(x, env)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| v_sub_many(x, env)).collect()),
        Expr::Pow(b, e) => Expr::pow(v_sub_many(b, env), v_sub_many(e, env)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| v_sub_many(x, env)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, v_sub_many(l, env), v_sub_many(r, env)),
        Expr::System(xs) => Expr::system(xs.iter().map(|x| v_sub_many(x, env)).collect()),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|x| v_sub_many(x, env)).collect(),
        ),
        _ => expr.clone(),
    }
}

pub(super) fn v_sub_one(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    let map = BTreeMap::from([(var.clone(), val.clone())]);
    v_sub_many(expr, &map)
}

pub(super) fn v_const_eq(a: &Expr, b: &Expr) -> bool {
    trig_v43_interval_verify::const_eq(a, b)
}

pub(super) fn v_cmp(a: &Expr, b: &Expr) -> Option<Ordering> {
    trig_v43_interval_verify::cmp_const_real(a, b)
}

pub(super) fn v_func_args<'a>(e: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = e
    else {
        return None;
    };
    (name.as_str() == tag && args.len() == arity).then_some(args.as_slice())
}

pub(super) fn v_flip_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn v_flatten_items(items: &[Expr]) -> Vec<Expr> {
    let mut out = Vec::new();
    for item in items {
        v_collect_flat(item, &mut out);
    }
    out
}

fn v_collect_flat(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::System(xs) => {
            for x in xs {
                v_collect_flat(x, out);
            }
        }
        Expr::Rel(op, l, r) => match (l.as_ref(), r.as_ref()) {
            (_, Expr::Rel(op2, mid, hi)) => {
                out.push(Expr::rel(*op, l.as_ref().clone(), mid.as_ref().clone()));
                v_collect_flat(
                    &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                    out,
                );
            }
            (Expr::Rel(op1, lo, mid), _) => {
                v_collect_flat(
                    &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                    out,
                );
                out.push(Expr::rel(*op, mid.as_ref().clone(), r.as_ref().clone()));
            }
            _ => out.push(e.clone()),
        },
        _ => out.push(e.clone()),
    }
}

pub(super) fn v_eval_rel(rel: &Expr, env: &VTuple) -> Option<bool> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let sl = v_sub_many(l, env);
    let sr = v_sub_many(r, env);
    if !sl.free_symbols().is_empty() || !sr.free_symbols().is_empty() {
        return None;
    }
    if domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
    {
        return Some(false);
    }
    if *op == RelOp::Eq {
        return Some(v_const_eq(&sl, &sr) || v_cmp(&sl, &sr) == Some(Ordering::Equal));
    }
    let ord = v_cmp(&sl, &sr)?;
    Some(match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    })
}

pub(super) fn v_tuple_satisfies(items: &[Expr], env: &VTuple) -> bool {
    for item in v_flatten_items(items) {
        if let Some([Expr::Symbol(s), set_e]) = v_func_args(&item, "set_in", 2) {
            let Some(val) = env.get(s) else {
                return false;
            };
            if !v_val_in_set(val, set_e) {
                return false;
            }
            continue;
        }
        if matches!(item, Expr::Rel(..)) && v_eval_rel(&item, env) != Some(true) {
            return false;
        }
    }
    true
}

fn v_val_in_set(val: &Expr, set_e: &Expr) -> bool {
    let Expr::FuncCall { name, order: 0, .. } = set_e else {
        return false;
    };
    match name.as_str() {
        "set_R" => domain_check_const::reject_unsatisfiable_const(val, BaseSet::Real).is_ok(),
        "set_Z" => v_const_rat(val).is_some_and(|r| r.is_integer()),
        "set_N" => v_const_rat(val).is_some_and(|r| r.is_integer() && r.is_positive()),
        _ => false,
    }
}

pub(super) fn v_rootset_matches(claimed: &[Root], expected: &[Expr]) -> bool {
    if claimed.len() != expected.len() {
        return false;
    }
    for (i, r) in claimed.iter().enumerate() {
        if r.multiplicity != 1 || !r.expr.free_symbols().is_empty() {
            return false;
        }
        if claimed[i + 1..]
            .iter()
            .any(|o| v_const_eq(&r.expr, &o.expr))
        {
            return false;
        }
        if !expected.iter().any(|e| v_const_eq(&r.expr, e)) {
            return false;
        }
    }
    expected
        .iter()
        .all(|e| claimed.iter().any(|r| v_const_eq(&r.expr, e)))
}

pub(super) fn v_tuples_match(vars: &[SymbolId], claimed: &[VTuple], expected: &[VTuple]) -> bool {
    if claimed.len() != expected.len() {
        return false;
    }
    let eq_tup = |a: &VTuple, b: &VTuple| -> bool {
        a.len() == vars.len()
            && b.len() == vars.len()
            && vars.iter().all(|v| {
                a.get(v)
                    .zip(b.get(v))
                    .is_some_and(|(x, y)| v_const_eq(x, y))
            })
    };
    for (i, t) in claimed.iter().enumerate() {
        if t.len() != vars.len() || t.values().any(|e| !e.free_symbols().is_empty()) {
            return false;
        }
        if claimed[i + 1..].iter().any(|o| eq_tup(t, o)) {
            return false;
        }
        if !expected.iter().any(|e| eq_tup(t, e)) {
            return false;
        }
    }
    expected
        .iter()
        .all(|e| claimed.iter().any(|t| eq_tup(t, e)))
}

pub(super) fn v_quad_roots_rat(a: &Rat, b: &Rat, c: &Rat) -> Option<Vec<Expr>> {
    if a.is_zero() {
        if b.is_zero() {
            return c.is_zero().then(Vec::new);
        }
        return Some(vec![v_rat_expr(&c.neg_val().checked_div(b).ok()?)]);
    }
    let four = Rat::from_i64(4);
    let two = Rat::from_i64(2);
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let two_a = QuadSurd::from_rat(&two.checked_mul(a).ok()?);
    let neg_b = QuadSurd::from_rat(&b.neg_val());
    if disc.is_zero() {
        return Some(vec![neg_b.checked_div(&two_a).ok()?.to_expr()]);
    }
    let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let r1 = neg_b
        .checked_sub(&sd)
        .ok()?
        .checked_div(&two_a)
        .ok()?
        .to_expr();
    let r2 = neg_b
        .checked_add(&sd)
        .ok()?
        .checked_div(&two_a)
        .ok()?
        .to_expr();
    Some(vec![r1, r2])
}

pub(super) fn v_poly_const(p: &MultiPoly) -> Rat {
    p.terms()
        .get(&Monomial::new())
        .cloned()
        .unwrap_or_else(Rat::zero)
}

pub(super) fn v_poly_c1(p: &MultiPoly, v: &SymbolId, deg: u32) -> Rat {
    p.terms()
        .get(&Monomial::from([(v.clone(), deg)]))
        .cloned()
        .unwrap_or_else(Rat::zero)
}

pub(super) fn v_poly_c2(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Rat {
    p.terms()
        .get(&Monomial::from([(x.clone(), 1), (y.clone(), 1)]))
        .cloned()
        .unwrap_or_else(Rat::zero)
}

pub(super) fn v_poly_total_deg(p: &MultiPoly) -> u32 {
    p.terms()
        .keys()
        .map(|m| m.values().copied().sum::<u32>())
        .max()
        .unwrap_or(0)
}

pub(super) use super::common_iv::{
    v_intersect_ivs, v_intervals_equal, v_probe_1d_opt, v_solve_quad_ineq, v_union_ivs,
};

/// Independently verifies that `roots` are ALL distinct real roots of `poly` using Sturm.
pub(super) fn v_verify_unipoly_roots(poly: &UniPoly, var: &SymbolId, roots: &[Expr]) -> bool {
    if poly.is_zero() {
        return false;
    }
    let Ok(expected_count) = sturm::real_root_count(poly) else {
        return false;
    };
    if roots.len() != expected_count {
        return false;
    }
    let poly_expr = poly.to_expr(var);
    for (i, r) in roots.iter().enumerate() {
        if !r.free_symbols().is_empty() {
            return false;
        }
        if roots[i + 1..].iter().any(|o| v_const_eq(r, o)) {
            return false;
        }
        let val = v_sub_one(&poly_expr, var, r);
        if !v_const_eq(&val, &Expr::int(0)) {
            return false;
        }
    }
    true
}
