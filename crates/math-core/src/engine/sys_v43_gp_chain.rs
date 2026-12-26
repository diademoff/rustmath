//! Positive geometric-progression chain system solver and monomial parsing
//! helpers for `sys_v43_gp`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, RelOp, Solution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::verify::exact_nth_root_rat;

use super::eval::{exact_rel_holds, expr_from_rat, rat_from_expr, tuple_satisfies_all};
use super::helpers::{Tuple, build_tuple_solution, sub_expr};

/// Solves positive GP chain systems `{a_1 > 0, q > 0, a_k = a_1 * q^(k-1), eq1, eq2}`.
pub(super) fn try_gp_chain_pos(
    input: &Expr,
    items: &[Expr],
) -> Result<Option<Solution>, Unsupported> {
    let (mut eqs, mut ineqs) = (Vec::new(), Vec::new());
    for item in items {
        match item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(item.clone()),
            Expr::Rel(_, _, _) => ineqs.push(item.clone()),
            _ => return Ok(None),
        }
    }
    let (defs, rem) = split_chain_defs(&eqs);
    if defs.is_empty() || rem.len() != 2 || ineqs.is_empty() {
        return Ok(None);
    }
    let sub0 = apply_chain_defs(&rem[0], &defs);
    let sub1 = apply_chain_defs(&rem[1], &defs);
    let Some((b_var, q_var, b_val, q_val)) = solve_pos_gp_pair(&sub0, &sub1, &ineqs) else {
        return Ok(None);
    };
    let tuple = expand_chain_tuple(b_var, b_val, q_var, q_val, &defs);
    let vars: Vec<SymbolId> = tuple.keys().cloned().collect();
    let domain = Domain::real();
    if vars.len() != defs.len() + 2 || !tuple_satisfies_all(items, &tuple, &domain) {
        return Ok(None);
    }
    Ok(Some(build_tuple_solution(
        input,
        vars,
        vec![tuple],
        domain,
        "sys_v43_gp_chain",
        Vec::new(),
        None,
    )))
}

fn expand_chain_tuple(
    b_var: SymbolId,
    b_val: Rat,
    q_var: SymbolId,
    q_val: Rat,
    defs: &[(SymbolId, Expr)],
) -> Tuple {
    let mut tuple = BTreeMap::from([
        (b_var, expr_from_rat(&b_val)),
        (q_var, expr_from_rat(&q_val)),
    ]);
    for _ in 0..defs.len() {
        for (sym, rhs) in defs {
            let val = sub_expr(rhs, &tuple);
            if val.free_symbols().is_empty() {
                tuple.insert(sym.clone(), canon(&val).unwrap_or(val));
            }
        }
    }
    tuple
}

fn split_chain_defs(eqs: &[Expr]) -> (Vec<(SymbolId, Expr)>, Vec<Expr>) {
    let mut defs: Vec<(SymbolId, Expr)> = Vec::new();
    let mut rem = Vec::new();
    for eq in eqs {
        if let Some((sym, rhs)) = parse_isolated_var(eq)
            && !rhs.free_symbols().contains(&sym)
            && parse_monomial_expr(&rhs).is_some()
            && !defs.iter().any(|(s, _)| s == &sym)
        {
            defs.push((sym, rhs));
        } else {
            rem.push(eq.clone());
        }
    }
    (defs, rem)
}

fn apply_chain_defs(expr: &Expr, defs: &[(SymbolId, Expr)]) -> Expr {
    let map: Tuple = defs.iter().cloned().collect();
    let mut cur = expr.clone();
    for _ in 0..4 {
        let next = sub_expr(&cur, &map);
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

fn solve_pos_gp_pair(
    eq0: &Expr,
    eq1: &Expr,
    ineqs: &[Expr],
) -> Option<(SymbolId, SymbolId, Rat, Rat)> {
    let (m0, r0) = parse_monomial_ratio_eq(eq0)?;
    let (m1, r1) = parse_monomial_ratio_eq(eq1)?;
    let mut vars: Vec<SymbolId> = m0.keys().chain(m1.keys()).cloned().collect();
    vars.sort();
    vars.dedup();
    if vars.len() != 2 || !r0.is_positive() || !r1.is_positive() {
        return None;
    }
    let (v0, v1) = (vars[0].clone(), vars[1].clone());
    if !requires_positive(ineqs, &v0) || !requires_positive(ineqs, &v1) {
        return None;
    }
    let (a, b) = (*m0.get(&v0).unwrap_or(&0), *m0.get(&v1).unwrap_or(&0));
    let (c, d) = (*m1.get(&v0).unwrap_or(&0), *m1.get(&v1).unwrap_or(&0));
    let det = a.checked_mul(d)?.checked_sub(b.checked_mul(c)?)?;
    if det == 0 {
        return None;
    }
    let val0 = pow_rat_signed(&r0, d)?
        .checked_div(&pow_rat_signed(&r1, b)?)
        .ok()?;
    let val1 = pow_rat_signed(&r1, a)?
        .checked_div(&pow_rat_signed(&r0, c)?)
        .ok()?;
    Some((
        v0,
        v1,
        exact_pos_root(&val0, det)?,
        exact_pos_root(&val1, det)?,
    ))
}

fn requires_positive(ineqs: &[Expr], var: &SymbolId) -> bool {
    ineqs.iter().any(|r| match r {
        Expr::Rel(RelOp::Gt, l, z) if **l == Expr::Symbol(var.clone()) => {
            exact_rel_holds(RelOp::Ge, z, &Expr::int(0))
        }
        Expr::Rel(RelOp::Lt, z, l) if **l == Expr::Symbol(var.clone()) => {
            exact_rel_holds(RelOp::Ge, z, &Expr::int(0))
        }
        _ => false,
    })
}

fn pow_rat_signed(r: &Rat, exp: i64) -> Option<Rat> {
    let e = i32::try_from(exp).ok()?;
    (-24..=24)
        .contains(&e)
        .then(|| r.checked_pow(e).ok())
        .flatten()
}

fn exact_pos_root(val: &Rat, det: i64) -> Option<Rat> {
    let base = if det < 0 {
        val.checked_recip().ok()?
    } else {
        val.clone()
    };
    let root = exact_nth_root_rat(&base, u32::try_from(det.unsigned_abs()).ok()?)?;
    root.is_positive().then_some(root)
}

pub(super) fn parse_isolated_var(eq: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

fn parse_monomial_ratio_eq(eq: &Expr) -> Option<(BTreeMap<SymbolId, i64>, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (cl, mut ml) = parse_monomial_expr(l)?;
    let (cr, mr) = parse_monomial_expr(r)?;
    if cl.is_zero() || cr.is_zero() {
        return None;
    }
    for (s, e) in mr {
        let next = ml.get(&s).copied().unwrap_or(0).checked_sub(e)?;
        if next == 0 {
            ml.remove(&s);
        } else {
            ml.insert(s, next);
        }
    }
    Some((ml, cr.checked_div(&cl).ok()?))
}

pub(super) fn parse_monomial_expr(expr: &Expr) -> Option<(Rat, BTreeMap<SymbolId, i64>)> {
    if let Some(r) = rat_from_expr(expr) {
        return Some((r, BTreeMap::new()));
    }
    match expr {
        Expr::Symbol(s) => Some((Rat::one(), BTreeMap::from([(s.clone(), 1)]))),
        Expr::Mul(xs) => {
            let (mut coeff, mut exps) = (Rat::one(), BTreeMap::new());
            for x in xs {
                let (c, m) = parse_monomial_expr(x)?;
                coeff = coeff.checked_mul(&c).ok()?;
                for (s, e) in m {
                    let next = exps.get(&s).copied().unwrap_or(0i64).checked_add(e)?;
                    if next == 0 {
                        exps.remove(&s);
                    } else {
                        exps.insert(s, next);
                    }
                }
            }
            Some((coeff, exps))
        }
        Expr::Pow(b, e) => {
            let er = rat_from_expr(e)?;
            let ei = er.is_integer().then(|| er.numer().to_i64()).flatten()?;
            let ei32 = i32::try_from(ei).ok()?;
            if !(-24..=24).contains(&ei32) {
                return None;
            }
            let (c, m) = parse_monomial_expr(b)?;
            let mut scaled = BTreeMap::new();
            for (s, v) in m {
                let next = v.checked_mul(ei)?;
                if next != 0 {
                    scaled.insert(s, next);
                }
            }
            Some((c.checked_pow(ei32).ok()?, scaled))
        }
        _ => None,
    }
}
