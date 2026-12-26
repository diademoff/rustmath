//! Independent TCB verification for transcendental `eval_where` routes:
//! - Case E: Logarithm change-of-base ratio verification.
//! - Case F: Trigonometric quadrant & identity verification (`trig_verify`).

#![forbid(unsafe_code)]

#[path = "eval_where_v43_verify_trig.rs"]
mod trig_verify;

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::{Int, Rat};

use super::{
    ClaimedValues, as_small_rat_tcb, eval_const_tcb, flatten_cond_tcb, map_vec,
    quad_surd_const_tcb, rat_to_expr_tcb, val_equiv_tcb,
};

/// Independently verifies Case E (log) or Case F (trig) `eval_where` claims.
pub(super) fn check(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    check_log_tcb(target, cond, claimed) || trig_verify::check_trig(target, cond, claimed)
}

struct LogEqTcb {
    arg: BTreeMap<SymbolId, Rat>,
    base: BTreeMap<SymbolId, Rat>,
    rhs: Expr,
}

fn check_log_tcb(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    let ClaimedValues::Single(ans) = claimed else {
        return false;
    };
    let (eqs, guards) = flatten_cond_tcb(cond);
    if eqs.is_empty() || !guards.is_empty() {
        return false;
    }
    let Some(log_eqs) = map_vec(&eqs, parse_log_eq_tcb) else {
        return false;
    };
    let Some(basis) = solve_log_basis_tcb(&log_eqs) else {
        return false;
    };
    let mut changed = false;
    let Some(expected) = rewrite_log_tcb(target, &basis, &mut changed, 0) else {
        return false;
    };
    changed && val_equiv_tcb(&expected, ans)
}

fn parse_log_eq_tcb(eq: &Expr) -> Option<LogEqTcb> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    match_log_side_tcb(l, r).or_else(|| match_log_side_tcb(r, l))
}

fn match_log_side_tcb(side: &Expr, rhs: &Expr) -> Option<LogEqTcb> {
    let Expr::Func(FuncKind::Log, args) = side else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let arg = extract_monomial_tcb(&args[0], 0)?;
    let base = extract_monomial_tcb(&args[1], 0)?;
    let mut vars: BTreeSet<SymbolId> = arg.keys().cloned().collect();
    vars.extend(base.keys().cloned());
    if vars.is_empty() || rhs.free_symbols().iter().any(|s| vars.contains(s)) {
        return None;
    }
    Some(LogEqTcb {
        arg,
        base,
        rhs: rhs.clone(),
    })
}

fn extract_monomial_tcb(expr: &Expr, depth: usize) -> Option<BTreeMap<SymbolId, Rat>> {
    if depth > 32 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(s) => Some(BTreeMap::from([(s.clone(), Rat::one())])),
        Expr::Mul(xs) => {
            let mut acc: BTreeMap<SymbolId, Rat> = BTreeMap::new();
            for x in xs {
                for (k, v) in extract_monomial_tcb(x, next)? {
                    let slot = acc.entry(k).or_insert_with(Rat::zero);
                    *slot = slot.checked_add(&v).ok()?;
                }
            }
            acc.retain(|_, v| !v.is_zero());
            Some(acc)
        }
        Expr::Pow(b, e) => scale_mono_tcb(extract_monomial_tcb(b, next)?, &as_small_rat_tcb(e)?),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            scale_mono_tcb(extract_monomial_tcb(&args[0], next)?, &half)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = as_small_rat_tcb(&args[0])?;
            if !n.is_integer() || n.numer().to_i64().is_none_or(|d| d < 2) {
                return None;
            }
            let factor = Rat::new(Int::one(), n.numer()).ok()?;
            scale_mono_tcb(extract_monomial_tcb(&args[1], next)?, &factor)
        }
        _ => None,
    }
}

fn scale_mono_tcb(
    mut map: BTreeMap<SymbolId, Rat>,
    factor: &Rat,
) -> Option<BTreeMap<SymbolId, Rat>> {
    for v in map.values_mut() {
        *v = v.checked_mul(factor).ok()?;
    }
    map.retain(|_, v| !v.is_zero());
    Some(map)
}

fn solve_log_basis_tcb(eqs: &[LogEqTcb]) -> Option<BTreeMap<SymbolId, Expr>> {
    let mut vars = BTreeSet::new();
    for eq in eqs {
        vars.extend(eq.arg.keys().cloned());
        vars.extend(eq.base.keys().cloned());
    }
    if eqs.len() == 1 && vars.len() == 2 {
        return solve_single_log_tcb(&eqs[0], vars);
    }
    for ref_var in &vars {
        if let Some(vals) = solve_star_log_tcb(eqs, ref_var, vars.len()) {
            return Some(vals);
        }
    }
    None
}

fn solve_single_log_tcb(
    eq: &LogEqTcb,
    vars: BTreeSet<SymbolId>,
) -> Option<BTreeMap<SymbolId, Expr>> {
    let mut it = vars.into_iter();
    let (u, w) = (it.next()?, it.next()?);
    let r = eq.arg.get(&u).cloned().unwrap_or_else(Rat::zero);
    let s = eq.arg.get(&w).cloned().unwrap_or_else(Rat::zero);
    let p = eq.base.get(&u).cloned().unwrap_or_else(Rat::zero);
    let q = eq.base.get(&w).cloned().unwrap_or_else(Rat::zero);
    let num = eval_const_tcb(&Expr::add(vec![
        Expr::mul(vec![eq.rhs.clone(), rat_to_expr_tcb(&p)]),
        rat_to_expr_tcb(&r.neg_val()),
    ]));
    let den = eval_const_tcb(&Expr::add(vec![
        rat_to_expr_tcb(&s),
        Expr::mul(vec![Expr::int(-1), eq.rhs.clone(), rat_to_expr_tcb(&q)]),
    ]));
    if quad_surd_const_tcb(&den).is_some_and(|z| z.is_zero()) {
        return None;
    }
    let lw = eval_const_tcb(&Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]));
    Some(BTreeMap::from([(u, Expr::int(1)), (w, lw)]))
}

fn solve_star_log_tcb(
    eqs: &[LogEqTcb],
    ref_var: &SymbolId,
    count: usize,
) -> Option<BTreeMap<SymbolId, Expr>> {
    let mut vals = BTreeMap::from([(ref_var.clone(), Expr::int(1))]);
    for eq in eqs {
        if eq.arg.len() != 1 || eq.base.len() != 1 {
            return None;
        }
        let ((ak, av), (bk, bv)) = (eq.arg.iter().next()?, eq.base.iter().next()?);
        if bk == ref_var && ak != ref_var {
            let sc = bv.checked_div(av).ok()?;
            vals.insert(
                ak.clone(),
                Expr::mul(vec![rat_to_expr_tcb(&sc), eq.rhs.clone()]),
            );
        } else if ak == ref_var && bk != ref_var {
            let sc = av.checked_div(bv).ok()?;
            let inv = Expr::pow(eq.rhs.clone(), Expr::int(-1));
            vals.insert(bk.clone(), Expr::mul(vec![rat_to_expr_tcb(&sc), inv]));
        } else {
            return None;
        }
    }
    (vals.len() == count).then_some(vals)
}

fn rewrite_log_tcb(
    expr: &Expr,
    basis: &BTreeMap<SymbolId, Expr>,
    changed: &mut bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 48 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let am = extract_monomial_tcb(&args[0], 0)?;
            let bm = extract_monomial_tcb(&args[1], 0)?;
            let num = combo_tcb(&am, basis)?;
            let den = combo_tcb(&bm, basis)?;
            if quad_surd_const_tcb(&den).is_some_and(|z| z.is_zero()) {
                return None;
            }
            *changed = true;
            Some(eval_const_tcb(&Expr::mul(vec![
                num,
                Expr::pow(den, Expr::int(-1)),
            ])))
        }
        Expr::Add(xs) => map_vec(xs, |x| rewrite_log_tcb(x, basis, changed, next)).map(Expr::add),
        Expr::Mul(xs) => map_vec(xs, |x| rewrite_log_tcb(x, basis, changed, next)).map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_log_tcb(b, basis, changed, next)?,
            rewrite_log_tcb(e, basis, changed, next)?,
        )),
        other => Some(other.clone()),
    }
}

fn combo_tcb(mono: &BTreeMap<SymbolId, Rat>, basis: &BTreeMap<SymbolId, Expr>) -> Option<Expr> {
    let mut terms = Vec::with_capacity(mono.len());
    for (k, e) in mono {
        let v = basis.get(k)?;
        terms.push(Expr::mul(vec![rat_to_expr_tcb(e), v.clone()]));
    }
    Some(if terms.is_empty() {
        Expr::int(0)
    } else {
        eval_const_tcb(&Expr::add(terms))
    })
}
