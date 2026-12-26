//! Shared exact arithmetic, surd denesting, interval algebra, and AST helpers
//! for `v43_sysopt` solvers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{BaseSet, Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::verify::{domain_check_const, trig_v43_interval_verify};

use super::super::eval_point::substitute_many;

pub(super) type Tuple = BTreeMap<SymbolId, Expr>;

pub(super) fn rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn const_rat(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |acc, x| acc.checked_add(&const_rat(x)?).ok()),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |acc, x| acc.checked_mul(&const_rat(x)?).ok()),
        Expr::Pow(b, ex) => {
            let bv = const_rat(b)?;
            let ev = const_rat(ex)?;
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

pub(super) fn diff_expr(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), neg_expr(r.clone())])
}

pub(super) fn neg_expr(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

pub(super) fn sub_one(e: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    let map = BTreeMap::from([(var.clone(), val.clone())]);
    substitute_many(e, &map)
}

pub(super) fn clean(e: &Expr) -> Expr {
    canon(e).unwrap_or_else(|_| e.clone())
}

pub(super) fn exact_eq(a: &Expr, b: &Expr) -> bool {
    trig_v43_interval_verify::const_eq(a, b)
}

pub(super) fn exact_cmp(a: &Expr, b: &Expr) -> Option<Ordering> {
    trig_v43_interval_verify::cmp_const_real(a, b)
}

pub(super) fn flip_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn func_args<'a>(e: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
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

pub(super) fn flatten_items(items: &[Expr]) -> Vec<Expr> {
    let mut out = Vec::new();
    for item in items {
        collect_flat(item, &mut out);
    }
    out
}

fn collect_flat(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::System(xs) => {
            for x in xs {
                collect_flat(x, out);
            }
        }
        Expr::Rel(op, l, r) => match (l.as_ref(), r.as_ref()) {
            (_, Expr::Rel(op2, mid, hi)) => {
                out.push(Expr::rel(*op, l.as_ref().clone(), mid.as_ref().clone()));
                collect_flat(
                    &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                    out,
                );
            }
            (Expr::Rel(op1, lo, mid), _) => {
                collect_flat(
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

pub(super) fn eval_rel_at(rel: &Expr, env: &Tuple) -> Option<bool> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let sl = substitute_many(l, env);
    let sr = substitute_many(r, env);
    if !sl.free_symbols().is_empty() || !sr.free_symbols().is_empty() {
        return None;
    }
    if domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
    {
        return Some(false);
    }
    if *op == RelOp::Eq {
        return Some(exact_eq(&sl, &sr) || exact_cmp(&sl, &sr) == Some(Ordering::Equal));
    }
    let ord = exact_cmp(&sl, &sr)?;
    Some(match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    })
}

pub(super) fn tuple_ok(items: &[Expr], env: &Tuple) -> bool {
    for item in flatten_items(items) {
        if let Some([Expr::Symbol(s), set_e]) = func_args(&item, "set_in", 2) {
            let Some(val) = env.get(s) else {
                return false;
            };
            if !val_in_set(val, set_e) {
                return false;
            }
            continue;
        }
        if matches!(item, Expr::Rel(..)) && eval_rel_at(&item, env) != Some(true) {
            return false;
        }
    }
    true
}

fn val_in_set(val: &Expr, set_e: &Expr) -> bool {
    let Expr::FuncCall { name, order: 0, .. } = set_e else {
        return false;
    };
    match name.as_str() {
        "set_R" => domain_check_const::reject_unsatisfiable_const(val, BaseSet::Real).is_ok(),
        "set_Z" => const_rat(val).is_some_and(|r| r.is_integer()),
        "set_N" => const_rat(val).is_some_and(|r| r.is_integer() && r.is_positive()),
        _ => false,
    }
}

pub(super) fn solve_quad_rat(a: &Rat, b: &Rat, c: &Rat) -> Option<Vec<Expr>> {
    if a.is_zero() {
        if b.is_zero() {
            return c.is_zero().then(Vec::new);
        }
        let r = c.neg_val().checked_div(b).ok()?;
        return Some(vec![rat_expr(&r)]);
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
        let r = neg_b.checked_div(&two_a).ok()?;
        return Some(vec![clean(&r.to_expr())]);
    }
    let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let r1 = neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?;
    let r2 = neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?;
    let mut out = vec![clean(&r1.to_expr()), clean(&r2.to_expr())];
    out.sort_by(|x, y| exact_cmp(x, y).unwrap_or(Ordering::Equal));
    Some(out)
}

/// Denests `sqrt(a + b * sqrt(d))` into `u + v * sqrt(d)` when exact over `Q(sqrt(d))`.
pub(super) fn denest_quad_surd(s: &QuadSurd) -> Option<QuadSurd> {
    if s.sign_real().ok()? == Ordering::Less {
        return None;
    }
    if s.b().is_zero() {
        return QuadSurd::from_sqrt_rat(s.a()).ok();
    }
    let d_rat = Rat::from_int(s.d().clone());
    let norm = s
        .a()
        .checked_mul(s.a())
        .ok()?
        .checked_sub(&s.b().checked_mul(s.b()).ok()?.checked_mul(&d_rat).ok()?)
        .ok()?;
    let m = norm.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let u_sq = s.a().checked_add(&m).ok()?.checked_div(&two).ok()?;
    let u = u_sq.checked_exact_sqrt().ok()??;
    if u.is_zero() {
        return None;
    }
    let v = s.b().checked_div(&two.checked_mul(&u).ok()?).ok()?;
    let root = QuadSurd::new(u, v, s.d().clone()).ok()?;
    let check = root.checked_mul(&root).ok()?;
    (check == *s).then_some(root)
}

pub(super) fn solve_quad_surd(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<Expr>> {
    if a.is_zero() {
        if b.is_zero() {
            return None;
        }
        let neg_c = QuadSurd::from_rat(&Rat::zero()).checked_sub(c).ok()?;
        let r = neg_c.checked_div(b).ok()?;
        return Some(vec![clean(&r.to_expr())]);
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let sign = disc.sign_real().ok()?;
    if sign == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = two.checked_mul(a).ok()?;
    let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    if sign == Ordering::Equal {
        let r = neg_b.checked_div(&two_a).ok()?;
        return Some(vec![clean(&r.to_expr())]);
    }
    let sd = denest_quad_surd(&disc)?;
    let r1 = neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?;
    let r2 = neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?;
    Some(dedup_exprs(vec![
        clean(&r1.to_expr()),
        clean(&r2.to_expr()),
    ]))
}

pub(super) fn dedup_exprs(xs: Vec<Expr>) -> Vec<Expr> {
    let mut kept: Vec<Expr> = Vec::new();
    for x in xs {
        if !x.free_symbols().is_empty() {
            continue;
        }
        let c = clean(&x);
        if !kept.iter().any(|p| exact_eq(p, &c)) {
            kept.push(c);
        }
    }
    kept.sort_by(|a, b| exact_cmp(a, b).unwrap_or_else(|| a.cmp(b)));
    kept
}

pub(super) fn dedup_tuples(vars: &[SymbolId], tuples: Vec<Tuple>) -> Vec<Tuple> {
    let mut kept: Vec<Tuple> = Vec::new();
    for t in tuples {
        if t.len() != vars.len()
            || !vars.iter().all(|v| t.contains_key(v))
            || t.values().any(|e| !e.free_symbols().is_empty())
        {
            continue;
        }
        let dup = kept.iter().any(|p| {
            vars.iter()
                .all(|v| p.get(v).zip(t.get(v)).is_some_and(|(a, b)| exact_eq(a, b)))
        });
        if !dup {
            kept.push(t);
        }
    }
    kept.sort_by(|a, b| cmp_tuples(vars, a, b));
    kept
}

fn cmp_tuples(vars: &[SymbolId], a: &Tuple, b: &Tuple) -> Ordering {
    for v in vars {
        if let (Some(va), Some(vb)) = (a.get(v), b.get(v)) {
            let ord = exact_cmp(va, vb).unwrap_or_else(|| va.cmp(vb));
            if ord != Ordering::Equal {
                return ord;
            }
        }
    }
    Ordering::Equal
}

pub(super) fn poly_const(p: &MultiPoly) -> Rat {
    p.terms()
        .get(&Monomial::new())
        .cloned()
        .unwrap_or_else(Rat::zero)
}

pub(super) fn poly_coeff_1(p: &MultiPoly, v: &SymbolId, deg: u32) -> Rat {
    let mono = Monomial::from([(v.clone(), deg)]);
    p.terms().get(&mono).cloned().unwrap_or_else(Rat::zero)
}

pub(super) fn poly_coeff_2(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Rat {
    let mono = Monomial::from([(x.clone(), 1), (y.clone(), 1)]);
    p.terms().get(&mono).cloned().unwrap_or_else(Rat::zero)
}

pub(super) fn poly_total_degree(p: &MultiPoly) -> u32 {
    p.terms()
        .keys()
        .map(|m| m.values().copied().sum::<u32>())
        .max()
        .unwrap_or(0)
}

pub(super) use super::common_iv::{
    intersect_intervals, point_in_intervals, solve_poly_ineq, union_intervals,
};

pub(super) fn sqrt_expr(e: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![e])
}
