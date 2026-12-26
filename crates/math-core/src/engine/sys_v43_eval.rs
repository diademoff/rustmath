//! Exact closed-constant evaluation, transcendental simplification, ordering,
//! and relation/domain-guard checking for v4.3.0 system routes.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Domain, Expr, FuncKind, RelOp};
use crate::canon::canon;
use crate::num::Rat;
use crate::verify::{
    compare_verify, constant_expr_surd, exact_log_sum_sign, exact_nth_root_rat,
    trans_const_eq_holds,
};

use super::helpers::{Tuple, diff_expr, gcd_i64, mul_or_one, sub_expr};

/// Evaluates an exact rational constant expression if possible.
pub(super) fn rat_from_expr(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        _ => {
            let s = constant_expr_surd(expr)?;
            s.b().is_zero().then(|| s.a().clone())
        }
    }
}

pub(super) fn expr_from_rat(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

/// Exact rational logarithm `log_base(val)` when `val = base^r` for rational `r`.
pub(super) fn rat_log_exact(val: &Rat, base: &Rat) -> Option<Rat> {
    let pv = super::super::exp_subst_common::rat_prime_vec(val)?;
    let bv = super::super::exp_subst_common::rat_prime_vec(base)?;
    super::super::exp_subst_common::vec_ratio(&pv, &bv)
}

/// Reduces a positive rational base to its primitive root > 1 (e.g. `4 -> 2`, `1/3 -> 3`).
pub(super) fn primitive_base(b: &Rat) -> Option<Rat> {
    let pv = super::super::exp_subst_common::rat_prime_vec(b)?;
    let mut g = 0i64;
    for e in pv.values() {
        let ei = e.is_integer().then(|| e.numer().to_i64()).flatten()?;
        g = gcd_i64(g, ei.unsigned_abs() as i64);
    }
    if g <= 1 {
        return Some(if *b < Rat::one() {
            b.checked_recip().ok()?
        } else {
            b.clone()
        });
    }
    let mut res = Rat::one();
    for (&p, e) in &pv {
        let ei = i32::try_from(e.numer().to_i64()? / g).ok()?;
        res = res
            .checked_mul(&Rat::from_i64(p).checked_pow(ei).ok()?)
            .ok()?;
    }
    Some(if res < Rat::one() {
        res.checked_recip().ok()?
    } else {
        res
    })
}

/// Exact power `base^exp` simplified to rational or canonical power expression.
pub(super) fn pow_expr_exact(base: &Rat, exp: &Rat) -> Option<Expr> {
    if !base.is_positive() {
        return None;
    }
    if exp.is_integer() {
        let ei = i32::try_from(exp.numer().to_i64()?).ok()?;
        if (-12..=12).contains(&ei) {
            return Some(expr_from_rat(&base.checked_pow(ei).ok()?));
        }
    }
    let den = u32::try_from(exp.denom().to_i64()?).ok()?;
    let num = i32::try_from(exp.numer().to_i64()?).ok()?;
    if (2..=12).contains(&den)
        && (-12..=12).contains(&num)
        && let Some(root) = exact_nth_root_rat(base, den)
    {
        return Some(expr_from_rat(&root.checked_pow(num).ok()?));
    }
    let raw = Expr::pow(expr_from_rat(base), expr_from_rat(exp));
    canon(&raw).ok()
}

/// Simplifies closed transcendental subexpressions `b^(k*log_b2(a) + c)` and `log_b2(b^r)`.
pub(super) fn eval_const_trans(expr: &Expr, depth: usize) -> Expr {
    if depth > 24 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| eval_const_trans(x, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| eval_const_trans(x, next)).collect()),
        Expr::Pow(b, e) => {
            let nb = eval_const_trans(b, next);
            let ne = eval_const_trans(e, next);
            simplify_const_pow(&nb, &ne).unwrap_or_else(|| Expr::pow(nb, ne))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let na = eval_const_trans(&args[0], next);
            let nb = eval_const_trans(&args[1], next);
            simplify_const_log(&na, &nb).unwrap_or_else(|| Expr::log(na, nb))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            let na = eval_const_trans(&args[0], next);
            simplify_const_log(&na, &Expr::int(10)).unwrap_or_else(|| Expr::log10(na))
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let na = eval_const_trans(&args[0], next);
            match exact_cmp_real(&na, &Expr::int(0)) {
                Some(Ordering::Greater | Ordering::Equal) => na,
                Some(Ordering::Less) => Expr::mul(vec![Expr::int(-1), na]),
                None => Expr::func(FuncKind::Abs, vec![na]),
            }
        }
        Expr::Func(k, args) => {
            Expr::func(*k, args.iter().map(|a| eval_const_trans(a, next)).collect())
        }
        _ => expr.clone(),
    }
}

fn simplify_const_pow(base: &Expr, exp: &Expr) -> Option<Expr> {
    let br = rat_from_expr(base)?;
    if !br.is_positive() || br.is_one() {
        return None;
    }
    let terms = match exp {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut factors = Vec::new();
    let mut changed = false;
    for t in terms {
        if let Some((coeff, arg, lbase)) = extract_const_log_term(t)
            && let Some(lb) = rat_from_expr(&lbase)
            && let Some(ratio) = rat_log_exact(&br, &lb)
        {
            let p = coeff.checked_mul(&ratio).ok()?;
            changed = true;
            factors.push(if p.is_one() {
                arg
            } else {
                Expr::pow(arg, expr_from_rat(&p))
            });
        } else {
            factors.push(Expr::pow(base.clone(), t.clone()));
        }
    }
    changed.then(|| mul_or_one(factors))
}

fn simplify_const_log(arg: &Expr, base: &Expr) -> Option<Expr> {
    let br = rat_from_expr(base)?;
    if !br.is_positive() || br.is_one() {
        return None;
    }
    if let Some(ar) = rat_from_expr(arg)
        && let Some(r) = rat_log_exact(&ar, &br)
    {
        return Some(expr_from_rat(&r));
    }
    if let Expr::Pow(inner_b, inner_e) = arg {
        if let Some(ib) = rat_from_expr(inner_b)
            && let Some(ratio) = rat_log_exact(&ib, &br)
        {
            return Some(Expr::mul(vec![
                expr_from_rat(&ratio),
                inner_e.as_ref().clone(),
            ]));
        }
        if exact_cmp_real(inner_b, &Expr::int(0)) == Some(Ordering::Greater)
            && let Some(inner_log) = simplify_const_log(inner_b, base)
        {
            return Some(Expr::mul(vec![inner_e.as_ref().clone(), inner_log]));
        }
    }
    if let Expr::Func(FuncKind::Sqrt, xs) = arg
        && xs.len() == 1
        && let Some(inner) = simplify_const_log(&xs[0], base)
    {
        return Some(Expr::mul(vec![Expr::rat(1, 2), inner]));
    }
    None
}

fn extract_const_log_term(term: &Expr) -> Option<(Rat, Expr, Expr)> {
    match term {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            Some((Rat::one(), a[0].clone(), a[1].clone()))
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            Some((Rat::one(), a[0].clone(), Expr::int(10)))
        }
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut found = None;
            for x in xs {
                if let Some(r) = rat_from_expr(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if found.is_none() {
                    let (c, a, b) = extract_const_log_term(x)?;
                    coeff = coeff.checked_mul(&c).ok()?;
                    found = Some((a, b));
                } else {
                    return None;
                }
            }
            let (a, b) = found?;
            Some((coeff, a, b))
        }
        _ => None,
    }
}

/// Checks exact real equality of two closed expressions.
pub(super) fn exact_eq_holds(l: &Expr, r: &Expr) -> bool {
    let nl = eval_const_trans(l, 0);
    let nr = eval_const_trans(r, 0);
    trans_const_eq_holds(&nl, &nr)
}

/// Exact real ordering of two closed expressions without floating-point heuristics.
pub(super) fn exact_cmp_real(l: &Expr, r: &Expr) -> Option<Ordering> {
    let nl = eval_const_trans(l, 0);
    let nr = eval_const_trans(r, 0);
    if trans_const_eq_holds(&nl, &nr) {
        return Some(Ordering::Equal);
    }
    if let Some(ord) = compare_verify::prove_real_ordering(&nl, &nr, 0) {
        return Some(ord);
    }
    if let Some(ord) = exact_log_sum_sign(&diff_expr(&nl, &nr)) {
        return Some(ord);
    }
    cmp_log_or_pow(&nl, &nr)
}

fn cmp_log_or_pow(l: &Expr, r: &Expr) -> Option<Ordering> {
    if let (Some((a, b)), Some(rv)) = (log_const_parts(l), rat_from_expr(r)) {
        return cmp_log_vs_rat(&a, &b, &rv);
    }
    if let (Some(lv), Some((a, b))) = (rat_from_expr(l), log_const_parts(r)) {
        return cmp_log_vs_rat(&a, &b, &lv).map(Ordering::reverse);
    }
    if let (Some((a, p, q)), Some((b, u, v))) = (pos_rat_pow_parts(l), pos_rat_pow_parts(r)) {
        let lhs = a.checked_pow(p.checked_mul(v)?).ok()?;
        let rhs = b.checked_pow(u.checked_mul(q)?).ok()?;
        return Some(lhs.cmp(&rhs));
    }
    None
}

fn log_const_parts(e: &Expr) -> Option<(Rat, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let a = rat_from_expr(&xs[0])?;
            let b = rat_from_expr(&xs[1])?;
            (a.is_positive() && b.is_positive() && !b.is_one()).then_some((a, b))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            let a = rat_from_expr(&xs[0])?;
            a.is_positive().then_some((a, Rat::from_i64(10)))
        }
        _ => None,
    }
}

fn cmp_log_vs_rat(arg: &Rat, base: &Rat, rhs: &Rat) -> Option<Ordering> {
    let p = i32::try_from(rhs.numer().to_i64()?).ok()?;
    let q = i32::try_from(rhs.denom().to_i64()?).ok()?;
    if q <= 0 || p.abs() > 24 || q > 24 {
        return None;
    }
    let ord = arg.checked_pow(q).ok()?.cmp(&base.checked_pow(p).ok()?);
    Some(if *base > Rat::one() {
        ord
    } else {
        ord.reverse()
    })
}

fn pos_rat_pow_parts(e: &Expr) -> Option<(Rat, i32, i32)> {
    if let Some(r) = rat_from_expr(e) {
        return r.is_positive().then_some((r, 1, 1));
    }
    match e {
        Expr::Pow(b, exp) => {
            let br = rat_from_expr(b)?;
            let er = rat_from_expr(exp)?;
            let p = i32::try_from(er.numer().to_i64()?).ok()?;
            let q = i32::try_from(er.denom().to_i64()?).ok()?;
            (br.is_positive() && q > 0 && p.abs() <= 16 && q <= 16).then_some((br, p, q))
        }
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => rat_from_expr(&xs[0])?
            .is_positive()
            .then(|| (rat_from_expr(&xs[0]).unwrap_or_else(Rat::one), 1, 2)),
        Expr::Func(FuncKind::Root, xs) if xs.len() == 2 => {
            let q = i32::try_from(rat_from_expr(&xs[0])?.numer().to_i64()?).ok()?;
            let br = rat_from_expr(&xs[1])?;
            (br.is_positive() && (2..=12).contains(&q)).then_some((br, 1, q))
        }
        _ => None,
    }
}

/// Checks whether a closed relation `l op r` holds exactly.
pub(super) fn exact_rel_holds(op: RelOp, l: &Expr, r: &Expr) -> bool {
    match op {
        RelOp::Eq => exact_eq_holds(l, r),
        RelOp::Neq => {
            !exact_eq_holds(l, r)
                && matches!(
                    exact_cmp_real(l, r),
                    Some(Ordering::Less | Ordering::Greater)
                )
        }
        RelOp::Lt => exact_cmp_real(l, r) == Some(Ordering::Less),
        RelOp::Le => matches!(exact_cmp_real(l, r), Some(Ordering::Less | Ordering::Equal)),
        RelOp::Gt => exact_cmp_real(l, r) == Some(Ordering::Greater),
        RelOp::Ge => matches!(
            exact_cmp_real(l, r),
            Some(Ordering::Greater | Ordering::Equal)
        ),
    }
}

/// Checks whether `tuple` satisfies every relation in `rels` and every guard in `domain`.
pub(super) fn tuple_satisfies_all(rels: &[Expr], tuple: &Tuple, domain: &Domain) -> bool {
    for c in &domain.constraints {
        if !guard_holds(c, tuple) {
            return false;
        }
    }
    for rel in rels {
        let Expr::Rel(op, l, r) = rel else {
            continue;
        };
        if !exact_rel_holds(*op, &sub_expr(l, tuple), &sub_expr(r, tuple)) {
            return false;
        }
    }
    true
}

fn guard_holds(c: &Constraint, tuple: &Tuple) -> bool {
    let (op, expr) = match c {
        Constraint::Positive(e) => (RelOp::Gt, e),
        Constraint::NonNegative(e) => (RelOp::Ge, e),
        Constraint::NonZero(e) => (RelOp::Neq, e),
        Constraint::Negative(e) => (RelOp::Lt, e),
        Constraint::Zero(e) => (RelOp::Eq, e),
    };
    exact_rel_holds(op, &sub_expr(expr, tuple), &Expr::int(0))
}
