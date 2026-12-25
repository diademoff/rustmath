//! Row-wise transcendental-to-algebraic TCB verification helpers for 2x2 exp/log systems.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::verify::{exact_eval, exp_subst_eval};

use super::ext2::eq_equiv;
use super::trans_combo::check_single_combo_implication;

/// Independently verifies that every real solution of `orig` satisfies algebraic equation `alg`.
pub(super) fn row_implies_alg(orig: &Expr, alg: &Expr, vars: &[SymbolId; 2]) -> bool {
    let pre = cancel_exp_log(orig);
    if eq_equiv(&pre, alg) {
        return true;
    }
    if let Some(exp_alg) = derive_exp_alg(&pre)
        && eq_equiv(&exp_alg, alg)
    {
        return true;
    }
    if let Some(log_alg) = derive_log_sum_alg(&pre)
        && eq_equiv(&log_alg, alg)
    {
        return true;
    }
    if let Some(vb_alg) = derive_varbase_alg(&pre)
        && eq_equiv(&vb_alg, alg)
    {
        return true;
    }
    if let Some(nl_alg) = derive_nested_log_alg(&pre)
        && eq_equiv(&nl_alg, alg)
    {
        return true;
    }
    check_single_combo_implication(&pre, alg, vars)
}

pub(super) fn derive_log_sum_alg(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let mut terms = Vec::new();
    flatten_signed_add(l, 1, &mut terms);
    flatten_signed_add(r, -1, &mut terms);
    let mut c_sum = Rat::zero();
    let mut logs = Vec::new();
    for t in &terms {
        if let Some(c) = exact_eval::constant_rational(t) {
            c_sum = c_sum.checked_add(&c).ok()?;
        } else if let Some((coeff, arg, base)) = split_log_term(t) {
            let bpv = exp_subst_eval::const_base_primes(&base)?;
            logs.push((coeff, arg, bpv));
        } else {
            return None;
        }
    }
    if logs.is_empty() {
        return None;
    }
    let unit = logs[0].2.clone();
    let mut base_rat = Rat::one();
    for (&p, e) in &unit {
        let ei = i32::try_from(e.is_integer().then(|| e.numer().to_i64()).flatten()?).ok()?;
        base_rat = base_rat
            .checked_mul(&Rat::from_i64(p).checked_pow(ei).ok()?)
            .ok()?;
    }
    let mut scaled = Vec::new();
    let mut lcm_d = c_sum.denom().to_i64()?;
    for (coeff, arg, bpv) in logs {
        let ratio = exp_subst_eval::vec_ratio(&bpv, &unit)?;
        let eff = coeff.checked_div(&ratio).ok()?;
        lcm_d = lcm(lcm_d, eff.denom().to_i64()?)?;
        if lcm_d > 12 {
            return None;
        }
        scaled.push((eff, arg));
    }
    build_log_prod_eq(&base_rat, &c_sum, lcm_d, scaled)
}

fn build_log_prod_eq(
    base_rat: &Rat,
    c_sum: &Rat,
    lcm_d: i64,
    scaled: Vec<(Rat, Expr)>,
) -> Option<Expr> {
    let mult = Rat::from_i64(lcm_d);
    let ci = c_sum.checked_mul(&mult).ok()?.numer().to_i64()?;
    if ci.abs() > 8 {
        return None;
    }
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    if ci > 0 {
        pos.push(Expr::Rat(
            base_rat.checked_pow(i32::try_from(ci).ok()?).ok()?,
        ));
    } else if ci < 0 {
        neg.push(Expr::Rat(
            base_rat.checked_pow(i32::try_from(-ci).ok()?).ok()?,
        ));
    }
    for (eff, arg) in scaled {
        let e = eff.checked_mul(&mult).ok()?.numer().to_i64()?;
        if e.abs() > 6 {
            return None;
        }
        let dst = if e > 0 { &mut pos } else { &mut neg };
        dst.push(if e.abs() == 1 {
            arg
        } else {
            Expr::pow(arg, Expr::int(e.abs()))
        });
    }
    let prod = |mut v: Vec<Expr>| match v.len() {
        0 => Expr::int(1),
        1 => v.remove(0),
        _ => Expr::mul(v),
    };
    Some(Expr::rel(RelOp::Eq, prod(pos), prod(neg)))
}

fn cancel_exp_log(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(b, e) => {
            let nb = cancel_exp_log(b);
            let ne = cancel_exp_log(e);
            if let Some(bpv) = exp_subst_eval::const_base_primes(&nb)
                && let Some(rewritten) = expand_pow_logs(&nb, &bpv, &ne)
            {
                return rewritten;
            }
            Expr::pow(nb, ne)
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(cancel_exp_log).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(cancel_exp_log).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(cancel_exp_log).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, cancel_exp_log(l), cancel_exp_log(r)),
        other => other.clone(),
    }
}

fn expand_pow_logs(base: &Expr, bpv: &BTreeMap<i64, Rat>, exp: &Expr) -> Option<Expr> {
    let terms = match exp {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut facs = Vec::new();
    let mut saw = false;
    for t in terms {
        if let Some((c, arg, lb)) = split_log_term(t)
            && let Some(lpv) = exp_subst_eval::const_base_primes(&lb)
            && let Some(ratio) = exp_subst_eval::vec_ratio(bpv, &lpv)
        {
            let p = c.checked_mul(&ratio).ok()?;
            let pi = p.is_integer().then(|| p.numer().to_i64()).flatten()?;
            if !(-6..=6).contains(&pi) {
                return None;
            }
            saw = true;
            facs.push(if pi == 1 {
                arg
            } else {
                Expr::pow(arg, Expr::int(pi))
            });
        } else {
            facs.push(Expr::pow(base.clone(), t.clone()));
        }
    }
    saw.then(|| {
        if facs.len() == 1 {
            facs.remove(0)
        } else {
            Expr::mul(facs)
        }
    })
}

fn split_log_term(t: &Expr) -> Option<(Rat, Expr, Expr)> {
    match t {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            Some((Rat::one(), a[0].clone(), a[1].clone()))
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            Some((Rat::one(), a[0].clone(), Expr::int(10)))
        }
        Expr::Mul(xs) => {
            let mut c = Rat::one();
            let mut found = None;
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    c = c.checked_mul(&r).ok()?;
                } else if found.is_none() {
                    let (ic, arg, base) = split_log_term(x)?;
                    c = c.checked_mul(&ic).ok()?;
                    found = Some((arg, base));
                } else {
                    return None;
                }
            }
            let (arg, base) = found?;
            Some((c, arg, base))
        }
        _ => None,
    }
}

fn derive_exp_alg(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    for (s, o) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        if exact_eval::constant_rational(o) == Some(Rat::one())
            && let Expr::Pow(b, e) = s
        {
            if exact_eval::constant_rational(b).is_some_and(|v| v.is_positive() && !v.is_one()) {
                return Some(Expr::rel(RelOp::Eq, e.as_ref().clone(), Expr::int(0)));
            }
            if let Expr::Pow(ib, ie) = b.as_ref()
                && exact_eval::constant_rational(ib).is_some_and(|v| v.is_positive() && !v.is_one())
            {
                return Some(Expr::rel(
                    RelOp::Eq,
                    Expr::mul(vec![ie.as_ref().clone(), e.as_ref().clone()]),
                    Expr::int(0),
                ));
            }
        }
    }
    let mut map: BTreeMap<i64, Vec<Expr>> = BTreeMap::new();
    if !decomp_exp(l, &Expr::int(1), &mut map)
        || !decomp_exp(r, &Expr::int(-1), &mut map)
        || map.len() != 1
    {
        return None;
    }
    let (_, terms) = map.into_iter().next()?;
    Some(Expr::rel(RelOp::Eq, Expr::add(terms), Expr::int(0)))
}

fn decomp_exp(e: &Expr, scale: &Expr, map: &mut BTreeMap<i64, Vec<Expr>>) -> bool {
    if let Some(pv) = exp_subst_eval::const_base_primes(e) {
        for (p, m) in pv {
            map.entry(p)
                .or_default()
                .push(Expr::mul(vec![Expr::Rat(m), scale.clone()]));
        }
        return true;
    }
    match e {
        Expr::Mul(xs) => xs.iter().all(|x| decomp_exp(x, scale, map)),
        Expr::Pow(b, exp) => decomp_exp(
            b,
            &Expr::mul(vec![scale.clone(), exp.as_ref().clone()]),
            map,
        ),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            decomp_exp(&a[0], &Expr::mul(vec![Expr::rat(1, 2), scale.clone()]), map)
        }
        _ => false,
    }
}

fn derive_varbase_alg(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (ls, val) = match (
        exact_eval::constant_rational(r),
        exact_eval::constant_rational(l),
    ) {
        (Some(c), None) => (l.as_ref(), c),
        (None, Some(c)) => (r.as_ref(), c),
        _ => return None,
    };
    let (coeff, arg, base) = split_log_term(ls)?;
    let exp = val.checked_div(&coeff).ok()?;
    let ei = exp.is_integer().then(|| exp.numer().to_i64()).flatten()?;
    if !(0..=8).contains(&ei) {
        return None;
    }
    Some(Expr::rel(
        RelOp::Eq,
        arg,
        if ei == 0 {
            Expr::int(1)
        } else {
            Expr::pow(base, Expr::int(ei))
        },
    ))
}

fn derive_nested_log_alg(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (ls, val) = match (
        exact_eval::constant_rational(r),
        exact_eval::constant_rational(l),
    ) {
        (Some(c), None) => (l.as_ref(), c),
        (None, Some(c)) => (r.as_ref(), c),
        _ => return None,
    };
    let (c1, inner, b1) = split_log_term(ls)?;
    let e1 = i32::try_from(val.checked_div(&c1).ok()?.numer().to_i64()?).ok()?;
    let rhs1 = exact_eval::constant_rational(&b1)?.checked_pow(e1).ok()?;
    let (c2, inner2, b2) = split_log_term(&inner)?;
    let e2 = i32::try_from(rhs1.checked_div(&c2).ok()?.numer().to_i64()?).ok()?;
    let rhs2 = exact_eval::constant_rational(&b2)?.checked_pow(e2).ok()?;
    Some(Expr::rel(RelOp::Eq, inner2, Expr::Rat(rhs2)))
}

pub(super) fn flatten_signed_add(e: &Expr, sign: i64, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_signed_add(x, sign, out)),
        other => out.push(if sign == 1 {
            other.clone()
        } else {
            Expr::mul(vec![Expr::int(-1), other.clone()])
        }),
    }
}

fn lcm(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x > 0)
        .then(|| (a.abs() / x).checked_mul(b.abs()))
        .flatten()
}
