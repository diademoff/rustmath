//! Row-wise transcendental-to-algebraic reduction for 2x2 exp/log systems.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;

use super::exp_subst_common::{const_base_primes, eval_const_rat, vec_ratio};
use super::poly_extract::rat_expr;

pub(super) fn has_trans_in_vars(e: &Expr, vars: &[SymbolId; 2]) -> bool {
    match e {
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, args) => args
            .iter()
            .any(|a| a.free_symbols().iter().any(|s| vars.contains(s))),
        Expr::Pow(_, exp) if exp.free_symbols().iter().any(|s| vars.contains(s)) => true,
        other => other.any_child(|c| has_trans_in_vars(c, vars)),
    }
}

/// Reduces one transcendental equation row in `(x, y)` into an equivalent algebraic equation
/// on the intrinsic domain recorded in `guards`.
pub(super) fn reduce_row(
    row: &Expr,
    vars: &[SymbolId; 2],
    guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    let pre = simplify_exp_log_cancel(row, guards);
    if !has_trans_in_vars(&pre, vars) {
        return canon(&pre).ok();
    }
    let Expr::Rel(RelOp::Eq, l, r) = &pre else {
        return None;
    };
    if let Some(eq) = reduce_exp_row(l, r, vars) {
        return canon(&eq).ok();
    }
    if let Some(eq) = reduce_nested_log_row(l, r, guards) {
        return canon(&eq).ok();
    }
    if let Some(eq) = reduce_log_sum_row(l, r, vars, guards) {
        return canon(&eq).ok();
    }
    if let Some(eq) = reduce_varbase_log_row(l, r, guards) {
        return canon(&eq).ok();
    }
    super::m2_sys_trans_combo::reduce_single_combo_row(&pre, vars, guards)
}

fn push_guard(guards: &mut Vec<Constraint>, c: Constraint) {
    if !guards.contains(&c) {
        guards.push(c);
    }
}

/// Simplifies `b^(c + k * log_{b2}(A))` when `b = b2^r` into `b^c * A^(r*k)` with `A > 0`.
fn simplify_exp_log_cancel(expr: &Expr, guards: &mut Vec<Constraint>) -> Expr {
    match expr {
        Expr::Pow(b, e) => {
            let nb = simplify_exp_log_cancel(b, guards);
            let ne = simplify_exp_log_cancel(e, guards);
            if let Some(bpv) = const_base_primes(&nb)
                && let Some(rewritten) = expand_pow_with_logs(&nb, &bpv, &ne, guards)
            {
                return rewritten;
            }
            Expr::pow(nb, ne)
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| simplify_exp_log_cancel(x, guards))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| simplify_exp_log_cancel(x, guards))
                .collect(),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| simplify_exp_log_cancel(x, guards))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            simplify_exp_log_cancel(l, guards),
            simplify_exp_log_cancel(r, guards),
        ),
        other => other.clone(),
    }
}

fn expand_pow_with_logs(
    base: &Expr,
    bpv: &BTreeMap<i64, Rat>,
    exp: &Expr,
    guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    let terms = match exp {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut factors = Vec::new();
    let mut saw_log = false;
    for t in terms {
        if let Some((coeff, arg, lbase)) = extract_scaled_log(t)
            && let Some(lpv) = const_base_primes(&lbase)
            && let Some(ratio) = vec_ratio(bpv, &lpv)
        {
            let power = coeff.checked_mul(&ratio).ok()?;
            if !power.is_integer() {
                return None;
            }
            let pi = power.numer().to_i64()?;
            if !(-6..=6).contains(&pi) {
                return None;
            }
            saw_log = true;
            push_guard(guards, Constraint::positive(arg.clone()));
            factors.push(if pi == 1 {
                arg
            } else {
                Expr::pow(arg, Expr::int(pi))
            });
        } else {
            factors.push(Expr::pow(base.clone(), t.clone()));
        }
    }
    saw_log.then(|| {
        if factors.len() == 1 {
            factors.remove(0)
        } else {
            Expr::mul(factors)
        }
    })
}

fn extract_scaled_log(term: &Expr) -> Option<(Rat, Expr, Expr)> {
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
                if let Some(r) = eval_const_rat(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if found.is_none() {
                    let (c, arg, base) = extract_scaled_log(x)?;
                    coeff = coeff.checked_mul(&c).ok()?;
                    found = Some((arg, base));
                } else {
                    return None;
                }
            }
            let (arg, base) = found?;
            Some((coeff, arg, base))
        }
        _ => None,
    }
}

/// Reduces single-prime exponential product equations `prod b_i^{e_i} = prod c_j^{f_j}` or `b^E = 1`.
fn reduce_exp_row(l: &Expr, r: &Expr, vars: &[SymbolId; 2]) -> Option<Expr> {
    if let Some(eq) = reduce_pow_eq_one(l, r).or_else(|| reduce_pow_eq_one(r, l)) {
        return Some(eq);
    }
    let mut map: BTreeMap<i64, Vec<Expr>> = BTreeMap::new();
    if !decompose_exp_side(l, &Expr::int(1), &mut map, vars)
        || !decompose_exp_side(r, &Expr::int(-1), &mut map, vars)
        || map.len() != 1
    {
        return None;
    }
    let (_, terms) = map.into_iter().next()?;
    let lhs = if terms.len() == 1 {
        terms.into_iter().next()?
    } else {
        Expr::add(terms)
    };
    Some(Expr::rel(RelOp::Eq, lhs, Expr::int(0)))
}

fn reduce_pow_eq_one(side: &Expr, other: &Expr) -> Option<Expr> {
    if eval_const_rat(other) != Some(Rat::one()) {
        return None;
    }
    let Expr::Pow(b, e) = side else { return None };
    if let Some(r) = eval_const_rat(b)
        && r.is_positive()
        && !r.is_one()
    {
        return Some(Expr::rel(RelOp::Eq, e.as_ref().clone(), Expr::int(0)));
    }
    // Nested power `(b^e1)^e2 = 1` with `b > 0, b != 1` => `e1 * e2 = 0`.
    if let Expr::Pow(inner_b, inner_e) = b.as_ref()
        && let Some(r) = eval_const_rat(inner_b)
        && r.is_positive()
        && !r.is_one()
    {
        return Some(Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![inner_e.as_ref().clone(), e.as_ref().clone()]),
            Expr::int(0),
        ));
    }
    None
}

fn decompose_exp_side(
    e: &Expr,
    scale: &Expr,
    map: &mut BTreeMap<i64, Vec<Expr>>,
    vars: &[SymbolId; 2],
) -> bool {
    if let Some(pv) = const_base_primes(e) {
        for (p, m) in pv {
            let term = if m.is_one() {
                scale.clone()
            } else {
                Expr::mul(vec![rat_expr(&m), scale.clone()])
            };
            map.entry(p).or_default().push(term);
        }
        return true;
    }
    match e {
        Expr::Mul(xs) => xs.iter().all(|x| decompose_exp_side(x, scale, map, vars)),
        Expr::Pow(b, exp) => {
            if has_trans_in_vars(exp, vars) {
                return false;
            }
            let next = if *scale == Expr::int(1) {
                exp.as_ref().clone()
            } else {
                Expr::mul(vec![scale.clone(), exp.as_ref().clone()])
            };
            decompose_exp_side(b, &next, map, vars)
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let next = Expr::mul(vec![Expr::rat(1, 2), scale.clone()]);
            decompose_exp_side(&a[0], &next, map, vars)
        }
        _ => false,
    }
}

/// Peels nested `log_b(log_b2(A)) = c` (`sk_7_160`).
fn reduce_nested_log_row(l: &Expr, r: &Expr, guards: &mut Vec<Constraint>) -> Option<Expr> {
    let (log_side, const_val) = match (eval_const_rat(r), eval_const_rat(l)) {
        (Some(c), None) => (l, c),
        (None, Some(c)) => (r, c),
        _ => return None,
    };
    let (c1, inner, b1) = extract_scaled_log(log_side)?;
    let exp1 = const_val.checked_div(&c1).ok()?;
    let b1_r = eval_const_rat(&b1)?;
    if !b1_r.is_positive() || b1_r.is_one() || !exp1.is_integer() {
        return None;
    }
    let ei = i32::try_from(exp1.numer().to_i64()?).ok()?;
    if !(-4..=4).contains(&ei) {
        return None;
    }
    let rhs1 = b1_r.checked_pow(ei).ok()?;
    push_guard(guards, Constraint::positive(inner.clone()));
    let (c2, inner2, b2) = extract_scaled_log(&inner)?;
    let exp2 = rhs1.checked_div(&c2).ok()?;
    let b2_r = eval_const_rat(&b2)?;
    if !b2_r.is_positive() || b2_r.is_one() || !exp2.is_integer() {
        return None;
    }
    let ei2 = i32::try_from(exp2.numer().to_i64()?).ok()?;
    if !(-4..=4).contains(&ei2) {
        return None;
    }
    let rhs2 = b2_r.checked_pow(ei2).ok()?;
    push_guard(guards, Constraint::positive(inner2.clone()));
    Some(Expr::rel(RelOp::Eq, inner2, rat_expr(&rhs2)))
}

/// Reduces `const + sum c_i * log_{b_i}(A_i) = 0` when all `b_i` share one primitive base `B`.
fn reduce_log_sum_row(
    l: &Expr,
    r: &Expr,
    vars: &[SymbolId; 2],
    guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    let mut terms = Vec::new();
    flatten_signed_add(l, 1, &mut terms);
    flatten_signed_add(r, -1, &mut terms);
    let mut const_sum = Rat::zero();
    let mut logs: Vec<(Rat, Expr, BTreeMap<i64, Rat>)> = Vec::new();
    for t in &terms {
        if let Some(c) = eval_const_rat(t) {
            const_sum = const_sum.checked_add(&c).ok()?;
        } else if let Some((coeff, arg, base)) = extract_scaled_log(t) {
            if has_trans_in_vars(&arg, vars) {
                return None;
            }
            let bpv = const_base_primes(&base)?;
            if bpv.is_empty() {
                return None;
            }
            logs.push((coeff, arg, bpv));
        } else {
            return None;
        }
    }
    if logs.is_empty() {
        return None;
    }
    let unit = logs[0].2.clone();
    let base_rat = prime_vec_rat(&unit)?;
    let mut scaled: Vec<(Rat, Expr)> = Vec::new();
    let mut lcm_den = const_sum.denom().to_i64()?;
    for (coeff, arg, bpv) in logs {
        let ratio = vec_ratio(&bpv, &unit)?;
        let eff = coeff.checked_div(&ratio).ok()?;
        lcm_den = lcm_i64(lcm_den, eff.denom().to_i64()?)?;
        if lcm_den > 12 {
            return None;
        }
        if arg.free_symbols().iter().any(|s| vars.contains(s)) {
            push_guard(guards, Constraint::positive(arg.clone()));
        }
        scaled.push((eff, arg));
    }
    build_log_sum_eq(&base_rat, &const_sum, lcm_den, scaled)
}

fn build_log_sum_eq(
    base_rat: &Rat,
    const_sum: &Rat,
    lcm_den: i64,
    scaled: Vec<(Rat, Expr)>,
) -> Option<Expr> {
    let mult = Rat::from_i64(lcm_den);
    let c_int = const_sum.checked_mul(&mult).ok()?.numer().to_i64()?;
    if c_int.abs() > 8 {
        return None;
    }
    let (mut pos_facs, mut neg_facs) = (Vec::new(), Vec::new());
    if c_int > 0 {
        pos_facs.push(rat_expr(
            &base_rat.checked_pow(i32::try_from(c_int).ok()?).ok()?,
        ));
    } else if c_int < 0 {
        neg_facs.push(rat_expr(
            &base_rat.checked_pow(i32::try_from(-c_int).ok()?).ok()?,
        ));
    }
    for (eff, arg) in scaled {
        let e = eff.checked_mul(&mult).ok()?.numer().to_i64()?;
        if e.abs() > 6 {
            return None;
        }
        let target = if e > 0 { &mut pos_facs } else { &mut neg_facs };
        let ae = e.abs();
        target.push(if ae == 1 {
            arg
        } else {
            Expr::pow(arg, Expr::int(ae))
        });
    }
    let prod = |mut v: Vec<Expr>| match v.len() {
        0 => Expr::int(1),
        1 => v.remove(0),
        _ => Expr::mul(v),
    };
    Some(Expr::rel(RelOp::Eq, prod(pos_facs), prod(neg_facs)))
}

fn reduce_varbase_log_row(l: &Expr, r: &Expr, guards: &mut Vec<Constraint>) -> Option<Expr> {
    let (log_side, val) = match (eval_const_rat(r), eval_const_rat(l)) {
        (Some(c), None) => (l, c),
        (None, Some(c)) => (r, c),
        _ => return None,
    };
    let (coeff, arg, base) = extract_scaled_log(log_side)?;
    let exp = val.checked_div(&coeff).ok()?;
    if !exp.is_integer() {
        return None;
    }
    let ei = exp.numer().to_i64()?;
    if !(0..=8).contains(&ei) {
        return None;
    }
    push_guard(guards, Constraint::positive(arg.clone()));
    push_guard(guards, Constraint::positive(base.clone()));
    push_guard(
        guards,
        Constraint::non_zero(Expr::add(vec![base.clone(), Expr::int(-1)])),
    );
    let rhs = match ei {
        0 => Expr::int(1),
        1 => base,
        _ => Expr::pow(base, Expr::int(ei)),
    };
    Some(Expr::rel(RelOp::Eq, arg, rhs))
}

fn flatten_signed_add(e: &Expr, sign: i64, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_signed_add(x, sign, out)),
        other => out.push(if sign == 1 {
            other.clone()
        } else {
            Expr::mul(vec![Expr::int(-1), other.clone()])
        }),
    }
}

fn prime_vec_rat(pv: &BTreeMap<i64, Rat>) -> Option<Rat> {
    let mut out = Rat::one();
    for (&p, e) in pv {
        if !e.is_integer() {
            return None;
        }
        let ei = i32::try_from(e.numer().to_i64()?).ok()?;
        if !(-8..=8).contains(&ei) {
            return None;
        }
        out = out
            .checked_mul(&Rat::from_i64(p).checked_pow(ei).ok()?)
            .ok()?;
    }
    Some(out)
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x > 0)
        .then(|| (a.abs() / x).checked_mul(b.abs()))
        .flatten()
}
