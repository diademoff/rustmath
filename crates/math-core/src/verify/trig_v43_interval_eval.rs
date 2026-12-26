//! Independent exact constant evaluation, `pi`-linear comparison, and period
//! arithmetic for `trig_v43_interval_verify` (zero solver/canonicalizer imports).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{BaseSet, Domain, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{
    compare_verify, domain_check, domain_check_const, eval, exact_eval, numeric_eval, rat_interval,
    trans_const_eq_holds, trig_eq_verify_poles, trig_equiv, trig_equiv_angles, trig_equiv_radicals,
};

/// Evaluates `rel` at `var = pt` using certified exact real arithmetic (rejects poles).
fn eval_rel_at(rel: &Expr, var: &SymbolId, pt: &Expr) -> Option<bool> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let sl = simplify_const(&domain_check::substitute_expr(l, var, pt), 0);
    let sr = simplify_const(&domain_check::substitute_expr(r, var, pt), 0);
    if domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
    {
        return Some(false);
    }
    let ord = cmp_const_real(&sl, &sr)?;
    Some(match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    })
}

/// True when every relation in `rels` holds at `var = pt` (fails closed on undecidable).
pub(crate) fn all_rels_hold(rels: &[&Expr], var: &SymbolId, pt: &Expr) -> Option<bool> {
    for rel in rels {
        if !eval_rel_at(rel, var, pt)? {
            return Some(false);
        }
    }
    Some(true)
}

/// Checks `eq` at `var = pt`, downgrading `*exact` to `false` only if numeric check is needed.
pub(super) fn eq_holds(eq: &Expr, var: &SymbolId, pt: &Expr, exact: &mut bool) -> bool {
    if let Some(v) = eval_rel_at(eq, var, pt) {
        return v;
    }
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let ok = numeric_eval::numeric_value(pt)
        .and_then(|x| numeric_eval::eval_at(l, var, x).zip(numeric_eval::eval_at(r, var, x)))
        .is_some_and(|(a, b)| (a - b).abs() <= 1e-9);
    if ok {
        *exact = false;
    }
    ok
}

/// Certified comparison of two closed real expressions via `pi`-linear math and `rat_interval`.
pub(crate) fn cmp_const_real(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if lhs == rhs {
        return Some(Ordering::Equal);
    }
    if let (Some((a0, a1)), Some((b0, b1))) = (as_pi_linear(lhs), as_pi_linear(rhs)) {
        let (d0, d1) = (a0.checked_sub(&b0).ok()?, a1.checked_sub(&b1).ok()?);
        if d1.is_zero() {
            return Some(d0.cmp(&Rat::zero()));
        }
        if d0.is_zero() {
            return Some(d1.cmp(&Rat::zero()));
        }
        let e = Expr::add(vec![Expr::Rat(d0), pi_mul(d1)]);
        return interval_sign(rat_interval::rat_interval(&e, 0)?);
    }
    if let Some(ord) = compare_verify::prove_real_ordering(lhs, rhs, 0) {
        return Some(ord);
    }
    let (sl, sr) = (simplify_const(lhs, 0), simplify_const(rhs, 0));
    if const_eq(&sl, &sr) {
        return Some(Ordering::Equal);
    }
    let diff = Expr::add(vec![sl, Expr::mul(vec![Expr::int(-1), sr])]);
    interval_sign(rat_interval::rat_interval(&diff, 0)?)
}

/// True when `a > b` (or `a >= b` if `closed`).
pub(super) fn cmp_ge(a: &Expr, b: &Expr, closed: bool) -> Option<bool> {
    cmp_const_real(a, b).map(|o| o == Ordering::Greater || (o == Ordering::Equal && closed))
}

/// Certified exact equality of two closed real expressions.
pub(crate) fn const_eq(a: &Expr, b: &Expr) -> bool {
    if a == b || eval::eval_diff_is_zero(a, b) {
        return true;
    }
    let (sa, sb) = (simplify_const(a, 0), simplify_const(b, 0));
    sa == sb
        || eval::eval_diff_is_zero(&sa, &sb)
        || trig_equiv::equivalent(&sa, &sb)
        || trig_equiv_radicals::equivalent_with_radicals(&sa, &sb, &Domain::real(), BaseSet::Real)
        || trans_const_eq_holds(&sa, &sb)
}

/// Extracts `(a, b)` from a `pi`-linear closed expression `a + b*pi` (`a, b` rational).
pub(crate) fn as_pi_linear(expr: &Expr) -> Option<(Rat, Rat)> {
    match expr {
        Expr::Const(MathConst::Pi) => Some((Rat::zero(), Rat::one())),
        Expr::Add(xs) => xs.iter().try_fold((Rat::zero(), Rat::zero()), |(a, b), x| {
            let (xa, xb) = as_pi_linear(x)?;
            Some((a.checked_add(&xa).ok()?, b.checked_add(&xb).ok()?))
        }),
        Expr::Mul(xs) => xs.iter().try_fold((Rat::one(), Rat::zero()), |(a, b), x| {
            let (xa, xb) = as_pi_linear(x)?;
            if !b.is_zero() && !xb.is_zero() {
                return None;
            }
            let c0 = a.checked_mul(&xa).ok()?;
            let c1 = a
                .checked_mul(&xb)
                .ok()?
                .checked_add(&b.checked_mul(&xa).ok()?)
                .ok()?;
            Some((c0, c1))
        }),
        _ => Some((exact_eval::constant_rational(expr)?, Rat::zero())),
    }
}

/// Returns `p` such that `expr` is periodic in `var` with period `p * pi`.
pub(crate) fn trig_period_pi(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    expr.free_symbols().contains(var).then_some(())?;
    match expr {
        Expr::Func(k, a) if a.len() == 1 && is_circ(*k) => {
            let slope = trig_eq_verify_poles::linear_pi_arg(&a[0], var)
                .map(|(s, _)| s)
                .or_else(|| {
                    UniPoly::from_expr(&a[0], var)
                        .ok()?
                        .filter(|p| p.degree() == Some(1))
                        .map(|p| p.coeff(1))
                })?;
            let unit = if matches!(k, FuncKind::Tan | FuncKind::Cot) {
                1
            } else {
                2
            };
            let base = Rat::from_i64(unit);
            (!slope.is_zero())
                .then(|| base.checked_div(&slope.abs()).ok())
                .flatten()
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => fold_periods(xs.iter(), var),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => fold_periods([a.as_ref(), b.as_ref()], var),
        _ => None,
    }
}

/// Folds the common `pi`-period LCM across all expressions mentioning `var`.
pub(crate) fn fold_periods<'a>(
    items: impl IntoIterator<Item = &'a Expr>,
    var: &SymbolId,
) -> Option<Rat> {
    items
        .into_iter()
        .filter(|e| e.free_symbols().contains(var))
        .try_fold(None, |acc, e| {
            let p = trig_period_pi(e, var)?;
            Some(Some(match acc {
                None => p,
                Some(prev) => rat_lcm(&prev, &p)?,
            }))
        })?
}

/// Exact least common multiple of two positive rationals.
pub(super) fn rat_lcm(a: &Rat, b: &Rat) -> Option<Rat> {
    let (na, da, nb, db) = (a.numer().abs(), a.denom(), b.numer().abs(), b.denom());
    let num = na
        .checked_div_euclid(&na.gcd(&nb))
        .ok()?
        .checked_mul(&nb)
        .ok()?;
    Rat::new(num, da.gcd(&db)).ok()
}

/// True when `a - b` is an integer multiple of `period_pi * pi`.
pub(crate) fn congruent_mod(a: &Expr, b: &Expr, period_pi: &Rat) -> bool {
    if let (Some((a0, a1)), Some((b0, b1))) = (as_pi_linear(a), as_pi_linear(b)) {
        return a0 == b0
            && a1
                .checked_sub(&b1)
                .ok()
                .and_then(|d| d.checked_div(period_pi).ok())
                .is_some_and(|q| q.is_integer());
    }
    let pe = pi_mul(period_pi.clone());
    const_eq(a, b) || (-4..=4).any(|k| const_eq(a, &shift_raw(b, &pe, k)))
}

/// Pure TCB constant simplifier (special angles, `2*pi`/`pi` shift reduction, `abs`, `sec`/`csc`).
pub(crate) fn simplify_const(expr: &Expr, d: usize) -> Expr {
    if d > 24 {
        return expr.clone();
    }
    match expr {
        Expr::Add(xs) => {
            let mut flat = Vec::new();
            for x in xs {
                match simplify_const(x, d + 1) {
                    Expr::Add(ys) => flat.extend(ys),
                    other => flat.push(other),
                }
            }
            Expr::add(flat)
        }
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| simplify_const(x, d + 1)).collect()),
        Expr::Pow(b, e) => Expr::pow(simplify_const(b, d + 1), simplify_const(e, d + 1)),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            let x = simplify_const(&a[0], d + 1);
            match rat_interval::rat_interval(&x, 0) {
                Some((lo, _)) if !lo.is_negative() => x,
                Some((_, hi)) if hi.is_negative() => Expr::mul(vec![Expr::int(-1), x]),
                _ => Expr::func(FuncKind::Abs, vec![x]),
            }
        }
        Expr::Func(k, args) => simplify_func(*k, args, d + 1),
        other => other.clone(),
    }
}

fn simplify_func(k: FuncKind, args: &[Expr], d: usize) -> Expr {
    let sa: Vec<Expr> = args.iter().map(|x| simplify_const(x, d)).collect();
    let [a] = sa.as_slice() else {
        return Expr::func(k, sa);
    };
    let arg = if is_circ(k) {
        reduce_trig_arg(
            a,
            if matches!(k, FuncKind::Tan | FuncKind::Cot) {
                1
            } else {
                2
            },
        )
    } else {
        a.clone()
    };
    if let Some(v) = trig_equiv_angles::special_value(k, &arg) {
        return v;
    }
    match k {
        FuncKind::Sec => Expr::pow(
            trig_equiv_angles::special_value(FuncKind::Cos, &arg)
                .unwrap_or_else(|| Expr::func(FuncKind::Cos, vec![arg])),
            Expr::int(-1),
        ),
        FuncKind::Csc => Expr::pow(
            trig_equiv_angles::special_value(FuncKind::Sin, &arg)
                .unwrap_or_else(|| Expr::func(FuncKind::Sin, vec![arg])),
            Expr::int(-1),
        ),
        FuncKind::Tan | FuncKind::Cot => {
            if let (Some(s), Some(c)) = (
                trig_equiv_angles::special_value(FuncKind::Sin, &arg),
                trig_equiv_angles::special_value(FuncKind::Cos, &arg),
            ) {
                let (n, den) = if k == FuncKind::Tan { (s, c) } else { (c, s) };
                Expr::mul(vec![n, Expr::pow(den, Expr::int(-1))])
            } else {
                Expr::func(k, vec![arg])
            }
        }
        _ => Expr::func(k, vec![arg]),
    }
}

fn reduce_trig_arg(expr: &Expr, mod_pi: i64) -> Expr {
    let terms: &[Expr] = match expr {
        Expr::Add(xs) => xs,
        _ => core::slice::from_ref(expr),
    };
    let (mut pi_sum, mut rest) = (Rat::zero(), Vec::new());
    for t in terms {
        if let Some(p) = pi_only(t)
            && let Ok(sum) = pi_sum.checked_add(&p)
        {
            pi_sum = sum;
        } else {
            rest.push(t.clone());
        }
    }
    let Some(rem) = pi_sum
        .denom()
        .checked_mul(&Int::from_i64(mod_pi))
        .ok()
        .and_then(|per| pi_sum.numer().checked_rem_euclid(&per).ok())
        .and_then(|r| Rat::new(r, pi_sum.denom()).ok())
    else {
        return expr.clone();
    };
    if !rem.is_zero() {
        rest.push(pi_mul(rem));
    }
    match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    }
}

pub(super) fn const_rat_interval(e: &Expr) -> Option<(Rat, Rat)> {
    rat_interval::rat_interval(&simplify_const(e, 0), 0)
}

fn interval_sign((lo, hi): (Rat, Rat)) -> Option<Ordering> {
    if lo.is_positive() {
        Some(Ordering::Greater)
    } else if hi.is_negative() {
        Some(Ordering::Less)
    } else {
        None
    }
}

/// Builds `b + p * k` while flattening nested `Mul` in `p`.
pub(crate) fn shift_raw(b: &Expr, p: &Expr, k: i64) -> Expr {
    if k == 0 {
        return b.clone();
    }
    let term = match p {
        Expr::Mul(xs) => {
            let mut flat = xs.clone();
            flat.push(Expr::int(k));
            Expr::mul(flat)
        }
        _ => Expr::mul(vec![p.clone(), Expr::int(k)]),
    };
    Expr::add(vec![b.clone(), term])
}

/// Builds `r * pi` cleanly.
pub(crate) fn pi_mul(r: Rat) -> Expr {
    Expr::mul(vec![Expr::Rat(r), Expr::Const(MathConst::Pi)])
}

pub(super) fn pi_only(e: &Expr) -> Option<Rat> {
    as_pi_linear(e).and_then(|(a, b)| a.is_zero().then_some(b))
}

fn is_circ(k: FuncKind) -> bool {
    matches!(
        k,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    )
}

pub(super) fn push_unique(out: &mut Vec<Expr>, item: Expr) {
    if !out.iter().any(|p| const_eq(p, &item)) {
        out.push(item);
    }
}
