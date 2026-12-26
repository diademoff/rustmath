//! Shared TCB helpers for v4.3.0 extended trigonometric equation verification:
//! exact `pi`-multiple parsing, bounded sum expansion, `PiFamily` residue
//! comparison, special-angle table, and mixed periodic-family matching.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, MathConst, PeriodicFamily, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use crate::verify::{exact_eval, trig_equiv, trig_equiv_angles};

const MAX_EXPAND_TERMS: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct PiFamily {
    pub(super) base: Rat,
    pub(super) period: Rat,
}

pub(super) fn z_surd() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

pub(super) fn one_surd() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

pub(super) fn surd_abs(v: &QuadSurd) -> Option<QuadSurd> {
    if v.sign_real().ok()? == Ordering::Less {
        z_surd().checked_sub(v).ok()
    } else {
        Some(v.clone())
    }
}

pub(super) fn within_unit(v: &QuadSurd) -> bool {
    let one = one_surd();
    let ok = |x: Option<Ordering>| matches!(x, Some(Ordering::Greater | Ordering::Equal));
    ok(one.checked_sub(v).ok().and_then(|d| d.sign_real().ok()))
        && ok(one.checked_add(v).ok().and_then(|d| d.sign_real().ok()))
}

pub(super) fn rat_to_ast(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_to_ast(r), Expr::constant(MathConst::Pi)])
    }
}

pub(super) fn diff_expr(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}

pub(super) fn flatten_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other.clone()),
    }
}

/// Distributes products over sums up to `MAX_EXPAND_TERMS` additive terms.
pub(super) fn tcb_expand_sum(expr: &Expr, depth: usize) -> Option<Vec<Expr>> {
    if depth > 20 {
        return None;
    }
    match expr {
        Expr::Add(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(tcb_expand_sum(x, depth + 1)?);
                if out.len() > MAX_EXPAND_TERMS {
                    return None;
                }
            }
            Some(out)
        }
        Expr::Mul(xs) => expand_mul_terms(xs, depth + 1),
        Expr::Pow(b, e)
            if matches!(b.as_ref(), Expr::Add(_))
                && exact_eval::constant_rational(e) == Some(Rat::from_i64(2)) =>
        {
            tcb_expand_sum(&Expr::mul(vec![(**b).clone(), (**b).clone()]), depth + 1)
        }
        other => Some(vec![other.clone()]),
    }
}

fn expand_mul_terms(xs: &[Expr], depth: usize) -> Option<Vec<Expr>> {
    let mut acc = vec![Expr::int(1)];
    for x in xs {
        let parts = tcb_expand_sum(x, depth)?;
        let mut next = Vec::new();
        for a in &acc {
            for b in &parts {
                let prod = if *a == Expr::int(1) {
                    b.clone()
                } else if *b == Expr::int(1) {
                    a.clone()
                } else {
                    Expr::mul(vec![a.clone(), b.clone()])
                };
                next.push(prod);
                if next.len() > MAX_EXPAND_TERMS {
                    return None;
                }
            }
        }
        acc = next;
    }
    Some(acc)
}

/// Parses an uncanonicalized rational multiple of `pi` (flattening nested `Mul`/`Add`).
pub(super) fn tcb_pi_multiple(expr: &Expr) -> Option<Rat> {
    if let Some(r) = trig_equiv_angles::pi_multiple(expr) {
        return Some(r);
    }
    let terms = tcb_expand_sum(expr, 0)?;
    let mut total = Rat::zero();
    for term in terms {
        if exact_eval::constant_rational(&term).is_some_and(|r| r.is_zero()) {
            continue;
        }
        let mut fs = Vec::new();
        flatten_mul(&term, &mut fs);
        let (mut c, mut seen_pi) = (Rat::one(), false);
        for f in fs {
            if matches!(f, Expr::Const(MathConst::Pi)) && !seen_pi {
                seen_pi = true;
            } else {
                c = c.checked_mul(&exact_eval::constant_rational(&f)?).ok()?;
            }
        }
        if !seen_pi {
            return None;
        }
        total = total.checked_add(&c).ok()?;
    }
    Some(total)
}

/// Folds constant special-angle trig calls inside `expr` using TCB tables only.
pub(super) fn tcb_fold_const_trig(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a)
            if a.len() == 1 && a[0].free_symbols().is_empty() =>
        {
            let ang = tcb_pi_multiple(&a[0]).map_or_else(|| a[0].clone(), |r| pi_expr(&r));
            trig_equiv_angles::special_value(*k, &ang).unwrap_or_else(|| expr.clone())
        }
        Expr::Func(k @ (FuncKind::Tan | FuncKind::Cot), a)
            if a.len() == 1 && a[0].free_symbols().is_empty() =>
        {
            let ang = tcb_pi_multiple(&a[0]).map_or_else(|| a[0].clone(), |r| pi_expr(&r));
            if let (Some(s), Some(c)) = (
                trig_equiv_angles::special_value(FuncKind::Sin, &ang),
                trig_equiv_angles::special_value(FuncKind::Cos, &ang),
            ) {
                let (num, den) = if *k == FuncKind::Tan { (s, c) } else { (c, s) };
                if exact_eval::constant_expr_value(&den).is_some_and(|v| !v.is_zero()) {
                    return Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]);
                }
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(tcb_fold_const_trig).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(tcb_fold_const_trig).collect()),
        Expr::Pow(b, e) => Expr::pow(tcb_fold_const_trig(b), tcb_fold_const_trig(e)),
        Expr::Func(k, a) => Expr::func(*k, a.iter().map(tcb_fold_const_trig).collect()),
        _ => expr.clone(),
    }
}

pub(super) fn tcb_const_surd(expr: &Expr) -> Option<QuadSurd> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    exact_eval::constant_expr_value(&tcb_fold_const_trig(expr))
}

/// Parses `k * var + b_pi * pi` independently without canonicalizing.
pub(super) fn tcb_linear_pi_arg(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let terms = tcb_expand_sum(&tcb_fold_const_trig(expr), 0)?;
    let (mut k, mut b_pi) = (Rat::zero(), Rat::zero());
    for term in terms {
        if term.free_symbols().is_empty() {
            b_pi = b_pi.checked_add(&tcb_pi_multiple(&term)?).ok()?;
            continue;
        }
        let mut fs = Vec::new();
        flatten_mul(&term, &mut fs);
        let (mut c, mut seen_var) = (Rat::one(), false);
        for f in fs {
            if matches!(&f, Expr::Symbol(s) if s == var) && !seen_var {
                seen_var = true;
            } else {
                c = c.checked_mul(&exact_eval::constant_rational(&f)?).ok()?;
            }
        }
        if !seen_var {
            return None;
        }
        k = k.checked_add(&c).ok()?;
    }
    (!k.is_zero()).then_some((k, b_pi))
}

pub(super) fn norm_pi_family(base: &Rat, period: &Rat) -> Option<PiFamily> {
    if !period.is_positive() {
        return None;
    }
    let ratio = base.checked_div(period).ok()?;
    let rem = ratio.numer().checked_rem_euclid(&ratio.denom()).ok()?;
    let reduced = Rat::new(rem, ratio.denom())
        .ok()?
        .checked_mul(period)
        .ok()?;
    Some(PiFamily {
        base: reduced,
        period: period.clone(),
    })
}

fn ext_gcd(a: i128, b: i128) -> (i128, i128, i128) {
    if b == 0 {
        return (a.abs(), if a < 0 { -1 } else { 1 }, 0);
    }
    let (g, x1, y1) = ext_gcd(b, a.rem_euclid(b));
    (g, y1, x1 - a.div_euclid(b) * y1)
}

pub(super) fn intersect_pi(f1: &PiFamily, f2: &PiFamily) -> Option<PiFamily> {
    let mut denom: i128 = 1;
    for r in [&f1.base, &f1.period, &f2.base, &f2.period] {
        let d = i128::from(r.denom().to_i64()?);
        denom = (denom / ext_gcd(denom, d).0)
            .checked_mul(d)
            .filter(|&v| v <= 1_000_000_000)?;
    }
    let sc = |r: &Rat| {
        i128::from(r.numer().to_i64()?).checked_mul(denom / i128::from(r.denom().to_i64()?))
    };
    let (b1, p1, b2, p2) = (
        sc(&f1.base)?,
        sc(&f1.period)?,
        sc(&f2.base)?,
        sc(&f2.period)?,
    );
    let (g, s, _) = ext_gcd(p1, p2);
    let diff = b2.checked_sub(b1)?;
    if diff % g != 0 {
        return None;
    }
    let lcm = (p1 / g)
        .checked_mul(p2)
        .filter(|&v| v <= 1_000_000_000_000)?;
    let step = (diff / g).rem_euclid(p2 / g).checked_mul(s)?;
    let b = b1.checked_add(p1.checked_mul(step)?)?.rem_euclid(lcm);
    let di = Int::from_i64(i64::try_from(denom).ok()?);
    let br = Rat::new(Int::from_i64(i64::try_from(b).ok()?), di.clone()).ok()?;
    let pr = Rat::new(Int::from_i64(i64::try_from(lcm).ok()?), di).ok()?;
    norm_pi_family(&br, &pr)
}

pub(super) fn intersect_lists(a: &[PiFamily], b: &[PiFamily]) -> Vec<PiFamily> {
    let mut out = Vec::new();
    for fa in a {
        for fb in b {
            if let Some(f) = intersect_pi(fa, fb)
                && !out.contains(&f)
            {
                out.push(f);
            }
        }
    }
    out.sort();
    out
}

pub(super) fn zero_extremum(kind: FuncKind, arg: &Expr, var: &SymbolId) -> Option<Vec<PiFamily>> {
    let (k, shift) = tcb_linear_pi_arg(arg, var)?;
    let ub = if kind == FuncKind::Sin {
        Rat::zero()
    } else {
        Rat::new(Int::one(), Int::from_i64(2)).ok()?
    };
    let base = ub.checked_sub(&shift).ok()?.checked_div(&k).ok()?;
    let period = Rat::one().checked_div(&k.abs()).ok()?;
    Some(vec![norm_pi_family(&base, &period)?])
}

/// Checks exact set equality of two rational-`pi` periodic-family lists modulo `lcm(periods)`.
pub(super) fn pi_families_match(expected: &[PiFamily], claimed: &[PiFamily]) -> Option<bool> {
    if expected.is_empty() && claimed.is_empty() {
        return Some(true);
    }
    if expected.is_empty() || claimed.is_empty() {
        return Some(false);
    }
    let mut lcm = Rat::one();
    let mut first = true;
    for f in expected.iter().chain(claimed.iter()) {
        if !f.period.is_positive() {
            return None;
        }
        lcm = if first {
            first = false;
            f.period.clone()
        } else {
            rat_lcm(&lcm, &f.period)?
        };
    }
    let expand = |list: &[PiFamily]| -> Option<BTreeSet<Rat>> {
        let mut pts = BTreeSet::new();
        for f in list {
            let count_r = lcm.checked_div(&f.period).ok()?;
            let count = count_r
                .is_integer()
                .then(|| count_r.numer().to_i64())
                .flatten()
                .filter(|&n| (1..=256).contains(&n))?;
            for j in 0..count {
                let step = f.period.checked_mul(&Rat::from_i64(j)).ok()?;
                pts.insert(norm_pi_family(&f.base.checked_add(&step).ok()?, &lcm)?.base);
            }
        }
        Some(pts)
    };
    Some(expand(expected)? == expand(claimed)?)
}

fn rat_lcm(a: &Rat, b: &Rat) -> Option<Rat> {
    let (na, da) = (
        i128::from(a.numer().to_i64()?),
        i128::from(a.denom().to_i64()?),
    );
    let (nb, db) = (
        i128::from(b.numer().to_i64()?),
        i128::from(b.denom().to_i64()?),
    );
    let n_lcm = (na.abs() / ext_gcd(na, nb).0).checked_mul(nb.abs())?;
    let d_gcd = ext_gcd(da, db).0;
    Rat::new(
        Int::from_i64(i64::try_from(n_lcm).ok()?),
        Int::from_i64(i64::try_from(d_gcd).ok()?),
    )
    .ok()
}

/// Matches mixed rational-`pi` and symbolic inverse-trig periodic branches exactly.
pub(super) fn general_families_match(expected: &[(Expr, Rat)], claimed: &[PeriodicFamily]) -> bool {
    let Some((pi_exp, sym_exp)) = partition_expected(expected) else {
        return false;
    };
    let Some((pi_clm, sym_clm)) = partition_claimed(claimed) else {
        return false;
    };
    if pi_families_match(&pi_exp, &pi_clm) != Some(true) || sym_exp.len() != sym_clm.len() {
        return false;
    }
    let mut used = vec![false; sym_clm.len()];
    for (eb, ep) in &sym_exp {
        let hit = sym_clm.iter().enumerate().find_map(|(i, (cb, cp))| {
            if used[i] || *cp != *ep {
                return None;
            }
            let pe = pi_expr(cp);
            (-2..=2i64)
                .any(|n| {
                    let sh = if n == 0 {
                        cb.clone()
                    } else {
                        Expr::add(vec![cb.clone(), Expr::mul(vec![Expr::int(n), pe.clone()])])
                    };
                    trig_equiv::equivalent(eb, &sh)
                })
                .then_some(i)
        });
        let Some(idx) = hit else {
            return false;
        };
        used[idx] = true;
    }
    true
}

type FamilyPartition = (Vec<PiFamily>, Vec<(Expr, Rat)>);

fn partition_expected(expected: &[(Expr, Rat)]) -> Option<FamilyPartition> {
    let (mut pi_v, mut sym_v) = (Vec::new(), Vec::new());
    for (eb, ep) in expected {
        if let Some(br) = tcb_pi_multiple(eb) {
            pi_v.push(norm_pi_family(&br, ep)?);
        } else {
            sym_v.push((eb.clone(), ep.clone()));
        }
    }
    Some((pi_v, sym_v))
}

fn partition_claimed(claimed: &[PeriodicFamily]) -> Option<FamilyPartition> {
    let (mut pi_v, mut sym_v) = (Vec::new(), Vec::new());
    for cf in claimed {
        let cp = tcb_pi_multiple(&cf.period)?;
        if !cp.is_positive() {
            return None;
        }
        if let Some(br) = tcb_pi_multiple(&cf.base) {
            pi_v.push(norm_pi_family(&br, &cp)?);
        } else {
            sym_v.push((cf.base.clone(), cp));
        }
    }
    Some((pi_v, sym_v))
}

pub(super) fn lin_radius(a: &QuadSurd, b: &QuadSurd) -> Option<QuadSurd> {
    if b.is_zero() {
        return surd_abs(a);
    }
    if a.is_zero() {
        return surd_abs(b);
    }
    let r2 = a
        .checked_mul(a)
        .ok()?
        .checked_add(&b.checked_mul(b).ok()?)
        .ok()?;
    r2.b()
        .is_zero()
        .then(|| QuadSurd::from_sqrt_rat(r2.a()).ok())?
}

pub(super) fn trig_call(e: &Expr) -> Option<(FuncKind, Expr)> {
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = e else {
        return None;
    };
    (a.len() == 1).then(|| (*k, a[0].clone()))
}

pub(super) fn even_trig_pow(e: &Expr) -> Option<(FuncKind, Expr)> {
    let Expr::Pow(base, exp) = e else {
        return None;
    };
    let n = exact_eval::constant_rational(exp)?;
    let v = n.is_integer().then(|| n.numer().to_i64()).flatten()?;
    (v >= 2 && v % 2 == 0).then(|| trig_call(base))?
}
