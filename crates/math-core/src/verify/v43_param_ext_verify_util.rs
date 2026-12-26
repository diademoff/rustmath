//! Independent verification utilities for `v43_param_ext_verify`: exact arithmetic,
//! root certification, Sturm root-set equality, and rational cell probing.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::{compare_surds, roots_of, sorted_critical};
use super::super::sturm::{real_root_count, square_free_part};

#[derive(Clone, Debug)]
pub(super) enum VBound {
    NegInf,
    PosInf,
    Finite { val: QuadSurd, incl: bool },
}

#[derive(Clone, Debug)]
pub(super) struct VIv {
    pub(super) lo: VBound,
    pub(super) hi: VBound,
}

#[derive(Clone, Debug)]
pub(super) enum VClaimed {
    Empty,
    Points(Vec<QuadSurd>),
    Intervals(Vec<VIv>),
}

/// Decoded 1D parameter region from `Domain::constraints`.
#[derive(Clone, Debug)]
pub(super) struct VParamConstraints {
    pub(super) poly_guards: Vec<(RelOp, UniPoly)>,
    pub(super) eq_pt: Option<Rat>,
}

pub(super) fn v_rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn v_as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(xs) if !xs.is_empty() => {
            let mut acc = Rat::one();
            for x in xs {
                acc = acc.checked_mul(&v_as_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let k = v_as_i64(e)?;
            v_as_rat(b)?.checked_pow(i32::try_from(k).ok()?).ok()
        }
        Expr::Add(xs) if !xs.is_empty() => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&v_as_rat(x)?).ok()?;
            }
            Some(acc)
        }
        _ => None,
    }
}

pub(super) fn v_as_i64(expr: &Expr) -> Option<i64> {
    let r = v_as_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64()).flatten()
}

pub(super) fn v_diff_expr(lhs: &Expr, rhs: &Expr) -> Expr {
    Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ])
}

pub(super) fn v_flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn v_rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

pub(super) fn v_func_args<'a>(expr: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == tag && args.len() == arity => Some(args.as_slice()),
        _ => None,
    }
}

pub(super) fn v_collect_syms(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for x in xs {
                v_collect_syms(x, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            v_collect_syms(a, out);
            v_collect_syms(b, out);
        }
        Expr::FuncCall { args, .. } => {
            for a in args {
                v_collect_syms(a, out);
            }
        }
        _ => {}
    }
}

pub(super) fn v_subst(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    v_subst_depth(expr, var, val, 0)
}

fn v_subst_depth(expr: &Expr, var: &SymbolId, val: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    let sub_vec = |xs: &[Expr]| {
        xs.iter()
            .map(|x| v_subst_depth(x, var, val, next))
            .collect()
    };
    match expr {
        Expr::Symbol(s) if s == var => val.clone(),
        Expr::Add(xs) => Expr::add(sub_vec(xs)),
        Expr::Mul(xs) => Expr::mul(sub_vec(xs)),
        Expr::Pow(b, e) => Expr::pow(
            v_subst_depth(b, var, val, next),
            v_subst_depth(e, var, val, next),
        ),
        Expr::Func(k, xs) => Expr::func(*k, sub_vec(xs)),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            v_subst_depth(l, var, val, next),
            v_subst_depth(r, var, val, next),
        ),
        Expr::System(xs) => Expr::system(sub_vec(xs)),
        Expr::FuncCall { name, order, args } => {
            Expr::func_call(name.clone(), *order, sub_vec(args))
        }
        _ => expr.clone(),
    }
}

pub(super) fn v_mp_to_uni(mp: &MultiPoly, var: &SymbolId) -> Option<UniPoly> {
    if mp.is_zero() {
        return Some(UniPoly::zero());
    }
    UniPoly::from_expr(&mp.to_expr(), var).ok()?
}

pub(super) fn v_certified_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let expected = real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let raw = roots_of(poly)?;
    let sorted = sorted_critical(raw)?;
    (sorted.len() == expected).then_some(sorted)
}

/// Extracts all rational roots (and quadratic roots if remaining degree <= 2),
/// even when higher-degree irreducible factors remain.
pub(super) fn v_extract_known_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    if let Some(all) = v_certified_roots(poly) {
        return Some(all);
    }
    let mut rem = poly.monic().ok()?;
    let mut out = Vec::new();
    for _ in 0..12 {
        if rem.degree().is_none_or(|d| d == 0) {
            break;
        }
        let Some(r) = v_find_one_rat_root(&rem) else {
            break;
        };
        out.push(QuadSurd::from_rat(&r));
        let lin = UniPoly::from_coeffs(vec![r.neg_val(), Rat::one()]).ok()?;
        while rem.degree().is_some_and(|d| d >= 1) && rem.eval_rat(&r).ok()?.is_zero() {
            rem = rem.checked_div_rem(&lin).ok()?.0;
        }
    }
    if rem.degree().is_some_and(|d| d <= 2)
        && let Some(rest) = v_certified_roots(&rem)
    {
        out.extend(rest);
    }
    sorted_critical(out)
}

fn v_find_one_rat_root(p: &UniPoly) -> Option<Rat> {
    let (_, ints) = p.primitive_int_coeffs().ok()?;
    let c0 = ints.first()?.abs().to_i64()?;
    let cn = ints.last()?.abs().to_i64()?;
    if c0 == 0 {
        return Some(Rat::zero());
    }
    let num_divs = v_small_divisors(c0)?;
    let den_divs = v_small_divisors(cn)?;
    for &n in &num_divs {
        for &d in &den_divs {
            for sign in [1_i64, -1] {
                let cand = Rat::new(Int::from_i64(sign * n), Int::from_i64(d)).ok()?;
                if p.eval_rat(&cand).ok()?.is_zero() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn v_small_divisors(n: i64) -> Option<Vec<i64>> {
    if n <= 0 || n > 100_000 {
        return None;
    }
    let mut out = Vec::new();
    let mut d = 1_i64;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            if d * d != n {
                out.push(n / d);
            }
            if out.len() > 64 {
                return None;
            }
        }
        d += 1;
    }
    Some(out)
}

pub(super) fn v_exact_poly_sqrt(p: &UniPoly) -> Option<UniPoly> {
    if p.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = p.degree()?;
    if deg % 2 != 0 || deg > 6 {
        return None;
    }
    let half = deg / 2;
    let lead_sq = p.coeff(deg).checked_exact_sqrt().ok()??;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lead_sq.clone();
    let two_lead = lead_sq.checked_mul(&Rat::from_i64(2)).ok()?;
    for k in (0..half).rev() {
        let mut rem = p.coeff(k + half);
        for j in (k + 1)..half {
            let prod = q[j].checked_mul(&q[k + half - j]).ok()?;
            rem = rem.checked_sub(&prod).ok()?;
        }
        q[k] = rem.checked_div(&two_lead).ok()?;
    }
    let cand = UniPoly::from_coeffs(q).ok()?;
    (cand.checked_mul(&cand).ok()? == *p).then_some(cand)
}

/// Checks via exact square-free GCD + Sturm that `p` and `q` have identical real root sets.
pub(super) fn v_polys_same_real_roots(p: &UniPoly, q: &UniPoly) -> Option<bool> {
    if p.is_zero() || q.is_zero() {
        return Some(p.is_zero() && q.is_zero());
    }
    let rp = square_free_part(p).ok()?;
    let rq = square_free_part(q).ok()?;
    let g = rp.checked_gcd(&rq).ok()?;
    let dp = rp.checked_div_rem(&g).ok()?.0;
    let dq = rq.checked_div_rem(&g).ok()?.0;
    Some(real_root_count(&dp).ok()? == 0 && real_root_count(&dq).ok()? == 0)
}

/// Generates pure-rational open-cell witness probes for sorted critical surds.
pub(super) fn v_rat_cell_samples(crit: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if crit.is_empty() {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    }
    let mut out = Vec::with_capacity(crit.len() + 1);
    let left_fl = v_floor_int(&crit[0])?;
    out.push(QuadSurd::from_rat(&Rat::from_int(
        left_fl.checked_sub(&Int::one()).ok()?,
    )));
    for pair in crit.windows(2) {
        out.push(v_between_rat(&pair[0], &pair[1])?);
    }
    let right_fl = v_floor_int(crit.last()?)?;
    out.push(QuadSurd::from_rat(&Rat::from_int(
        right_fl.checked_add(&Int::from_i64(2)).ok()?,
    )));
    Some(out)
}

pub(super) fn v_between_rat(lo: &QuadSurd, hi: &QuadSurd) -> Option<QuadSurd> {
    if lo.b().is_zero() && hi.b().is_zero() {
        let mid = lo
            .a()
            .checked_add(hi.a())
            .ok()?
            .checked_div(&Rat::from_i64(2))
            .ok()?;
        return Some(QuadSurd::from_rat(&mid));
    }
    let mut a = Rat::from_int(v_floor_int(lo)?);
    let mut b = Rat::from_int(v_floor_int(hi)?.checked_add(&Int::one()).ok()?);
    let two = Rat::from_i64(2);
    for _ in 0..80 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let cand = QuadSurd::from_rat(&mid);
        match (compare_surds(&cand, lo)?, compare_surds(&cand, hi)?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

pub(super) fn v_floor_i64(v: &QuadSurd) -> Option<i64> {
    v_floor_int(v)?.to_i64()
}

fn v_floor_int(v: &QuadSurd) -> Option<Int> {
    let base = v.a().numer().checked_div_euclid(&v.a().denom()).ok()?;
    if v.b().is_zero() {
        return Some(base);
    }
    let two = Int::from_i64(2);
    let (mut lo, mut hi) = (
        base.checked_sub(&Int::one()).ok()?,
        base.checked_add(&Int::one()).ok()?,
    );
    let mut step = Int::one();
    for _ in 0..48 {
        if compare_surds(&QuadSurd::from_rat(&Rat::from_int(lo.clone())), v)? != Ordering::Greater {
            break;
        }
        lo = lo.checked_sub(&step).ok()?;
        step = step.checked_mul(&two).ok()?;
    }
    step = Int::one();
    for _ in 0..48 {
        if compare_surds(&QuadSurd::from_rat(&Rat::from_int(hi.clone())), v)? == Ordering::Greater {
            break;
        }
        hi = hi.checked_add(&step).ok()?;
        step = step.checked_mul(&two).ok()?;
    }
    while lo.checked_add(&Int::one()).ok()? < hi {
        let mid = lo.checked_add(&hi).ok()?.checked_div_euclid(&two).ok()?;
        if compare_surds(&QuadSurd::from_rat(&Rat::from_int(mid.clone())), v)? != Ordering::Greater
        {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}
