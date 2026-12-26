//! Independent TCB verification for outer-nested trig, outer-nested inverse-trig,
//! and complementary inverse-trig polynomial equations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, PeriodicFamily, Root, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use crate::verify::{eval, interval_scan, trig_equiv};

use super::common::{
    diff_expr, flatten_mul, general_families_match, one_surd, rat_to_ast, tcb_const_surd,
    tcb_expand_sum, tcb_fold_const_trig, tcb_linear_pi_arg, tcb_pi_multiple, within_unit,
};
use super::{shift_tcb_branch, tcb_solve_trig_val};

#[path = "trig_v43_eq_ext_verify_inv2.rs"]
mod inv2;

const PI_LO_NUM: i64 = 314_159;
const PI_HI_NUM: i64 = 314_160;
const PI_DEN: i64 = 100_000;

struct OuterNested {
    outer: FuncKind,
    inner: FuncKind,
    is_inv: bool,
    k: QuadSurd,
    k_pi: bool,
    shift_pi: Rat,
    arg: Expr,
    target: QuadSurd,
}

/// Proves `NoSolution` for outer-nested trig/inv, complementary inv, or two-term inv.
pub(super) fn verify_inv_or_nested_no_sol(left: &Expr, right: &Expr, var: &SymbolId) -> bool {
    expected_nested_trig(left, right, var).is_some_and(|v| v.is_empty())
        || expected_outer_inv_roots(left, right, var).is_some_and(|v| v.is_empty())
        || expected_complementary_roots(left, right, var).is_some_and(|v| v.is_empty())
        || inv2::expected_two_term_roots(left, right, var).is_some_and(|v| v.is_empty())
}

/// Proves `PeriodicSet` for `outer(k * inner(u) + shift) = c` (`inner in {Sin, Cos}`).
pub(super) fn verify_nested_trig_periodic(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[PeriodicFamily],
) -> bool {
    let Some(expected) = expected_nested_trig(left, right, var) else {
        return false;
    };
    !expected.is_empty() && general_families_match(&expected, claimed)
}

/// Proves `RootSet` for all three inverse-trig routes via exact 1-to-1 bijection.
pub(super) fn verify_inv_roots(left: &Expr, right: &Expr, var: &SymbolId, roots: &[Root]) -> bool {
    let Some(expected) = expected_outer_inv_roots(left, right, var)
        .or_else(|| expected_complementary_roots(left, right, var))
        .or_else(|| inv2::expected_two_term_roots(left, right, var))
    else {
        return false;
    };
    roots_match_bijection(&expected, roots)
}

fn roots_match_bijection(expected: &[Expr], claimed: &[Root]) -> bool {
    if expected.len() != claimed.len() {
        return false;
    }
    let eq = |a: &Expr, b: &Expr| {
        trig_equiv::equivalent(a, b)
            || eval::eval_diff_is_zero(a, b)
            || crate::verify::trans_const_eq_holds(a, b)
    };
    let mut used = vec![false; claimed.len()];
    for exp in expected {
        let Some(idx) = claimed
            .iter()
            .enumerate()
            .find_map(|(i, r)| (!used[i] && eq(exp, &r.expr)).then_some(i))
        else {
            return false;
        };
        used[idx] = true;
    }
    true
}

// ---- Outer-nested trig & inverse-trig ----------------------------------

fn parse_outer_nested(call: &Expr, rhs: &Expr) -> Option<OuterNested> {
    let Expr::Func(outer @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) =
        call
    else {
        return None;
    };
    let [inner_arg] = a.as_slice() else {
        return None;
    };
    let target = tcb_const_surd(rhs)?;
    let (mut shift_pi, mut found) = (Rat::zero(), None);
    for term in tcb_expand_sum(&tcb_fold_const_trig(inner_arg), 0)? {
        if term.free_symbols().is_empty() {
            shift_pi = shift_pi.checked_add(&tcb_pi_multiple(&term)?).ok()?;
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some(parse_nested_term(&term)?);
    }
    let (inner, is_inv, k, k_pi, arg) = found?;
    (!k.is_zero()).then_some(OuterNested {
        outer: *outer,
        inner,
        is_inv,
        k,
        k_pi,
        shift_pi,
        arg,
        target,
    })
}

fn parse_nested_term(term: &Expr) -> Option<(FuncKind, bool, QuadSurd, bool, Expr)> {
    let mut items = Vec::new();
    flatten_mul(term, &mut items);
    let (mut coeff, mut k_pi, mut inner) = (one_surd(), false, None);
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !k_pi {
            k_pi = true;
        } else if let Some(s) = tcb_const_surd(&item) {
            coeff = coeff.checked_mul(&s).ok()?;
        } else if inner.is_none()
            && let Expr::Func(k, fa) = item
            && fa.len() == 1
        {
            let is_inv = matches!(
                k,
                FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot
            );
            if !is_inv && !matches!(k, FuncKind::Sin | FuncKind::Cos) {
                return None;
            }
            inner = Some((k, is_inv, fa[0].clone()));
        } else {
            return None;
        }
    }
    let (ik, is_inv, arg) = inner?;
    Some((ik, is_inv, coeff, k_pi, arg))
}

fn outer_pi_branches(outer: FuncKind, target: &QuadSurd) -> Option<Vec<(Rat, Rat)>> {
    let (eff_k, eff_v) = if outer == FuncKind::Cot {
        if target.is_zero() {
            return Some(vec![(
                Rat::new(Int::one(), Int::from_i64(2)).ok()?,
                Rat::one(),
            )]);
        }
        (FuncKind::Tan, one_surd().checked_div(target).ok()?)
    } else {
        (outer, target.clone())
    };
    let raw = tcb_solve_trig_val(eff_k, &eff_v)?;
    raw.iter()
        .map(|(b, p)| Some((tcb_pi_multiple(b)?, p.clone())))
        .collect()
}

fn expected_nested_trig(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<(Expr, Rat)>> {
    let s = parse_outer_nested(left, right).or_else(|| parse_outer_nested(right, left))?;
    if s.is_inv {
        return None;
    }
    let pi_br = outer_pi_branches(s.outer, &s.target)?;
    if pi_br.is_empty() {
        return Some(Vec::new());
    }
    let k2 = s.k.checked_mul(&s.k).ok()?;
    if s.shift_pi.abs() > Rat::from_i64(4)
        || k2.cmp_real(&QuadSurd::from_rat(&Rat::from_i64(100))).ok()? == Ordering::Greater
    {
        return None;
    }
    let (a, b_pi) = tcb_linear_pi_arg(&s.arg, var)?;
    let mut out = Vec::new();
    for (base, period) in pi_br {
        for m in -16..=16i64 {
            let shifted = period.checked_mul(&Rat::from_i64(m)).ok()?;
            let r = base
                .checked_add(&shifted)
                .ok()?
                .checked_sub(&s.shift_pi)
                .ok()?;
            let branches = if s.k_pi {
                let v = QuadSurd::from_rat(&r).checked_div(&s.k).ok()?;
                if !within_unit(&v) {
                    continue;
                }
                tcb_solve_trig_val(s.inner, &v)?
            } else {
                if !tcb_unit_pi_ratio(&r, &s.k)? {
                    continue;
                }
                let q = QuadSurd::from_rat(&r).checked_div(&s.k).ok()?;
                let val_e = Expr::mul(vec![q.to_expr(), Expr::constant(MathConst::Pi)]);
                general_inner_branches(s.inner, &val_e)
            };
            for (ub, up) in branches {
                out.push(shift_tcb_branch(&ub, &up, &a, &b_pi)?);
            }
        }
    }
    Some(out)
}

fn general_inner_branches(kind: FuncKind, val_e: &Expr) -> Vec<(Expr, Rat)> {
    let two = Rat::from_i64(2);
    if kind == FuncKind::Sin {
        let p = Expr::func(FuncKind::Asin, vec![val_e.clone()]);
        let mir = Expr::add(vec![
            Expr::constant(MathConst::Pi),
            Expr::mul(vec![Expr::int(-1), p.clone()]),
        ]);
        vec![(p, two.clone()), (mir, two)]
    } else {
        let p = Expr::func(FuncKind::Acos, vec![val_e.clone()]);
        vec![
            (p.clone(), two.clone()),
            (Expr::mul(vec![Expr::int(-1), p]), two),
        ]
    }
}

fn expected_outer_inv_roots(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let s = parse_outer_nested(left, right).or_else(|| parse_outer_nested(right, left))?;
    if !s.is_inv || s.k_pi {
        return None;
    }
    let pi_br = outer_pi_branches(s.outer, &s.target)?;
    if pi_br.is_empty() {
        return Some(Vec::new());
    }
    let k2 = s.k.checked_mul(&s.k).ok()?;
    if s.shift_pi.abs() > Rat::from_i64(6)
        || k2.cmp_real(&QuadSurd::from_rat(&Rat::from_i64(256))).ok()? == Ordering::Greater
    {
        return None;
    }
    let (a, b) = linear_rat_tcb(&s.arg, var)?;
    let (lo, hi, closed, fwd) = inv_range_tcb(s.inner)?;
    let mut thetas = Vec::new();
    for (base, period) in pi_br {
        for m in -24..=24i64 {
            let shifted = period.checked_mul(&Rat::from_i64(m)).ok()?;
            let num = base
                .checked_add(&shifted)
                .ok()?
                .checked_sub(&s.shift_pi)
                .ok()?;
            let th = QuadSurd::from_rat(&num).checked_div(&s.k).ok()?;
            if in_range_tcb(&th, &lo, &hi, closed)? && !thetas.contains(&th) {
                thetas.push(th);
            }
        }
    }
    thetas
        .iter()
        .map(|th| inv_root_tcb(fwd, th, &a, &b))
        .collect()
}

// ---- Complementary Inverse-Trig ----------------------------------------

fn expected_complementary_roots(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let diff = diff_expr(left, right);
    let pairs = [
        (FuncKind::Asin, FuncKind::Acos, FuncKind::Sin, true),
        (FuncKind::Atan, FuncKind::Acot, FuncKind::Tan, false),
    ];
    for (p1, p2, fwd, closed) in pairs {
        let Some(u) = first_inv_arg_tcb(&diff, p1, p2, var) else {
            continue;
        };
        let Some((a, b)) = linear_rat_tcb(&u, var) else {
            continue;
        };
        let Some(q1) = complementary_poly_tcb(&diff, p1, p2, &u) else {
            continue;
        };
        let (lo, hi, _, _) = inv_range_tcb(p1)?;
        let mut thetas = Vec::new();
        for r in interval_scan::roots_of(&q1)? {
            if in_range_tcb(&r, &lo, &hi, closed)? && !thetas.contains(&r) {
                thetas.push(r);
            }
        }
        return thetas
            .iter()
            .map(|th| inv_root_tcb(fwd, th, &a, &b))
            .collect();
    }
    None
}

fn complementary_poly_tcb(diff: &Expr, p1: FuncKind, p2: FuncKind, u: &Expr) -> Option<UniPoly> {
    let t_sym = SymbolId::new("__t_v_inv");
    let eval_at = |ps: i64| -> Option<UniPoly> {
        let r1 = Expr::mul(vec![Expr::int(ps), Expr::Symbol(t_sym.clone())]);
        let r2 = Expr::add(vec![
            Expr::rat(ps, 2),
            Expr::mul(vec![Expr::int(-1), r1.clone()]),
        ]);
        let sub = subst_inv_pair(diff, p1, p2, u, &r1, &r2, ps);
        UniPoly::from_expr(&sub, &t_sym).ok()?
    };
    let (p0, q1, q2, q3) = (eval_at(0)?, eval_at(1)?, eval_at(2)?, eval_at(3)?);
    let deg1 = q1
        .checked_scale(&Rat::from_i64(2))
        .ok()
        .is_some_and(|p| p == q2)
        && q1
            .checked_scale(&Rat::from_i64(3))
            .ok()
            .is_some_and(|p| p == q3);
    let deg2 = q1
        .checked_scale(&Rat::from_i64(4))
        .ok()
        .is_some_and(|p| p == q2)
        && q1
            .checked_scale(&Rat::from_i64(9))
            .ok()
            .is_some_and(|p| p == q3);
    (p0.is_zero() && (deg1 || deg2) && q1.degree().is_some_and(|d| (1..=2).contains(&d)))
        .then_some(q1)
}

fn subst_inv_pair(
    e: &Expr,
    p1: FuncKind,
    p2: FuncKind,
    u: &Expr,
    r1: &Expr,
    r2: &Expr,
    ps: i64,
) -> Expr {
    let rec = |x: &Expr| subst_inv_pair(x, p1, p2, u, r1, r2, ps);
    match e {
        Expr::Func(k, a) if *k == p1 && a.as_slice() == [u.clone()] => r1.clone(),
        Expr::Func(k, a) if *k == p2 && a.as_slice() == [u.clone()] => r2.clone(),
        Expr::Const(MathConst::Pi) => Expr::int(ps),
        Expr::Add(xs) => Expr::add(xs.iter().map(rec).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(rec).collect()),
        Expr::Pow(b, ex) => Expr::pow(rec(b), rec(ex)),
        Expr::Func(k, a) => Expr::func(*k, a.iter().map(rec).collect()),
        _ => e.clone(),
    }
}

fn tcb_unit_pi_ratio(r: &Rat, k: &QuadSurd) -> Option<bool> {
    let k2 = k.checked_mul(k).ok()?;
    if !k2.b().is_zero() || k2.a().is_zero() {
        return None;
    }
    let q = r.checked_mul(r).ok()?.checked_div(k2.a()).ok()?;
    let pi_lo = Rat::new(Int::from_i64(PI_LO_NUM), Int::from_i64(PI_DEN)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(PI_HI_NUM), Int::from_i64(PI_DEN)).ok()?;
    if q.checked_mul(&pi_hi.checked_pow(2).ok()?).ok()? < Rat::one() {
        Some(true)
    } else if q.checked_mul(&pi_lo.checked_pow(2).ok()?).ok()? > Rat::one() {
        Some(false)
    } else {
        None
    }
}

pub(super) fn linear_rat_tcb(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let p = UniPoly::from_expr(expr, var).ok()??;
    (p.degree() == Some(1)).then(|| (p.coeff(1), p.coeff(0)))
}

fn inv_range_tcb(k: FuncKind) -> Option<(QuadSurd, QuadSurd, bool, FuncKind)> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let (lo, hi, closed, fwd) = match k {
        FuncKind::Asin => (-1, 1, true, FuncKind::Sin),
        FuncKind::Acos => (0, 2, true, FuncKind::Cos),
        FuncKind::Atan => (-1, 1, false, FuncKind::Tan),
        _ => (0, 2, false, FuncKind::Cot),
    };
    Some((
        QuadSurd::from_rat(&Rat::from_i64(lo).checked_mul(&half).ok()?),
        QuadSurd::from_rat(&Rat::from_i64(hi).checked_mul(&half).ok()?),
        closed,
        fwd,
    ))
}

fn in_range_tcb(v: &QuadSurd, lo: &QuadSurd, hi: &QuadSurd, closed: bool) -> Option<bool> {
    let (cl, ch) = (v.cmp_real(lo).ok()?, v.cmp_real(hi).ok()?);
    Some(if closed {
        cl != Ordering::Less && ch != Ordering::Greater
    } else {
        cl == Ordering::Greater && ch == Ordering::Less
    })
}

fn inv_root_tcb(fwd: FuncKind, th: &QuadSurd, a: &Rat, b: &Rat) -> Option<Expr> {
    let ang = Expr::mul(vec![th.to_expr(), Expr::constant(MathConst::Pi)]);
    let u_val = Expr::func(fwd, vec![ang]);
    let shifted = Expr::add(vec![u_val, rat_to_ast(&b.neg_val())]);
    Some(Expr::mul(vec![
        shifted,
        rat_to_ast(&a.checked_recip().ok()?),
    ]))
}

fn first_inv_arg_tcb(e: &Expr, p1: FuncKind, p2: FuncKind, var: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(k, a)
            if (*k == p1 || *k == p2) && a.len() == 1 && a[0].free_symbols().contains(var) =>
        {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| first_inv_arg_tcb(x, p1, p2, var))
        }
        Expr::Pow(b, ex) => {
            first_inv_arg_tcb(b, p1, p2, var).or_else(|| first_inv_arg_tcb(ex, p1, p2, var))
        }
        _ => None,
    }
}
