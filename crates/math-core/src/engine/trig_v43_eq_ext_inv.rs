//! Inverse-trigonometric and outer-nested trigonometric equation routes:
//! 1. `outer(k * inner_or_inv(u) + shift) = c` (`asin`/`acos`/`atan`/`acot` and `sin`/`cos`).
//! 2. Homogeneous complementary `P(asin(u), acos(u), pi) = 0` and `P(atan(u), acot(u), pi) = 0`.
//! 3. Two-term `a * inv1(u) + b * inv2(v) = c * pi`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, MathConst, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use crate::engine::alg_eq::difference;
use crate::engine::m3_trig_eq_equal::pi_multiple;
use crate::engine::m3_trig_eq_forms::{flatten_add, within_unit};
use crate::engine::m3_trig_eq_values::{self, ValueFamilies};
use crate::engine::ode::substitute;
use crate::engine::poly_extract::rat_expr;
use crate::engine::trig_v43_bounded::common::{
    fold_const_trig, linear_pi_arg, linear_rat_poly, map_expr, pi_expr, unit_pi_ratio,
};

use super::{mk_no_sol, mk_per, mk_roots, push_shifted, qrat};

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

pub(super) fn try_outer_nested(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let s = parse_outer_nested(left, right).or_else(|| parse_outer_nested(right, left))?;
    let ValueFamilies::Families(fams) = m3_trig_eq_values::solve_value(s.outer, &s.target) else {
        return Some(mk_no_sol(input, var, Vec::new()));
    };
    let pi_br: Vec<(Rat, Rat)> = fams
        .iter()
        .map(|(b, p)| Some((pi_multiple(b)?, pi_multiple(p)?)))
        .collect::<Option<_>>()?;
    if s.is_inv {
        solve_outer_inv(input, var, &s, &pi_br)
    } else {
        solve_outer_trig(input, var, &s, &pi_br)
    }
}

fn parse_outer_nested(call: &Expr, rhs: &Expr) -> Option<OuterNested> {
    let Expr::Func(outer @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) =
        call
    else {
        return None;
    };
    let [inner_arg] = a.as_slice() else {
        return None;
    };
    if !rhs.free_symbols().is_empty() {
        return None;
    }
    let target = QuadSurd::try_from_expr(&fold_const_trig(rhs)).ok()??;
    let (mut shift_pi, mut found) = (Rat::zero(), None);
    for term in flatten_add(&canon_expand(&fold_const_trig(inner_arg)).ok()?) {
        if term.free_symbols().is_empty() {
            shift_pi = shift_pi.checked_add(&pi_multiple(&term)?).ok()?;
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
    let items = match term {
        Expr::Mul(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut k_pi, mut inner) = (qrat(1), false, None);
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !k_pi {
            k_pi = true;
        } else if let Some(s) = QuadSurd::try_from_expr(item).ok().flatten() {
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
            inner = Some((*k, is_inv, fa[0].clone()));
        } else {
            return None;
        }
    }
    let (ik, is_inv, arg) = inner?;
    Some((ik, is_inv, coeff, k_pi, arg))
}

fn solve_outer_inv(
    input: &Expr,
    var: &SymbolId,
    s: &OuterNested,
    pi_br: &[(Rat, Rat)],
) -> Option<Solution> {
    if s.k_pi
        || s.shift_pi.abs() > Rat::from_i64(6)
        || s.k.checked_mul(&s.k).ok()?.cmp_real(&qrat(256)).ok()? == Ordering::Greater
    {
        return None;
    }
    let (a, b) = linear_rat_poly(&s.arg, var)?;
    let (lo, hi, closed, fwd) = inv_range(s.inner)?;
    let mut roots = BTreeSet::new();
    for (base, period) in pi_br {
        for m in -24..=24i64 {
            let shifted = period.checked_mul(&Rat::from_i64(m)).ok()?;
            let num = base
                .checked_add(&shifted)
                .ok()?
                .checked_sub(&s.shift_pi)
                .ok()?;
            let theta = QuadSurd::from_rat(&num).checked_div(&s.k).ok()?;
            if in_range(&theta, &lo, &hi, closed)? {
                roots.insert(inv_root_x(fwd, &theta, &a, &b)?);
            }
        }
    }
    Some(mk_roots(input, var, roots.into_iter().collect()))
}

fn solve_outer_trig(
    input: &Expr,
    var: &SymbolId,
    s: &OuterNested,
    pi_br: &[(Rat, Rat)],
) -> Option<Solution> {
    if s.shift_pi.abs() > Rat::from_i64(4)
        || s.k.checked_mul(&s.k).ok()?.cmp_real(&qrat(100)).ok()? == Ordering::Greater
    {
        return None;
    }
    let (a, b_pi) = linear_pi_arg(&s.arg, var)?;
    let mut fams = Vec::new();
    for (base, period) in pi_br {
        for m in -16..=16i64 {
            let shifted = period.checked_mul(&Rat::from_i64(m)).ok()?;
            let r = base
                .checked_add(&shifted)
                .ok()?
                .checked_sub(&s.shift_pi)
                .ok()?;
            let val_expr = if s.k_pi {
                let v = QuadSurd::from_rat(&r).checked_div(&s.k).ok()?;
                if !within_unit(&v) {
                    continue;
                }
                v.to_expr()
            } else {
                if !unit_pi_ratio(&r, &s.k)? {
                    continue;
                }
                let q = QuadSurd::from_rat(&r).checked_div(&s.k).ok()?;
                canon(&Expr::mul(vec![q.to_expr(), Expr::constant(MathConst::Pi)])).ok()?
            };
            let raw = m3_trig_eq_values::solve_expr(s.inner, &val_expr)?;
            push_shifted(&mut fams, raw, &a, &pi_expr(&b_pi))?;
        }
    }
    Some(if fams.is_empty() {
        mk_no_sol(input, var, Vec::new())
    } else {
        mk_per(input, var, fams, "trig_eq_basic", Vec::new())
    })
}

pub(super) fn try_inv_complementary(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let diff = canon_expand(&difference(left, right)).ok()?;
    let pairs = [
        (FuncKind::Asin, FuncKind::Acos, FuncKind::Sin, true),
        (FuncKind::Atan, FuncKind::Acot, FuncKind::Tan, false),
    ];
    for (p1, p2, fwd, closed) in pairs {
        let Some(u) = first_inv_arg(&diff, p1, p2, var) else {
            continue;
        };
        let Some((a, b)) = linear_rat_poly(&u, var) else {
            continue;
        };
        let Some(poly) = complementary_homog_poly(&diff, p1, p2, &u) else {
            continue;
        };
        let (lo, hi, _, _) = inv_range(p1)?;
        let mut roots = BTreeSet::new();
        for r in crate::engine::ineq_roots::roots_of(&poly).ok()? {
            if in_range(&r, &lo, &hi, closed)? {
                roots.insert(inv_root_x(fwd, &r, &a, &b)?);
            }
        }
        return Some(mk_roots(input, var, roots.into_iter().collect()));
    }
    None
}

fn first_inv_arg(expr: &Expr, p1: FuncKind, p2: FuncKind, var: &SymbolId) -> Option<Expr> {
    let mut found = None;
    let _ = map_expr(expr, &mut |e| {
        if found.is_none()
            && let Expr::Func(k, a) = e
            && (*k == p1 || *k == p2)
            && a.len() == 1
            && a[0].free_symbols().contains(var)
        {
            found = Some(a[0].clone());
        }
        None
    });
    found
}

fn complementary_homog_poly(diff: &Expr, p1: FuncKind, p2: FuncKind, u: &Expr) -> Option<UniPoly> {
    let t_sym = SymbolId::new("__t_inv");
    let eval_at = |ps: i64| -> Option<UniPoly> {
        let r1 = Expr::mul(vec![Expr::int(ps), Expr::Symbol(t_sym.clone())]);
        let r2 = Expr::add(vec![
            Expr::rat(ps, 2),
            Expr::mul(vec![Expr::int(-1), r1.clone()]),
        ]);
        let sub = map_expr(diff, &mut |e| match e {
            Expr::Func(k, fa) if *k == p1 && fa.as_slice() == [u.clone()] => Some(r1.clone()),
            Expr::Func(k, fa) if *k == p2 && fa.as_slice() == [u.clone()] => Some(r2.clone()),
            Expr::Const(MathConst::Pi) => Some(Expr::int(ps)),
            _ => None,
        });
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

pub(super) fn try_inv_two_term(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let exp = canon_expand(&fold_const_trig(&difference(left, right))).ok()?;
    let ((a, k1, u), (b, k2, v), target_pi) = parse_two_inv_terms(&exp, var)?;
    let pe = inv_two_term_poly(a, k1, &u, b, k2, &v, &target_pi)
        .or_else(|| inv_two_term_poly(b, k2, &v, a, k1, &u, &target_pi))?;
    let poly = UniPoly::from_expr(&canon_expand(&pe).ok()?, var).ok()??;
    if poly.is_zero() || poly.degree().is_none_or(|d| d > 4) {
        return None;
    }
    let mut kept = BTreeSet::new();
    for x in crate::engine::ineq_roots::roots_of(&poly).ok()? {
        let xe = x.to_expr();
        let uv = QuadSurd::try_from_expr(&canon(&substitute(&u, var, &xe)).ok()?).ok()??;
        let vv = QuadSurd::try_from_expr(&canon(&substitute(&v, var, &xe)).ok()?).ok()??;
        if !within_unit(&uv) || !within_unit(&vv) {
            continue;
        }
        let chk = Expr::add(vec![
            Expr::mul(vec![Expr::int(a), Expr::func(k1, vec![uv.to_expr()])]),
            Expr::mul(vec![Expr::int(b), Expr::func(k2, vec![vv.to_expr()])]),
            Expr::mul(vec![Expr::int(-1), pi_expr(&target_pi)]),
        ]);
        if canon(&chk).is_ok_and(|res| res == Expr::int(0)) {
            kept.insert(canon(&xe).ok()?);
        }
    }
    Some(mk_roots(input, var, kept.into_iter().collect()))
}

type InvTerm = (i64, FuncKind, Expr);

fn parse_two_inv_terms(exp: &Expr, var: &SymbolId) -> Option<(InvTerm, InvTerm, Rat)> {
    let (mut c_pi, mut terms) = (Rat::zero(), Vec::new());
    for item in flatten_add(exp) {
        if item.free_symbols().is_empty() {
            c_pi = c_pi.checked_add(&pi_multiple(&item)?).ok()?;
            continue;
        }
        let xs = match &item {
            Expr::Mul(v) => v.as_slice(),
            other => core::slice::from_ref(other),
        };
        let (mut c, mut f) = (1i64, None);
        for x in xs {
            if let Expr::Int(n) = x {
                c = c.checked_mul(n.to_i64()?)?;
            } else if f.is_none()
                && let Expr::Func(k @ (FuncKind::Asin | FuncKind::Acos), a) = x
                && a.len() == 1
            {
                linear_rat_poly(&a[0], var)?;
                f = Some((*k, a[0].clone()));
            } else {
                return None;
            }
        }
        let (k, u) = f?;
        if !matches!(c.abs(), 1 | 2) {
            return None;
        }
        terms.push((c, k, u));
    }
    if terms.len() != 2 {
        return None;
    }
    let second = terms.pop()?;
    let first = terms.pop()?;
    Some((first, second, c_pi.neg_val()))
}

fn inv_two_term_poly(
    a: i64,
    k1: FuncKind,
    u: &Expr,
    mut b: i64,
    mut k2: FuncKind,
    v: &Expr,
    c_pi: &Rat,
) -> Option<Expr> {
    let mut target = c_pi.clone();
    if b.abs() == 1 && k2 == FuncKind::Asin {
        let shift = Rat::new(Int::from_i64(b), Int::from_i64(2)).ok()?;
        target = target.checked_sub(&shift).ok()?;
        (b, k2) = (-b, FuncKind::Acos);
    }
    let c2 = cos_scaled_inv_expr(b, k2, v)?;
    let ang = pi_expr(&target);
    let sc = QuadSurd::try_from_expr(&canon(&Expr::func(FuncKind::Sin, vec![ang.clone()])).ok()?)
        .ok()??;
    let cc =
        QuadSurd::try_from_expr(&canon(&Expr::func(FuncKind::Cos, vec![ang])).ok()?).ok()??;
    let (poly_p, rad_c, extra_u2) = inv_rhs_decomp(a, k1, u, &sc, &cc)?;
    if !rad_c.b().is_zero() {
        return None;
    }
    let lhs = Expr::add(vec![c2, Expr::mul(vec![Expr::int(-1), poly_p])]);
    if rad_c.is_zero() {
        return Some(lhs);
    }
    let one_m_u2 = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
    ]);
    let mut rad_term = vec![Expr::int(-1), rat_expr(rad_c.a()), one_m_u2];
    if extra_u2 {
        rad_term.push(Expr::pow(u.clone(), Expr::int(2)));
    }
    Some(Expr::add(vec![
        Expr::pow(lhs, Expr::int(2)),
        Expr::mul(rad_term),
    ]))
}

fn cos_scaled_inv_expr(b: i64, k: FuncKind, v: &Expr) -> Option<Expr> {
    let sq_v = |s: i64| {
        Expr::add(vec![
            Expr::int(s),
            Expr::mul(vec![Expr::int(-2 * s), Expr::pow(v.clone(), Expr::int(2))]),
        ])
    };
    match (b.abs(), k) {
        (1, FuncKind::Acos) => Some(v.clone()),
        (2, FuncKind::Asin) => Some(sq_v(1)),
        (2, FuncKind::Acos) => Some(sq_v(-1)),
        _ => None,
    }
}

fn inv_rhs_decomp(
    a: i64,
    k1: FuncKind,
    u: &Expr,
    sc: &QuadSurd,
    cc: &QuadSurd,
) -> Option<(Expr, QuadSurd, bool)> {
    match (a, k1) {
        (1 | -1, FuncKind::Asin) if sc.b().is_zero() => {
            let coef = sc.a().checked_mul(&Rat::from_i64(a)).ok()?;
            Some((
                Expr::mul(vec![rat_expr(&coef), u.clone()]),
                cc.checked_mul(cc).ok()?,
                false,
            ))
        }
        (1 | -1, FuncKind::Acos) if cc.b().is_zero() => Some((
            Expr::mul(vec![rat_expr(cc.a()), u.clone()]),
            sc.checked_mul(sc).ok()?,
            false,
        )),
        (2 | -2, FuncKind::Asin | FuncKind::Acos) if cc.b().is_zero() => {
            let c1 = cos_scaled_inv_expr(2, k1, u)?;
            let rc = sc.checked_mul(sc).ok()?.checked_mul(&qrat(4)).ok()?;
            Some((Expr::mul(vec![rat_expr(cc.a()), c1]), rc, true))
        }
        _ => None,
    }
}

fn inv_range(k: FuncKind) -> Option<(QuadSurd, QuadSurd, bool, FuncKind)> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let (lo, hi, closed, fwd) = match k {
        FuncKind::Asin => (-1, 1, true, FuncKind::Sin),
        FuncKind::Acos => (0, 2, true, FuncKind::Cos),
        FuncKind::Atan => (-1, 1, false, FuncKind::Tan),
        _ => (0, 2, false, FuncKind::Cot),
    };
    let s = |n: i64| -> Option<QuadSurd> {
        Some(QuadSurd::from_rat(
            &Rat::from_i64(n).checked_mul(&half).ok()?,
        ))
    };
    Some((s(lo)?, s(hi)?, closed, fwd))
}

fn in_range(v: &QuadSurd, lo: &QuadSurd, hi: &QuadSurd, closed: bool) -> Option<bool> {
    let (cl, ch) = (v.cmp_real(lo).ok()?, v.cmp_real(hi).ok()?);
    Some(if closed {
        cl != Ordering::Less && ch != Ordering::Greater
    } else {
        cl == Ordering::Greater && ch == Ordering::Less
    })
}

fn inv_root_x(fwd: FuncKind, theta_pi: &QuadSurd, a: &Rat, b: &Rat) -> Option<Expr> {
    let ang = canon(&Expr::mul(vec![
        theta_pi.to_expr(),
        Expr::constant(MathConst::Pi),
    ]))
    .ok()?;
    let u_val = canon(&Expr::func(fwd, vec![ang])).ok()?;
    let shifted = Expr::add(vec![u_val, rat_expr(&b.neg_val())]);
    canon(&Expr::mul(vec![
        shifted,
        rat_expr(&a.checked_recip().ok()?),
    ]))
    .ok()
}
