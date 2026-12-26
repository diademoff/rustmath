//! Product-to-sum / power-reduction linearization, equal-trig, and
//! auxiliary-angle linear equation helpers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::common::{
    AngleLin, Family, PeriodUnit, diff_expr, flatten_add, flatten_mul, linear_angle, map_expr,
    neg_expr, pi_expr, pi_multiple, prod_expr, sum_expr,
};
use super::ms::{
    Ms, ms_add, ms_div, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_sqrt_quad, ms_to_expr, ms_to_quad,
};
use super::ms_poly::{atan2_exact, lift_trig_value};
use super::poly::{build_angle_expr, same_angle};

#[derive(Clone)]
pub(super) struct LinTerm {
    pub(super) coeff: Ms,
    pub(super) kind: FuncKind,
    pub(super) ang: AngleLin,
}

/// Applies power reduction `sin^2/cos^2 -> (1 +- cos 2u)/2` and product-to-sum.
pub(super) fn linearize_trig(expr: &Expr, var: &SymbolId) -> Expr {
    let mut cur = expr.clone();
    for _ in 0..3 {
        let exp = canon_expand(&cur).unwrap_or(cur);
        let next = map_expr(&exp, &mut |e| rewrite_pow_or_prod(e, var));
        if next == exp {
            return next;
        }
        cur = next;
    }
    canon_expand(&cur).unwrap_or(cur)
}

fn rewrite_pow_or_prod(e: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(b, ex) = e
        && let Expr::Int(v) = ex.as_ref()
        && let Some(p) = v.to_i64().filter(|&n| (2..=4).contains(&n))
        && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = b.as_ref()
        && a.len() == 1
        && a[0].free_symbols().contains(var)
    {
        let c2 = Expr::func(
            FuncKind::Cos,
            vec![Expr::mul(vec![Expr::int(2), a[0].clone()])],
        );
        let signed = if *k == FuncKind::Sin {
            neg_expr(c2)
        } else {
            c2
        };
        let half = Expr::mul(vec![Expr::rat(1, 2), Expr::add(vec![Expr::int(1), signed])]);
        return Some(match p {
            2 => half,
            3 => Expr::mul(vec![b.as_ref().clone(), half]),
            _ => Expr::pow(half, Expr::int(2)),
        });
    }
    let Expr::Mul(xs) = e else { return None };
    rewrite_sin_cos_pair(xs, var)
}

fn rewrite_sin_cos_pair(xs: &[Expr], var: &SymbolId) -> Option<Expr> {
    let idx: Vec<usize> = xs
        .iter()
        .enumerate()
        .filter_map(|(i, x)| {
            matches!(x, Expr::Func(FuncKind::Sin | FuncKind::Cos, a)
                if a.len() == 1 && a[0].free_symbols().contains(var))
            .then_some(i)
        })
        .collect();
    if idx.len() < 2 {
        return None;
    }
    let (Expr::Func(f1, a1), Expr::Func(f2, a2)) = (&xs[idx[0]], &xs[idx[1]]) else {
        return None;
    };
    let mut rest: Vec<Expr> = xs
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != idx[0] && i != idx[1])
        .map(|(_, x)| x.clone())
        .collect();
    let sum = Expr::add(vec![a1[0].clone(), a2[0].clone()]);
    let dif = Expr::add(vec![a1[0].clone(), neg_expr(a2[0].clone())]);
    let (k, s1, s2) = match (*f1, *f2) {
        (FuncKind::Sin, FuncKind::Sin) => (FuncKind::Cos, 1, -1),
        (FuncKind::Cos, FuncKind::Cos) => (FuncKind::Cos, 1, 1),
        (FuncKind::Sin, FuncKind::Cos) => (FuncKind::Sin, 1, 1),
        _ => (FuncKind::Sin, -1, 1),
    };
    let mk = |s: i64, ang: Expr| {
        let call = Expr::func(k, vec![ang]);
        if s < 0 { neg_expr(call) } else { call }
    };
    rest.push(Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![mk(s1, dif), mk(s2, sum)]),
    ]));
    Some(prod_expr(rest))
}

pub(super) fn parse_lin_terms(expr: &Expr, var: &SymbolId) -> Option<(Vec<LinTerm>, Ms)> {
    let mut raw = Vec::new();
    flatten_add(expr, &mut raw);
    let (mut terms, mut csum) = (Vec::new(), BTreeMap::new());
    for item in raw {
        if !item.free_symbols().contains(var) {
            csum = ms_add(&csum, &ms_from_expr(&item, 0)?)?;
            continue;
        }
        let mut facs = Vec::new();
        flatten_mul(&item, &mut facs);
        let (mut c, mut trig) = (ms_i64(1), None);
        for f in facs {
            if !f.free_symbols().contains(var) {
                c = ms_mul(&c, &ms_from_expr(&f, 0)?)?;
            } else if trig.is_none()
                && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = f
                && a.len() == 1
            {
                trig = Some((k, linear_angle(&a[0], var)?));
            } else {
                return None;
            }
        }
        let (kind, ang) = trig?;
        terms.push(LinTerm {
            coeff: c,
            kind,
            ang,
        });
    }
    Some((terms, csum))
}

pub(super) fn try_basic_or_equal(expanded: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let Some((terms, csum)) = parse_lin_terms(expanded, var) else {
        return try_single_trig_any_const(expanded, var);
    };
    if terms.len() == 1 {
        let t = &terms[0];
        let rhs = ms_to_expr(&ms_div(&ms_neg(&csum), &t.coeff)?);
        return lift_trig_value(t.kind, &rhs, &t.ang);
    }
    if terms.len() == 2 && csum.is_empty() {
        return solve_two_lin_terms(&terms[0], &terms[1], var);
    }
    if terms.len() == 2
        && same_angle(&terms[0].ang, &terms[1].ang)
        && terms[0].kind != terms[1].kind
    {
        return solve_aux_lin(&terms[0], &terms[1], &csum);
    }
    if terms.len() == 3 && csum.is_empty() {
        return try_aux_eq_third(&terms, var);
    }
    None
}

/// Handles `c * trig(lin(var)) + const_expr = 0` when `const_expr` contains `pi`/transcendentals.
fn try_single_trig_any_const(expanded: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let mut raw = Vec::new();
    flatten_add(expanded, &mut raw);
    let (mut var_terms, mut c_terms) = (Vec::new(), Vec::new());
    for item in raw {
        if item.free_symbols().contains(var) {
            var_terms.push(item);
        } else {
            c_terms.push(item);
        }
    }
    let [vt] = var_terms.as_slice() else {
        return None;
    };
    let mut facs = Vec::new();
    flatten_mul(vt, &mut facs);
    let (mut coef, mut trig) = (Vec::new(), None);
    for f in facs {
        if !f.free_symbols().contains(var) {
            coef.push(f);
        } else if trig.is_none()
            && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) = f
            && a.len() == 1
        {
            trig = Some((k, linear_angle(&a[0], var)?));
        } else {
            return None;
        }
    }
    let (kind, ang) = trig?;
    let rhs = canon(&Expr::mul(vec![
        neg_expr(sum_expr(c_terms)),
        Expr::pow(prod_expr(coef), Expr::int(-1)),
    ]))
    .ok()?;
    lift_trig_value(kind, &rhs, &ang)
}

fn solve_two_lin_terms(t1: &LinTerm, t2: &LinTerm, var: &SymbolId) -> Option<Vec<Family>> {
    if same_angle(&t1.ang, &t2.ang) && t1.kind != t2.kind {
        let (sc, cc) = if t1.kind == FuncKind::Sin {
            (&t1.coeff, &t2.coeff)
        } else {
            (&t2.coeff, &t1.coeff)
        };
        return lift_trig_value(
            FuncKind::Tan,
            &ms_to_expr(&ms_div(&ms_neg(cc), sc)?),
            &t1.ang,
        );
    }
    let ratio = ms_div(&ms_neg(&t2.coeff), &t1.coeff)?;
    let sign = if ratio == ms_i64(1) {
        1
    } else if ratio == ms_i64(-1) {
        -1
    } else {
        return None;
    };
    solve_equal_sin_cos(t1.kind, &t1.ang, t2.kind, &t2.ang, sign, var)
}

fn solve_aux_lin(t1: &LinTerm, t2: &LinTerm, csum: &Ms) -> Option<Vec<Family>> {
    let (sa, cb) = if t1.kind == FuncKind::Sin {
        (&t1.coeff, &t2.coeff)
    } else {
        (&t2.coeff, &t1.coeff)
    };
    let r = ms_sqrt_quad(&ms_to_quad(&ms_add(&ms_mul(sa, sa)?, &ms_mul(cb, cb)?)?)?)?;
    let val = ms_to_quad(&ms_neg(csum))?.checked_div(&r).ok()?;
    let phi = atan2_exact(
        &ms_to_quad(cb)?.checked_div(&r).ok()?,
        &ms_to_quad(sa)?.checked_div(&r).ok()?,
    )?;
    let shifted_ang = AngleLin {
        slope: t1.ang.slope.clone(),
        shift: canon(&Expr::add(vec![t1.ang.shift.clone(), phi])).ok()?,
    };
    lift_trig_value(FuncKind::Sin, &val.to_expr(), &shifted_ang)
}

fn try_aux_eq_third(terms: &[LinTerm], var: &SymbolId) -> Option<Vec<Family>> {
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        let (a, b, c) = (&terms[i], &terms[j], &terms[k]);
        if !same_angle(&a.ang, &b.ang) || a.kind == b.kind {
            continue;
        }
        let (sa, cb) = if a.kind == FuncKind::Sin {
            (&a.coeff, &b.coeff)
        } else {
            (&b.coeff, &a.coeff)
        };
        let r2 = ms_add(&ms_mul(sa, sa)?, &ms_mul(cb, cb)?)?;
        if r2 != ms_mul(&c.coeff, &c.coeff)? {
            continue;
        }
        let r = ms_sqrt_quad(&ms_to_quad(&r2)?)?;
        let phi = atan2_exact(
            &ms_to_quad(cb)?.checked_div(&r).ok()?,
            &ms_to_quad(sa)?.checked_div(&r).ok()?,
        )?;
        let u_shifted = AngleLin {
            slope: a.ang.slope.clone(),
            shift: canon(&Expr::add(vec![a.ang.shift.clone(), phi])).ok()?,
        };
        let sign = if ms_to_quad(&c.coeff)?.sign_real().ok()? == core::cmp::Ordering::Less {
            1
        } else {
            -1
        };
        return solve_equal_sin_cos(FuncKind::Sin, &u_shifted, c.kind, &c.ang, sign, var);
    }
    None
}

fn solve_equal_sin_cos(
    f1: FuncKind,
    ang1: &AngleLin,
    f2: FuncKind,
    ang2: &AngleLin,
    sign: i64,
    var: &SymbolId,
) -> Option<Vec<Family>> {
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let pi = Expr::constant(MathConst::Pi);
    let a1 = build_angle_expr(ang1, var);
    let mut a2 = build_angle_expr(ang2, var);
    if sign < 0 {
        a2 = if f2 == FuncKind::Sin {
            neg_expr(a2)
        } else {
            Expr::add(vec![pi.clone(), a2])
        };
    }
    if f1 != f2 {
        a2 = Expr::add(vec![half_pi, neg_expr(a2)]);
    }
    let two_pi = Rat::from_i64(2);
    let branches = if f1 == FuncKind::Cos {
        vec![diff_expr(&a1, &a2), Expr::add(vec![a1, a2])]
    } else {
        vec![diff_expr(&a1, &a2), Expr::add(vec![a1, a2, neg_expr(pi)])]
    };
    let mut out = Vec::new();
    for lin_e in branches {
        if let Some(lin) = linear_angle(&lin_e, var) {
            let (base, period) = solve_lin_eq_period(&lin, &two_pi)?;
            let fam = Family { base, period };
            if !out.contains(&fam) {
                out.push(fam);
            }
        }
    }
    Some(out)
}

fn solve_lin_eq_period(lin: &AngleLin, p_pi: &Rat) -> Option<(Expr, PeriodUnit)> {
    match &lin.slope {
        PeriodUnit::Rat(k) => {
            let inv = Rat::one().checked_div(k).ok()?;
            let b = canon(&Expr::mul(vec![
                neg_expr(lin.shift.clone()),
                rat_expr(&inv),
            ]))
            .ok()?;
            Some((b, PeriodUnit::Pi(p_pi.checked_div(&k.abs()).ok()?)))
        }
        PeriodUnit::Pi(k) => {
            let inv = Rat::one().checked_div(k).ok()?;
            let num = Expr::mul(vec![neg_expr(lin.shift.clone()), rat_expr(&inv)]);
            let b = if let Some(r_pi) = pi_multiple(&num) {
                rat_expr(&r_pi)
            } else {
                canon(&Expr::mul(vec![
                    num,
                    Expr::pow(Expr::constant(MathConst::Pi), Expr::int(-1)),
                ]))
                .ok()?
            };
            Some((b, PeriodUnit::Rat(p_pi.checked_div(&k.abs()).ok()?)))
        }
    }
}
