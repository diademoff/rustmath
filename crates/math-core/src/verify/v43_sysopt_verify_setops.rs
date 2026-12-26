//! Independent TCB verifier for S1, S2, S3, S5 (`angle_vec`, `sum_cond`, `prod_cond`, `eval_where`).
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Confidence, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::numeric_eval;
use super::common::{v_cmp, v_const_eq, v_const_rat, v_func_args, v_rat_expr};

pub(super) fn check_setops_expr(problem: &Expr, claimed: &Expr) -> Option<Confidence> {
    if !claimed.free_symbols().is_empty() {
        return None;
    }
    let ok = verify_angle_vec(problem, claimed)
        || verify_sum_quad_int(problem, claimed)
        || verify_prod_convex_exp(problem, claimed)
        || super::setops_ew_v::verify_eval_where_ap(problem, claimed)
        || super::setops_ew_v::verify_eval_where_vec_inter(problem, claimed);
    ok.then_some(Confidence::Proved)
}

pub(super) fn check_setops_iv(problem: &Expr, answer: &Answer) -> Option<Confidence> {
    let Answer::IntervalSet { intervals, .. } = answer else {
        return None;
    };
    super::setops_ew_v::verify_eval_where_quad_range(problem, intervals)
        .then_some(Confidence::Proved)
}

fn verify_angle_vec(problem: &Expr, claimed: &Expr) -> bool {
    let Some(cos_q) = v_angle_vec_cos(problem) else {
        return false;
    };
    let expected = Expr::func(FuncKind::Acos, vec![cos_q.to_expr()]);
    v_const_eq(claimed, &expected)
        || (v_const_eq(&cos_q.to_expr(), &Expr::int(1)) && v_const_eq(claimed, &Expr::int(0)))
        || (v_const_eq(&cos_q.to_expr(), &Expr::int(-1))
            && v_const_eq(claimed, &Expr::Const(MathConst::Pi)))
        || (v_const_eq(&cos_q.to_expr(), &Expr::int(0))
            && Rat::new(Int::from_i64(1), Int::from_i64(2))
                .ok()
                .is_some_and(|h| {
                    v_const_eq(
                        claimed,
                        &Expr::mul(vec![v_rat_expr(&h), Expr::Const(MathConst::Pi)]),
                    )
                }))
}

fn v_angle_vec_cos(problem: &Expr) -> Option<QuadSurd> {
    let [u_e, v_e] = v_func_args(problem, "angle_vec", 2)? else {
        return None;
    };
    let (u, v) = (v_rat_tuple(u_e)?, v_rat_tuple(v_e)?);
    if u.len() < 2 || u.len() != v.len() {
        return None;
    }
    let (mut dot, mut nu2, mut nv2) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (ui, vi) in u.iter().zip(&v) {
        dot = dot.checked_add(&ui.checked_mul(vi).ok()?).ok()?;
        nu2 = nu2.checked_add(&ui.checked_mul(ui).ok()?).ok()?;
        nv2 = nv2.checked_add(&vi.checked_mul(vi).ok()?).ok()?;
    }
    if !nu2.is_positive() || !nv2.is_positive() {
        return None;
    }
    let denom = QuadSurd::from_sqrt_rat(&nu2.checked_mul(&nv2).ok()?).ok()?;
    QuadSurd::from_rat(&dot).checked_div(&denom).ok()
}

pub(super) fn v_rat_tuple(e: &Expr) -> Option<Vec<Rat>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = e
    else {
        return None;
    };
    (name.as_str() == "tuple_expr")
        .then(|| args.iter().map(v_const_rat).collect::<Option<Vec<_>>>())?
}

fn verify_sum_quad_int(problem: &Expr, claimed: &Expr) -> bool {
    let Some(total) = v_eval_sum_quad_int(problem) else {
        return false;
    };
    v_const_eq(claimed, &Expr::int(total))
}

fn v_eval_sum_quad_int(problem: &Expr) -> Option<i64> {
    let [cond, body] = v_func_args(problem, "sum_cond", 2)? else {
        return None;
    };
    let Expr::Symbol(y) = body else { return None };
    let [yi, inter] = v_func_args(cond, "set_in", 2)? else {
        return None;
    };
    if !matches!(yi, Expr::Symbol(s) if s == y) {
        return None;
    }
    let [s1, s2] = v_func_args(inter, "set_inter", 2)? else {
        return None;
    };
    let builder = if v_func_args(s1, "set_Z", 1).is_some() {
        s2
    } else if v_func_args(s2, "set_Z", 1).is_some() {
        s1
    } else {
        return None;
    };
    let [qe, de] = v_func_args(builder, "set_builder", 2)? else {
        return None;
    };
    let [xe, ive] = v_func_args(de, "set_in", 2)? else {
        return None;
    };
    let Expr::Symbol(x) = xe else { return None };
    let [le, he] = v_func_args(ive, "interval_cc", 2)? else {
        return None;
    };
    let (lo, hi) = (v_const_rat(le)?, v_const_rat(he)?);
    if lo > hi {
        return None;
    }
    let (qa, qb, qc) = v_parse_surd_quad(qe, x)?;
    let (mn, mx) = v_surd_quad_range(&qa, &qb, &qc, &lo, &hi)?;
    let (li, hi_i) = (v_ceil_surd(&mn)?, v_floor_surd(&mx)?);
    if li > hi_i {
        return Some(0);
    }
    (hi_i - li <= 10_000).then(|| (li..=hi_i).try_fold(0i64, |acc, k| acc.checked_add(k)))?
}

fn v_parse_surd_quad(e: &Expr, x: &SymbolId) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut c = [z.clone(), z.clone(), z];
    v_accum_sq(e, &QuadSurd::from_rat(&Rat::one()), x, &mut c)?;
    Some((c[2].clone(), c[1].clone(), c[0].clone()))
}

fn v_accum_sq(e: &Expr, sc: &QuadSurd, x: &SymbolId, c: &mut [QuadSurd; 3]) -> Option<()> {
    match e {
        Expr::Add(xs) => {
            for it in xs {
                v_accum_sq(it, sc, x, c)?;
            }
            Some(())
        }
        Expr::Mul(xs) => {
            let (mut fac, mut deg) = (sc.clone(), 0usize);
            for it in xs {
                if let Some(q) = v_surd_c(it) {
                    fac = fac.checked_mul(&q).ok()?;
                } else if matches!(it, Expr::Symbol(s) if s == x) {
                    deg += 1;
                } else if let Expr::Pow(b, ex) = it
                    && matches!(b.as_ref(), Expr::Symbol(s) if s == x)
                    && let Some(p) = v_const_rat(ex)
                        .filter(Rat::is_integer)
                        .and_then(|r| r.numer().to_i64())
                    && (0..=2).contains(&p)
                {
                    deg += usize::try_from(p).ok()?;
                } else {
                    return None;
                }
            }
            if deg > 2 {
                return None;
            }
            c[deg] = c[deg].checked_add(&fac).ok()?;
            Some(())
        }
        Expr::Symbol(s) if s == x => {
            c[1] = c[1].checked_add(sc).ok()?;
            Some(())
        }
        Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == x) => {
            let d =
                usize::try_from(v_const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?).ok()?;
            if d > 2 {
                return None;
            }
            c[d] = c[d].checked_add(sc).ok()?;
            Some(())
        }
        _ => {
            c[0] = c[0]
                .checked_add(&sc.checked_mul(&v_surd_c(e)?).ok()?)
                .ok()?;
            Some(())
        }
    }
}

fn v_surd_c(e: &Expr) -> Option<QuadSurd> {
    if !e.free_symbols().is_empty() {
        return None;
    }
    if let Ok(Some(q)) = QuadSurd::try_from_expr(e) {
        return Some(q);
    }
    if let Expr::Pow(b, ex) = e
        && let Some(k) = v_const_rat(ex)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
    {
        let base = v_surd_c(b)?;
        if k == -1 {
            return QuadSurd::from_rat(&Rat::one()).checked_div(&base).ok();
        }
        if (0..=4).contains(&k) {
            return base.checked_pow(u32::try_from(k).ok()?).ok();
        }
    }
    None
}

fn v_surd_quad_range(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    lo: &Rat,
    hi: &Rat,
) -> Option<(QuadSurd, QuadSurd)> {
    let ev = |x: &QuadSurd| -> Option<QuadSurd> {
        a.checked_mul(&x.checked_mul(x).ok()?)
            .ok()?
            .checked_add(&b.checked_mul(x).ok()?)
            .ok()?
            .checked_add(c)
            .ok()
    };
    let (ql, qh) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut cs = vec![ev(&ql)?, ev(&qh)?];
    if !a.is_zero() {
        let xv = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(b)
            .ok()?
            .checked_div(&a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?)
            .ok()?;
        if xv.cmp_real(&ql).ok()? != Ordering::Less && xv.cmp_real(&qh).ok()? != Ordering::Greater {
            cs.push(ev(&xv)?);
        }
    }
    let (mut mn, mut mx) = (cs[0].clone(), cs[0].clone());
    for v in &cs[1..] {
        if v.cmp_real(&mn).ok()? == Ordering::Less {
            mn = v.clone();
        }
        if v.cmp_real(&mx).ok()? == Ordering::Greater {
            mx = v.clone();
        }
    }
    Some((mn, mx))
}

fn v_floor_surd(s: &QuadSurd) -> Option<i64> {
    let est = numeric_eval::numeric_value(&s.to_expr())?.floor() as i64;
    for k in (est - 2)..=(est + 2) {
        if QuadSurd::from_rat(&Rat::from_i64(k)).cmp_real(s).ok()? != Ordering::Greater
            && s.cmp_real(&QuadSurd::from_rat(&Rat::from_i64(k + 1)))
                .ok()?
                == Ordering::Less
        {
            return Some(k);
        }
    }
    None
}

fn v_ceil_surd(s: &QuadSurd) -> Option<i64> {
    let f = v_floor_surd(s)?;
    if QuadSurd::from_rat(&Rat::from_i64(f)).cmp_real(s).ok()? == Ordering::Equal {
        Some(f)
    } else {
        f.checked_add(1)
    }
}

fn verify_prod_convex_exp(problem: &Expr, claimed: &Expr) -> bool {
    let Some([sb, body]) = v_func_args(problem, "prod_cond", 2) else {
        return false;
    };
    let Expr::Symbol(x) = body else { return false };
    let Some([dom, eq]) = v_func_args(sb, "set_builder", 2) else {
        return false;
    };
    let Some([xi, sr]) = v_func_args(dom, "set_in", 2) else {
        return false;
    };
    if !matches!(xi, Expr::Symbol(s) if s == x) || v_func_args(sr, "set_R", 1).is_none() {
        return false;
    }
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let Some((a, b, c, px)) = v_parse_cexp(l, r, x) else {
        return false;
    };
    if v_cmp(&a, &Expr::int(0)) != Some(Ordering::Greater)
        || v_cmp(&b, &Expr::int(0)) != Some(Ordering::Greater)
        || v_cmp(&c, &Expr::int(0)) != Some(Ordering::Greater)
        || v_const_eq(&a, &b)
    {
        return false;
    }
    let ls = Expr::add(vec![Expr::pow(a, Expr::int(2)), Expr::pow(b, Expr::int(2))]);
    let rs = Expr::mul(vec![Expr::int(2), Expr::pow(c, Expr::int(2))]);
    if !v_const_eq(&ls, &rs) {
        return false;
    }
    let Ok(p2) = px.checked_sub(&UniPoly::constant(Rat::from_i64(2))) else {
        return false;
    };
    let (Some(r0), Some(r2)) = (v_qprod(&px), v_qprod(&p2)) else {
        return false;
    };
    let Ok(prod) = r0.checked_mul(&r2) else {
        return false;
    };
    v_const_eq(claimed, &v_rat_expr(&prod))
}

fn v_parse_cexp(l: &Expr, r: &Expr, x: &SymbolId) -> Option<(Expr, Expr, Expr, UniPoly)> {
    for (s, sm) in [(l, r), (r, l)] {
        let Expr::Mul(xs) = s else { continue };
        let (mut c, mut pw) = (Rat::one(), None);
        let mut ok = true;
        for it in xs {
            if let Some(rv) = v_const_rat(it) {
                c = c.checked_mul(&rv).ok()?;
            } else if pw.is_none()
                && let Expr::Pow(b, ex) = it
            {
                pw = Some((b.as_ref().clone(), ex.as_ref().clone()));
            } else {
                ok = false;
                break;
            }
        }
        if !ok || c != Rat::from_i64(2) {
            continue;
        }
        let (cb, ce) = pw?;
        let Expr::Add(ts) = sm else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Pow(ab, ae), Expr::Pow(bb, be)) = (&ts[0], &ts[1]) else {
            continue;
        };
        if !ab.free_symbols().is_empty()
            || !bb.free_symbols().is_empty()
            || !cb.free_symbols().is_empty()
        {
            continue;
        }
        let (pc, pa, pb) = (
            UniPoly::from_expr(&ce, x).ok()??,
            UniPoly::from_expr(ae, x).ok()??,
            UniPoly::from_expr(be, x).ok()??,
        );
        if pc == pa && pc == pb && pc.degree() == Some(2) {
            return Some((ab.as_ref().clone(), bb.as_ref().clone(), cb, pc));
        }
    }
    None
}

fn v_qprod(p: &UniPoly) -> Option<Rat> {
    if p.degree() != Some(2) {
        return None;
    }
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    let d = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&a)
                .ok()?
                .checked_mul(&c)
                .ok()?,
        )
        .ok()?;
    if d.is_positive() {
        c.checked_div(&a).ok()
    } else if d.is_zero() {
        b.neg_val()
            .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
            .ok()
    } else {
        None
    }
}
