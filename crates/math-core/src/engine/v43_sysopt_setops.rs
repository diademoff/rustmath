//! Set-ops and non-parametric `eval_where` solvers (S1, S2, S3, S5):
//! `angle_vec`, `sum_cond` over `Z ∩ quad([a,b])`, `prod_cond` strict-convex exp,
//! AP linear-combination `eval_where`, quadratic range `eval_where`, and 2D vector intersection.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, MathConst, RelOp, RuleId, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::common::{clean, const_rat, exact_cmp, exact_eq, func_args, rat_expr};

pub(super) enum SetOpAns {
    ExprVal {
        val: Expr,
        rule: RuleId,
    },
    Roots {
        roots: Vec<Expr>,
        degree: u8,
        rule: RuleId,
    },
    RangeIv {
        iv: Interval,
        rule: RuleId,
    },
}

pub(super) fn try_solve_setops(input: &Expr) -> Option<SetOpAns> {
    try_angle_vec(input)
        .or_else(|| try_sum_quad_int(input))
        .or_else(|| try_prod_convex_exp(input))
        .or_else(|| super::setops_ew::try_eval_where_ap(input))
        .or_else(|| super::setops_ew::try_eval_where_quad_range(input))
        .or_else(|| super::setops_ew::try_eval_where_vec_inter(input))
}

/// S1: `angle_vec(tuple_expr(...), tuple_expr(...))`.
fn try_angle_vec(input: &Expr) -> Option<SetOpAns> {
    let [u_e, v_e] = func_args(input, "angle_vec", 2)? else {
        return None;
    };
    let u = parse_rat_tuple(u_e)?;
    let v = parse_rat_tuple(v_e)?;
    if u.len() < 2 || u.len() != v.len() {
        return None;
    }
    let mut dot = Rat::zero();
    let mut nu2 = Rat::zero();
    let mut nv2 = Rat::zero();
    for (ui, vi) in u.iter().zip(&v) {
        dot = dot.checked_add(&ui.checked_mul(vi).ok()?).ok()?;
        nu2 = nu2.checked_add(&ui.checked_mul(ui).ok()?).ok()?;
        nv2 = nv2.checked_add(&vi.checked_mul(vi).ok()?).ok()?;
    }
    if !nu2.is_positive() || !nv2.is_positive() {
        return None;
    }
    let denom = QuadSurd::from_sqrt_rat(&nu2.checked_mul(&nv2).ok()?).ok()?;
    let cos_q = QuadSurd::from_rat(&dot).checked_div(&denom).ok()?;
    let cos_e = clean(&cos_q.to_expr());
    let val = simplify_acos(&cos_e);
    Some(SetOpAns::ExprVal {
        val,
        rule: RuleId::new("param_v43_sys_deriv_expr"),
    })
}

pub(super) fn parse_rat_tuple(e: &Expr) -> Option<Vec<Rat>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = e
    else {
        return None;
    };
    if name.as_str() != "tuple_expr" {
        return None;
    }
    args.iter().map(const_rat).collect()
}

fn simplify_acos(cos_e: &Expr) -> Expr {
    if exact_eq(cos_e, &Expr::int(1)) {
        return Expr::int(0);
    }
    if exact_eq(cos_e, &Expr::int(-1)) {
        return Expr::Const(MathConst::Pi);
    }
    if exact_eq(cos_e, &Expr::int(0)) {
        return Expr::mul(vec![
            rat_expr(&Rat::new(Int::from_i64(1), Int::from_i64(2)).unwrap_or_else(|_| Rat::zero())),
            Expr::Const(MathConst::Pi),
        ]);
    }
    Expr::func(FuncKind::Acos, vec![cos_e.clone()])
}

/// S2: `sum_cond(set_in(y, set_inter(set_Z(0), set_builder(q(x), set_in(x, interval_cc(a,b))))), y)`.
fn try_sum_quad_int(input: &Expr) -> Option<SetOpAns> {
    let [cond, body] = func_args(input, "sum_cond", 2)? else {
        return None;
    };
    let Expr::Symbol(y) = body else { return None };
    let [y_in, inter] = func_args(cond, "set_in", 2)? else {
        return None;
    };
    if !matches!(y_in, Expr::Symbol(s) if s == y) {
        return None;
    }
    let [s1, s2] = func_args(inter, "set_inter", 2)? else {
        return None;
    };
    let builder = if func_args(s1, "set_Z", 1).is_some() {
        s2
    } else if func_args(s2, "set_Z", 1).is_some() {
        s1
    } else {
        return None;
    };
    let [q_expr, dom_e] = func_args(builder, "set_builder", 2)? else {
        return None;
    };
    let [x_e, iv_e] = func_args(dom_e, "set_in", 2)? else {
        return None;
    };
    let Expr::Symbol(x) = x_e else { return None };
    let [lo_e, hi_e] = func_args(iv_e, "interval_cc", 2)? else {
        return None;
    };
    let (lo_r, hi_r) = (const_rat(lo_e)?, const_rat(hi_e)?);
    if lo_r > hi_r {
        return None;
    }
    let (qa, qb, qc) = parse_quad_surd_poly(q_expr, x)?;
    let (min_v, max_v) = quad_surd_range(&qa, &qb, &qc, &lo_r, &hi_r)?;
    let lo_i = ceil_surd_i64(&min_v)?;
    let hi_i = floor_surd_i64(&max_v)?;
    let total = if lo_i > hi_i {
        0i64
    } else if hi_i - lo_i > 10_000 {
        return None;
    } else {
        (lo_i..=hi_i).try_fold(0i64, |acc, k| acc.checked_add(k))?
    };
    Some(SetOpAns::ExprVal {
        val: Expr::int(total),
        rule: RuleId::new("dioph_finite_enumeration"),
    })
}

fn parse_quad_surd_poly(e: &Expr, x: &SymbolId) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut c = [z.clone(), z.clone(), z];
    accum_surd_poly(e, &QuadSurd::from_rat(&Rat::one()), x, &mut c)?;
    Some((c[2].clone(), c[1].clone(), c[0].clone()))
}

fn accum_surd_poly(e: &Expr, scale: &QuadSurd, x: &SymbolId, c: &mut [QuadSurd; 3]) -> Option<()> {
    match e {
        Expr::Add(xs) => {
            for item in xs {
                accum_surd_poly(item, scale, x, c)?;
            }
            Some(())
        }
        Expr::Mul(xs) => {
            let (mut fac, mut deg) = (scale.clone(), 0usize);
            for item in xs {
                if let Some(q) = eval_surd_const(item) {
                    fac = fac.checked_mul(&q).ok()?;
                } else if matches!(item, Expr::Symbol(s) if s == x) {
                    deg += 1;
                } else if let Expr::Pow(b, ex) = item
                    && matches!(b.as_ref(), Expr::Symbol(s) if s == x)
                    && let Some(p) = const_rat(ex)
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
            c[1] = c[1].checked_add(scale).ok()?;
            Some(())
        }
        Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == x) => {
            let p = const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?;
            if !(0..=2).contains(&p) {
                return None;
            }
            let d = usize::try_from(p).ok()?;
            c[d] = c[d].checked_add(scale).ok()?;
            Some(())
        }
        _ => {
            let q = eval_surd_const(e)?;
            c[0] = c[0].checked_add(&scale.checked_mul(&q).ok()?).ok()?;
            Some(())
        }
    }
}

fn eval_surd_const(e: &Expr) -> Option<QuadSurd> {
    if !e.free_symbols().is_empty() {
        return None;
    }
    if let Ok(Some(q)) = QuadSurd::try_from_expr(e) {
        return Some(q);
    }
    if let Expr::Pow(b, ex) = e
        && let Some(k) = const_rat(ex)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
    {
        let base = eval_surd_const(b)?;
        if k == -1 {
            return QuadSurd::from_rat(&Rat::one()).checked_div(&base).ok();
        }
        if (0..=4).contains(&k) {
            return base.checked_pow(u32::try_from(k).ok()?).ok();
        }
    }
    None
}

fn quad_surd_range(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    lo: &Rat,
    hi: &Rat,
) -> Option<(QuadSurd, QuadSurd)> {
    let eval = |x: &QuadSurd| -> Option<QuadSurd> {
        let ax2 = a.checked_mul(&x.checked_mul(x).ok()?).ok()?;
        let bx = b.checked_mul(x).ok()?;
        ax2.checked_add(&bx).ok()?.checked_add(c).ok()
    };
    let (ql, qh) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut cands = vec![eval(&ql)?, eval(&qh)?];
    if !a.is_zero() {
        let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
        let xv = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(b)
            .ok()?
            .checked_div(&two_a)
            .ok()?;
        if xv.cmp_real(&ql).ok()? != Ordering::Less && xv.cmp_real(&qh).ok()? != Ordering::Greater {
            cands.push(eval(&xv)?);
        }
    }
    let (mut mn, mut mx) = (cands[0].clone(), cands[0].clone());
    for v in &cands[1..] {
        if v.cmp_real(&mn).ok()? == Ordering::Less {
            mn = v.clone();
        }
        if v.cmp_real(&mx).ok()? == Ordering::Greater {
            mx = v.clone();
        }
    }
    Some((mn, mx))
}

fn floor_surd_i64(s: &QuadSurd) -> Option<i64> {
    let a = s.a().numer().to_string().parse::<f64>().ok()?
        / s.a().denom().to_string().parse::<f64>().ok()?;
    let b = s.b().numer().to_string().parse::<f64>().ok()?
        / s.b().denom().to_string().parse::<f64>().ok()?;
    let d = s.d().to_string().parse::<f64>().ok()?;
    let val = a + b * d.sqrt();
    if !val.is_finite() || val.abs() > 1e15 {
        return None;
    }
    let est = val.floor() as i64;
    for k in (est - 2)..=(est + 2) {
        let qk = QuadSurd::from_rat(&Rat::from_i64(k));
        let qn = QuadSurd::from_rat(&Rat::from_i64(k + 1));
        if qk.cmp_real(s).ok()? != Ordering::Greater && s.cmp_real(&qn).ok()? == Ordering::Less {
            return Some(k);
        }
    }
    None
}

fn ceil_surd_i64(s: &QuadSurd) -> Option<i64> {
    let f = floor_surd_i64(s)?;
    if QuadSurd::from_rat(&Rat::from_i64(f)).cmp_real(s).ok()? == Ordering::Equal {
        Some(f)
    } else {
        f.checked_add(1)
    }
}

/// S3: `prod_cond(set_builder(set_in(x, set_R(0)), 2*c^P(x) = a^P(x) + b^P(x)), x)` with `a^2+b^2=2c^2`.
fn try_prod_convex_exp(input: &Expr) -> Option<SetOpAns> {
    let [sb, body] = func_args(input, "prod_cond", 2)? else {
        return None;
    };
    let Expr::Symbol(x) = body else { return None };
    let [dom, eq] = func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let [x_in, set_r] = func_args(dom, "set_in", 2)? else {
        return None;
    };
    if !matches!(x_in, Expr::Symbol(s) if s == x) || func_args(set_r, "set_R", 1).is_none() {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (a, b, c, px) = parse_convex_exp_eq(l, r, x)?;
    if exact_cmp(&a, &Expr::int(0)) != Some(Ordering::Greater)
        || exact_cmp(&b, &Expr::int(0)) != Some(Ordering::Greater)
        || exact_cmp(&c, &Expr::int(0)) != Some(Ordering::Greater)
        || exact_eq(&a, &b)
    {
        return None;
    }
    let lhs_sq = Expr::add(vec![Expr::pow(a, Expr::int(2)), Expr::pow(b, Expr::int(2))]);
    let rhs_sq = Expr::mul(vec![Expr::int(2), Expr::pow(c, Expr::int(2))]);
    if !exact_eq(&lhs_sq, &rhs_sq) {
        return None;
    }
    let p0 = px.clone();
    let p2 = px.checked_sub(&UniPoly::constant(Rat::from_i64(2))).ok()?;
    let prod = quad_distinct_root_prod(&p0)?
        .checked_mul(&quad_distinct_root_prod(&p2)?)
        .ok()?;
    Some(SetOpAns::ExprVal {
        val: rat_expr(&prod),
        rule: RuleId::new("param_v43_sys_deriv_expr"),
    })
}

fn parse_convex_exp_eq(l: &Expr, r: &Expr, x: &SymbolId) -> Option<(Expr, Expr, Expr, UniPoly)> {
    for (single, sum) in [(l, r), (r, l)] {
        let Some((c_base, c_exp)) = match_2_pow(single) else {
            continue;
        };
        let Expr::Add(ts) = sum else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Pow(ab, ae), Expr::Pow(bb, be)) = (&ts[0], &ts[1]) else {
            continue;
        };
        if !ab.free_symbols().is_empty()
            || !bb.free_symbols().is_empty()
            || !c_base.free_symbols().is_empty()
        {
            continue;
        }
        let pc = UniPoly::from_expr(&c_exp, x).ok()??;
        let pa = UniPoly::from_expr(ae, x).ok()??;
        let pb = UniPoly::from_expr(be, x).ok()??;
        if pc == pa && pc == pb && pc.degree() == Some(2) {
            return Some((ab.as_ref().clone(), bb.as_ref().clone(), c_base, pc));
        }
    }
    None
}

fn match_2_pow(e: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = e else { return None };
    let (mut c, mut pw) = (Rat::one(), None);
    for it in xs {
        if let Some(r) = const_rat(it) {
            c = c.checked_mul(&r).ok()?;
        } else if pw.is_none()
            && let Expr::Pow(b, ex) = it
        {
            pw = Some((b.as_ref().clone(), ex.as_ref().clone()));
        } else {
            return None;
        }
    }
    (c == Rat::from_i64(2)).then_some(pw).flatten()
}

fn quad_distinct_root_prod(p: &UniPoly) -> Option<Rat> {
    if p.degree() != Some(2) {
        return None;
    }
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    let disc = b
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
    if disc.is_positive() {
        c.checked_div(&a).ok()
    } else if disc.is_zero() {
        b.neg_val()
            .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
            .ok()
    } else {
        None
    }
}
