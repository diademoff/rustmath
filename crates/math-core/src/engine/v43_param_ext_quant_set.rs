//! Family D3 Part 2: Exact `implies_rel` with perfect-square discriminant and `set_subset` rational eq.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_quant_inter::try_set_inter_factored_empty;
use super::v43_param_ext_util::{
    as_rat, between_rat, certified_uni_roots, diff_expr, exact_poly_sqrt, extract_known_roots,
    func_call_args, mp_to_uni, rel_holds, sort_surds, surd_cell_samples,
};

pub(super) fn try_implies_or_subset(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_perfect_sq_implies(input, tv)
        .or_else(|| try_rat_eq_subset(input, tv))
        .or_else(|| try_set_inter_factored_empty(input, tv))
}

fn try_perfect_sq_implies(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [Expr::Symbol(var), imp] = func_call_args(input, "forall_rel", 2)? else {
        return None;
    };
    let [Expr::Rel(a_op, al, ar), con] = func_call_args(imp, "implies_rel", 2)? else {
        return None;
    };
    if con.free_symbols().len() != 1 || !con.free_symbols().contains(var) {
        return None;
    }
    let mut syms = al.free_symbols();
    syms.extend(ar.free_symbols());
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let a_mp = MultiPoly::from_expr(&diff_expr(al, ar)).ok()??;
    if a_mp.degree_in(var) != 2 {
        return None;
    }
    let cs = a_mp.coeffs_in(var);
    let aa = mp_to_uni(cs.get(&2)?, &param)?;
    let bb = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let cc = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    let disc = bb
        .checked_mul(&bb)
        .ok()?
        .checked_sub(
            &aa.checked_mul(&cc)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let s_poly = exact_poly_sqrt(&disc)?;
    let (con_crits, con_holds) = parse_const_x_pred(con, var)?;
    Some((
        param,
        eval_perfect_sq_implies(&aa, &bb, &cc, &s_poly, *a_op, &con_crits, &*con_holds)?,
    ))
}

struct PerfSqQuad<'a> {
    aa: &'a UniPoly,
    bb: &'a UniPoly,
    cc: &'a UniPoly,
    two_a: UniPoly,
    num1: UniPoly,
    num2: UniPoly,
    a_op: RelOp,
}

fn eval_perfect_sq_implies(
    aa: &UniPoly,
    bb: &UniPoly,
    cc: &UniPoly,
    s_poly: &UniPoly,
    a_op: RelOp,
    con_crits: &[QuadSurd],
    con_holds: &dyn Fn(&QuadSurd) -> Option<bool>,
) -> Option<Vec<Interval>> {
    let q = PerfSqQuad {
        aa,
        bb,
        cc,
        two_a: aa.checked_scale(&Rat::from_i64(2)).ok()?,
        num1: bb.checked_neg().ok()?.checked_sub(s_poly).ok()?,
        num2: bb.checked_neg().ok()?.checked_add(s_poly).ok()?,
        a_op,
    };
    let mut crit = certified_uni_roots(aa)?;
    crit.extend(certified_uni_roots(s_poly)?);
    for xc in con_crits {
        if !xc.b().is_zero() {
            return None;
        }
        crit.extend(extract_known_roots(
            &q.num1
                .checked_sub(&q.two_a.checked_scale(xc.a()).ok()?)
                .ok()?,
        )?);
        crit.extend(extract_known_roots(
            &q.num2
                .checked_sub(&q.two_a.checked_scale(xc.a()).ok()?)
                .ok()?,
        )?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let check = |pv: &QuadSurd| perfect_sq_implies_at(&q, con_crits, con_holds, pv);
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn perfect_sq_implies_at(
    q: &PerfSqQuad<'_>,
    con_crits: &[QuadSurd],
    con_holds: &dyn Fn(&QuadSurd) -> Option<bool>,
    pv: &QuadSurd,
) -> Option<bool> {
    let (av, bv, cv) = (
        q.aa.eval_surd(pv).ok()?,
        q.bb.eval_surd(pv).ok()?,
        q.cc.eval_surd(pv).ok()?,
    );
    if av.is_zero() {
        if bv.is_zero() {
            return Some(
                !rel_holds(q.a_op, cv.sign_real().ok()?) || con_all_true(con_crits, con_holds)?,
            );
        }
        let r = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&cv)
            .ok()?
            .checked_div(&bv)
            .ok()?;
        return match q.a_op {
            RelOp::Eq => con_holds(&r),
            _ => Some(false),
        };
    }
    let den = q.two_a.eval_surd(pv).ok()?;
    let (r1, r2) = (
        q.num1.eval_surd(pv).ok()?.checked_div(&den).ok()?,
        q.num2.eval_surd(pv).ok()?.checked_div(&den).ok()?,
    );
    let (lo, hi) = if r1.cmp_real(&r2).ok()? <= Ordering::Equal {
        (r1, r2)
    } else {
        (r2, r1)
    };
    match q.a_op {
        RelOp::Eq => Some(con_holds(&lo)? && con_holds(&hi)?),
        RelOp::Lt | RelOp::Le if av.sign_real().ok()? == Ordering::Greater => {
            if lo.cmp_real(&hi).ok()? == Ordering::Equal {
                return Some(q.a_op == RelOp::Lt || con_holds(&lo)?);
            }
            interval_contained(&lo, &hi, q.a_op == RelOp::Le, con_crits, con_holds)
        }
        _ => None,
    }
}

type ConstXPred = (Vec<QuadSurd>, Box<dyn Fn(&QuadSurd) -> Option<bool>>);

fn parse_const_x_pred(con: &Expr, var: &SymbolId) -> Option<ConstXPred> {
    let Expr::Rel(op, l, r) = con else {
        return None;
    };
    if let (Expr::Func(FuncKind::Abs, a), Some(bound)) = (l.as_ref(), as_rat(r))
        && a.as_slice() == [Expr::Symbol(var.clone())]
        && bound.is_positive()
    {
        let crits = vec![
            QuadSurd::from_rat(&bound.neg_val()),
            QuadSurd::from_rat(&bound),
        ];
        let (op_c, b_s) = (*op, QuadSurd::from_rat(&bound));
        return Some((
            crits,
            Box::new(move |x: &QuadSurd| {
                let ax = if x.sign_real().ok()? == Ordering::Less {
                    QuadSurd::from_rat(&Rat::zero()).checked_sub(x).ok()?
                } else {
                    x.clone()
                };
                Some(rel_holds(op_c, ax.cmp_real(&b_s).ok()?))
            }),
        ));
    }
    let u = UniPoly::from_expr(&diff_expr(l, r), var).ok()??;
    let crits = certified_uni_roots(&u)?;
    let op_c = *op;
    Some((
        crits,
        Box::new(move |x: &QuadSurd| Some(rel_holds(op_c, u.eval_surd(x).ok()?.sign_real().ok()?))),
    ))
}

fn con_all_true(crits: &[QuadSurd], holds: &dyn Fn(&QuadSurd) -> Option<bool>) -> Option<bool> {
    let probes = surd_cell_samples(crits)?;
    for p in crits.iter().chain(probes.iter()) {
        if !holds(p)? {
            return Some(false);
        }
    }
    Some(true)
}

fn interval_contained(
    lo: &QuadSurd,
    hi: &QuadSurd,
    incl: bool,
    con_crits: &[QuadSurd],
    holds: &dyn Fn(&QuadSurd) -> Option<bool>,
) -> Option<bool> {
    let mut pts = vec![lo.clone(), hi.clone()];
    for c in con_crits {
        if c.cmp_real(lo).ok()? == Ordering::Greater && c.cmp_real(hi).ok()? == Ordering::Less {
            pts.push(c.clone());
        }
    }
    let pts = sort_surds(pts)?;
    if incl && (!holds(lo)? || !holds(hi)?) {
        return Some(false);
    }
    for c in &pts[1..pts.len().saturating_sub(1)] {
        if !holds(c)? {
            return Some(false);
        }
    }
    for pair in pts.windows(2) {
        if !holds(&between_rat(&pair[0], &pair[1])?)? {
            return Some(false);
        }
    }
    Some(true)
}

fn try_rat_eq_subset(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, Vec<Interval>)> {
    let [lhs, rhs] = func_call_args(input, "set_subset", 2)? else {
        return None;
    };
    let [Expr::Symbol(var), Expr::Rel(RelOp::Eq, el, er)] = func_call_args(lhs, "set_builder", 2)?
    else {
        return None;
    };
    let (hi_val, hi_incl) = parse_neg_inf_ray(rhs)?;
    let mut syms = el.free_symbols();
    syms.extend(er.free_symbols());
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let (mut red_num, den) = extract_multivar_rational(&diff_expr(el, er)).ok()??;
    if den.degree_in(&param) > 0 {
        return None;
    }
    let poles = certified_uni_roots(&UniPoly::from_expr(&den.to_expr(), var).ok()??)?;
    for pole in &poles {
        if pole.b().is_zero() {
            let fac = MultiPoly::var(var.clone())
                .checked_sub(&MultiPoly::constant(pole.a().clone()))
                .ok()?;
            if let Ok(Some(q)) = red_num.exact_div_by(&fac) {
                red_num = q;
            }
        }
    }
    if red_num.degree_in(var) != 1 {
        return None;
    }
    let cs = red_num.coeffs_in(var);
    let c1 = mp_to_uni(cs.get(&1)?, &param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    Some((
        param,
        eval_rat_eq_subset(&c1, &c0, &poles, &hi_val, hi_incl)?,
    ))
}

fn eval_rat_eq_subset(
    c1: &UniPoly,
    c0: &UniPoly,
    poles: &[QuadSurd],
    hi_val: &Rat,
    hi_incl: bool,
) -> Option<Vec<Interval>> {
    let mut crit_polys = vec![
        c1.clone(),
        c0.clone(),
        c0.checked_add(&c1.checked_scale(hi_val).ok()?).ok()?,
    ];
    for pole in poles {
        if pole.b().is_zero() {
            crit_polys.push(c0.checked_add(&c1.checked_scale(pole.a()).ok()?).ok()?);
        }
    }
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let hi_s = QuadSurd::from_rat(hi_val);
    let check = |pv: &QuadSurd| -> Option<bool> {
        let (v1, v0) = (c1.eval_surd(pv).ok()?, c0.eval_surd(pv).ok()?);
        if v1.is_zero() {
            return Some(!v0.is_zero());
        }
        let r = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&v0)
            .ok()?
            .checked_div(&v1)
            .ok()?;
        if poles
            .iter()
            .any(|p| p.cmp_real(&r).ok() == Some(Ordering::Equal))
        {
            return Some(true);
        }
        let ord = r.cmp_real(&hi_s).ok()?;
        Some(if hi_incl {
            ord != Ordering::Greater
        } else {
            ord == Ordering::Less
        })
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn parse_neg_inf_ray(rhs: &Expr) -> Option<(Rat, bool)> {
    let is_ninf = |e: &Expr| matches!(e, Expr::Mul(xs) if xs.len() == 2 && xs.contains(&Expr::int(-1)) && xs.contains(&Expr::Const(MathConst::Infinity)));
    match (
        func_call_args(rhs, "interval_oc", 2),
        func_call_args(rhs, "interval_oo", 2),
    ) {
        (Some([lo, hi]), None) if is_ninf(lo) => Some((as_rat(hi)?, true)),
        (None, Some([lo, hi])) if is_ninf(lo) => Some((as_rat(hi)?, false)),
        _ => None,
    }
}
