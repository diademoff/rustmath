//! Independent verifier for Family D3 Part 2a: perfect-square `implies_rel`
//! and rational-equation `set_subset` queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, FuncKind, MathConst, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::{compare_surds, sorted_critical};
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant_inter::verify_set_inter_empty;
use super::v43_param_ext_verify_util::{
    v_as_rat, v_between_rat, v_certified_roots, v_diff_expr, v_exact_poly_sqrt,
    v_extract_known_roots, v_func_args, v_mp_to_uni, v_rat_cell_samples, v_rel_holds,
};

pub(super) fn verify_implies_or_subset(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_perfect_sq_implies(ctx, step)
        .or_else(|| verify_rat_eq_subset(ctx, step))
        .or_else(|| verify_set_inter_empty(ctx, step))
}

struct VPerfectSqData {
    param: SymbolId,
    aop: RelOp,
    aa: UniPoly,
    bb: UniPoly,
    cc: UniPoly,
    sp: UniPoly,
    two_a: UniPoly,
    num1: UniPoly,
    num2: UniPoly,
}

fn verify_perfect_sq_implies(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (var, con, d) = parse_perfect_sq_implies(ctx.original_problem)?;
    let (con_crits, con_holds) = v_parse_const_x_pred(con, &var)?;
    let crit_polys = vec![d.aa.clone(), d.sp.clone()];
    let mut extra_crit = Vec::new();
    for xc in &con_crits {
        if !xc.b().is_zero() {
            return None;
        }
        for num in [&d.num1, &d.num2] {
            let p = num.checked_sub(&d.two_a.checked_scale(xc.a()).ok()?).ok()?;
            extra_crit.extend(v_extract_known_roots(&p)?);
        }
    }
    Some(verify_param_oracle(
        ctx,
        step,
        &d.param,
        false,
        &crit_polys,
        &extra_crit,
        |pv| v_perfect_sq_at(&d, &con_crits, &*con_holds, pv),
    ))
}

fn parse_perfect_sq_implies(problem: &Expr) -> Option<(SymbolId, &Expr, VPerfectSqData)> {
    let [Expr::Symbol(var), imp] = v_func_args(problem, "forall_rel", 2)? else {
        return None;
    };
    let [Expr::Rel(aop, al, ar), con] = v_func_args(imp, "implies_rel", 2)? else {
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
    let amp = MultiPoly::from_expr(&v_diff_expr(al, ar)).ok()??;
    if amp.degree_in(var) != 2 {
        return None;
    }
    let cs = amp.coeffs_in(var);
    let aa = v_mp_to_uni(cs.get(&2)?, &param)?;
    let bb = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let cc = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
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
    let sp = v_exact_poly_sqrt(&disc)?;
    let two_a = aa.checked_scale(&Rat::from_i64(2)).ok()?;
    let nb = bb.checked_neg().ok()?;
    let (num1, num2) = (nb.checked_sub(&sp).ok()?, nb.checked_add(&sp).ok()?);
    Some((
        var.clone(),
        con,
        VPerfectSqData {
            param,
            aop: *aop,
            aa,
            bb,
            cc,
            sp,
            two_a,
            num1,
            num2,
        },
    ))
}

fn v_perfect_sq_at(
    d: &VPerfectSqData,
    con_crits: &[QuadSurd],
    con_holds: &dyn Fn(&QuadSurd) -> Option<bool>,
    pv: &QuadSurd,
) -> Option<bool> {
    let (av, bv, cv) = (
        d.aa.eval_surd(pv).ok()?,
        d.bb.eval_surd(pv).ok()?,
        d.cc.eval_surd(pv).ok()?,
    );
    if av.is_zero() {
        if bv.is_zero() {
            return Some(
                !v_rel_holds(d.aop, cv.sign_real().ok()?) || v_con_all_true(con_crits, con_holds)?,
            );
        }
        let r = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&cv)
            .ok()?
            .checked_div(&bv)
            .ok()?;
        return match d.aop {
            RelOp::Eq => con_holds(&r),
            _ => Some(false),
        };
    }
    let den = d.two_a.eval_surd(pv).ok()?;
    let r1 = d.num1.eval_surd(pv).ok()?.checked_div(&den).ok()?;
    let r2 = d.num2.eval_surd(pv).ok()?.checked_div(&den).ok()?;
    let (lo, hi) = if compare_surds(&r1, &r2)? <= Ordering::Equal {
        (r1, r2)
    } else {
        (r2, r1)
    };
    match d.aop {
        RelOp::Eq => Some(con_holds(&lo)? && con_holds(&hi)?),
        RelOp::Lt | RelOp::Le if av.sign_real().ok()? == Ordering::Greater => {
            if compare_surds(&lo, &hi)? == Ordering::Equal {
                return Some(d.aop == RelOp::Lt || con_holds(&lo)?);
            }
            v_iv_contained(&lo, &hi, d.aop == RelOp::Le, con_crits, con_holds)
        }
        _ => None,
    }
}

type VConstXPred = (Vec<QuadSurd>, Box<dyn Fn(&QuadSurd) -> Option<bool>>);

fn v_parse_const_x_pred(con: &Expr, var: &SymbolId) -> Option<VConstXPred> {
    let Expr::Rel(op, l, r) = con else {
        return None;
    };
    if let (Expr::Func(FuncKind::Abs, a), Some(b)) = (l.as_ref(), v_as_rat(r))
        && a.as_slice() == [Expr::Symbol(var.clone())]
        && b.is_positive()
    {
        let crits = vec![QuadSurd::from_rat(&b.neg_val()), QuadSurd::from_rat(&b)];
        let (opc, bs) = (*op, QuadSurd::from_rat(&b));
        return Some((
            crits,
            Box::new(move |x: &QuadSurd| {
                let ax = if x.sign_real().ok()? == Ordering::Less {
                    QuadSurd::from_rat(&Rat::zero()).checked_sub(x).ok()?
                } else {
                    x.clone()
                };
                Some(v_rel_holds(opc, compare_surds(&ax, &bs)?))
            }),
        ));
    }
    let u = UniPoly::from_expr(&v_diff_expr(l, r), var).ok()??;
    let crits = v_certified_roots(&u)?;
    let opc = *op;
    Some((
        crits,
        Box::new(move |x: &QuadSurd| {
            Some(v_rel_holds(opc, u.eval_surd(x).ok()?.sign_real().ok()?))
        }),
    ))
}

fn v_con_all_true(crits: &[QuadSurd], holds: &dyn Fn(&QuadSurd) -> Option<bool>) -> Option<bool> {
    let probes = v_rat_cell_samples(crits)?;
    for p in crits.iter().chain(probes.iter()) {
        if !holds(p)? {
            return Some(false);
        }
    }
    Some(true)
}

fn v_iv_contained(
    lo: &QuadSurd,
    hi: &QuadSurd,
    incl: bool,
    crits: &[QuadSurd],
    holds: &dyn Fn(&QuadSurd) -> Option<bool>,
) -> Option<bool> {
    let mut pts = vec![lo.clone(), hi.clone()];
    for c in crits {
        if compare_surds(c, lo)? == Ordering::Greater && compare_surds(c, hi)? == Ordering::Less {
            pts.push(c.clone());
        }
    }
    let pts = sorted_critical(pts)?;
    if incl && (!holds(lo)? || !holds(hi)?) {
        return Some(false);
    }
    for c in &pts[1..pts.len().saturating_sub(1)] {
        if !holds(c)? {
            return Some(false);
        }
    }
    for pair in pts.windows(2) {
        if !holds(&v_between_rat(&pair[0], &pair[1])?)? {
            return Some(false);
        }
    }
    Some(true)
}

fn verify_rat_eq_subset(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, hv, hi_i, poles, c1, c0) = parse_rat_eq_subset(ctx.original_problem)?;
    let mut crit_polys = vec![
        c1.clone(),
        c0.clone(),
        c0.checked_add(&c1.checked_scale(&hv).ok()?).ok()?,
    ];
    for p in &poles {
        if p.b().is_zero() {
            crit_polys.push(c0.checked_add(&c1.checked_scale(p.a()).ok()?).ok()?);
        }
    }
    let hs = QuadSurd::from_rat(&hv);
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| {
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
                .any(|p| compare_surds(p, &r) == Some(Ordering::Equal))
            {
                return Some(true);
            }
            let ord = compare_surds(&r, &hs)?;
            Some(if hi_i {
                ord != Ordering::Greater
            } else {
                ord == Ordering::Less
            })
        },
    ))
}

fn parse_rat_eq_subset(
    problem: &Expr,
) -> Option<(SymbolId, Rat, bool, Vec<QuadSurd>, UniPoly, UniPoly)> {
    let [lhs, rhs] = v_func_args(problem, "set_subset", 2)? else {
        return None;
    };
    let [Expr::Symbol(var), Expr::Rel(RelOp::Eq, el, er)] = v_func_args(lhs, "set_builder", 2)?
    else {
        return None;
    };
    let is_ninf = |e: &Expr| matches!(e, Expr::Mul(xs) if xs.len() == 2 && xs.contains(&Expr::int(-1)) && xs.contains(&Expr::Const(MathConst::Infinity)));
    let (hv, hi_i) = match (
        v_func_args(rhs, "interval_oc", 2),
        v_func_args(rhs, "interval_oo", 2),
    ) {
        (Some([lo, hi]), None) if is_ninf(lo) => (v_as_rat(hi)?, true),
        (None, Some([lo, hi])) if is_ninf(lo) => (v_as_rat(hi)?, false),
        _ => return None,
    };
    let mut syms = el.free_symbols();
    syms.extend(er.free_symbols());
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (mut num, den) = extract_multivar_rational(&v_diff_expr(el, er)).ok()??;
    if den.degree_in(&param) > 0 {
        return None;
    }
    let poles = v_certified_roots(&UniPoly::from_expr(&den.to_expr(), var).ok()??)?;
    for p in &poles {
        if p.b().is_zero() {
            let fac = MultiPoly::var(var.clone())
                .checked_sub(&MultiPoly::constant(p.a().clone()))
                .ok()?;
            if let Ok(Some(q)) = num.exact_div_by(&fac) {
                num = q;
            }
        }
    }
    if num.degree_in(var) != 1 {
        return None;
    }
    let cs = num.coeffs_in(var);
    let c1 = v_mp_to_uni(cs.get(&1)?, &param)?;
    let c0 = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    Some((param, hv, hi_i, poles, c1, c0))
}
