//! Independent verifier for Family D4 Part 2c: reducible parametric
//! trigonometric equations (`tan`-quadratic and `sin(2x)` cubic-sum).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, PeriodicFamily, RelOp,
    SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{decode_param_constraints, region_witnesses_tcb};
use super::v43_param_ext_verify_parta::{v_ans_match, v_ans_match_surd, v_pi_quarter};
use super::v43_param_ext_verify_parta_misc::v_rep_atom;
use super::v43_param_ext_verify_util::{v_certified_roots, v_rat_expr};

pub(super) fn is_parta_trig_problem(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    is_tan_quad_trig(prob, var, param) || is_sin2x_cube_trig(prob, var, param)
}

pub(super) fn v_check_parta_trig(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    v_check_tan_quad_trig(ctx, var, param).or_else(|| v_check_sin2x_cube_trig(ctx, var, param))
}

fn is_tan_quad_trig(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return false;
    };
    v_match_tan_quad(l, r, var, param) || v_match_tan_quad(r, l, var, param)
}

fn v_match_tan_quad(lhs: &Expr, rhs: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    if !v_is_cos2_over_1ps2(lhs, var) {
        return false;
    }
    let tx = Expr::func(FuncKind::Tan, vec![Expr::Symbol(var.clone())]);
    let ts = SymbolId::new("__vt");
    let Ok(Some(rmp)) = MultiPoly::from_expr(&v_rep_atom(rhs, &tx, &Expr::Symbol(ts.clone())))
    else {
        return false;
    };
    Some(rmp)
        == MultiPoly::var(param.clone())
            .checked_sub(&MultiPoly::one())
            .ok()
            .and_then(|d| d.checked_mul(&MultiPoly::var(ts)).ok())
}

fn v_is_cos2_over_1ps2(e: &Expr, var: &SymbolId) -> bool {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let s2x = Expr::func(FuncKind::Sin, vec![Expr::mul(vec![Expr::int(2), x])]);
    let (ss, s2s) = (SymbolId::new("__vs"), SymbolId::new("__vs2"));
    let sw = v_rep_atom(
        &v_rep_atom(e, &s2x, &Expr::Symbol(s2s.clone())),
        &sx,
        &Expr::Symbol(ss.clone()),
    );
    let Ok(Some((n, d))) = extract_multivar_rational(&sw) else {
        return false;
    };
    let en = MultiPoly::var(ss)
        .checked_pow(2)
        .ok()
        .and_then(|p| p.checked_scale(&Rat::from_i64(2)).ok())
        .and_then(|p| MultiPoly::one().checked_sub(&p).ok());
    Some(n) == en && Some(d) == MultiPoly::one().checked_add(&MultiPoly::var(s2s)).ok()
}

fn v_check_tan_quad_trig(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !is_tan_quad_trig(ctx.original_problem, var, param) {
        return None;
    }
    let disc = UniPoly::from_coeffs(vec![Rat::from_i64(-4), Rat::from_i64(4), Rat::one()]).ok()?;
    let mut extra = v_certified_roots(&disc)?;
    extra.push(QuadSurd::from_rat(&Rat::one()));
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let wits = region_witnesses_tcb(&pc, &extra)?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        let Some(exp) = v_expected_tan_quad_at(var, &disc, pt) else {
            return Some(Err(VerifyFailure::NonZeroResidual));
        };
        if !v_ans_match_surd(claimed, &exp, param, pt) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_expected_tan_quad_at(var: &SymbolId, disc: &UniPoly, pt: &QuadSurd) -> Option<Answer> {
    let one = QuadSurd::from_rat(&Rat::one());
    if *pt == one {
        return None;
    }
    let dv = disc.eval_surd(pt).ok()?;
    let pi = Expr::Const(MathConst::Pi);
    let mk_fam = |tv: &QuadSurd| PeriodicFamily {
        base: Expr::func(FuncKind::Atan, vec![tv.to_expr()]),
        period: pi.clone(),
        param: SymbolId::new("k"),
    };
    match dv.sign_real().ok()? {
        Ordering::Less => Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        Ordering::Equal => {
            let den = pt
                .checked_sub(&one)
                .ok()?
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
            let tv = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(pt)
                .ok()?
                .checked_div(&den)
                .ok()?;
            Some(Answer::PeriodicSet {
                var: var.clone(),
                families: vec![mk_fam(&tv)],
                completeness: Completeness::Complete,
            })
        }
        Ordering::Greater => {
            if !dv.b().is_zero() {
                return None;
            }
            let sd = QuadSurd::from_sqrt_rat(dv.a()).ok()?;
            let den = pt
                .checked_sub(&one)
                .ok()?
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
            let np = QuadSurd::from_rat(&Rat::zero()).checked_sub(pt).ok()?;
            let t1 = np.checked_sub(&sd).ok()?.checked_div(&den).ok()?;
            let t2 = np.checked_add(&sd).ok()?.checked_div(&den).ok()?;
            Some(Answer::PeriodicSet {
                var: var.clone(),
                families: vec![mk_fam(&t1), mk_fam(&t2)],
                completeness: Completeness::Complete,
            })
        }
    }
}

fn is_sin2x_cube_trig(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return false;
    };
    v_match_sin2x_cube(l, r, var, param) || v_match_sin2x_cube(r, l, var, param)
}

fn v_match_sin2x_cube(lhs: &Expr, rhs: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cx = Expr::func(FuncKind::Cos, vec![x.clone()]);
    let s2x = Expr::func(FuncKind::Sin, vec![Expr::mul(vec![Expr::int(2), x])]);
    let (ss, cs, s2s) = (
        SymbolId::new("__vms"),
        SymbolId::new("__vmc"),
        SymbolId::new("__vms2"),
    );
    let rep = |e: &Expr| {
        v_rep_atom(
            &v_rep_atom(
                &v_rep_atom(e, &s2x, &Expr::Symbol(s2s.clone())),
                &sx,
                &Expr::Symbol(ss.clone()),
            ),
            &cx,
            &Expr::Symbol(cs.clone()),
        )
    };
    let (Ok(Some(lmp)), Ok(Some(rmp))) = (
        MultiPoly::from_expr(&rep(lhs)),
        MultiPoly::from_expr(&rep(rhs)),
    ) else {
        return false;
    };
    let (sp, cp) = (MultiPoly::var(ss), MultiPoly::var(cs));
    let el = sp
        .checked_add(&cp)
        .ok()
        .and_then(|sum| MultiPoly::var(s2s).checked_mul(&sum).ok());
    let er = sp
        .checked_pow(3)
        .ok()
        .and_then(|s3| {
            cp.checked_pow(3)
                .ok()
                .and_then(|c3| s3.checked_add(&c3).ok())
        })
        .and_then(|sum| MultiPoly::var(param.clone()).checked_mul(&sum).ok());
    Some(lmp) == el && Some(rmp) == er
}

fn v_check_sin2x_cube_trig(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    if !is_sin2x_cube_trig(ctx.original_problem, var, param) {
        return None;
    }
    let lo = Rat::new(Int::from_i64(-2), Int::from_i64(3)).ok()?;
    let hi = Rat::from_i64(2);
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let wits = region_witnesses_tcb(&pc, &[QuadSurd::from_rat(&lo), QuadSurd::from_rat(&hi)])?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
        let exp = v_expected_sin2x_cube_at(var, pt.a(), &lo, &hi)?;
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_expected_sin2x_cube_at(var: &SymbolId, a: &Rat, lo: &Rat, hi: &Rat) -> Option<Answer> {
    let pi = Expr::Const(MathConst::Pi);
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let mk = |base: Expr| PeriodicFamily {
        base,
        period: pi.clone(),
        param: SymbolId::new("k"),
    };
    let base_fam = mk(v_pi_quarter(true)?);
    let families = if a <= lo || a > hi {
        vec![base_fam]
    } else if a == hi {
        vec![base_fam, mk(v_pi_quarter(false)?)]
    } else {
        let rv = a
            .checked_mul(&Rat::from_i64(2))
            .ok()?
            .checked_div(&a.checked_add(&Rat::from_i64(2)).ok()?)
            .ok()?;
        let h_as = Expr::mul(vec![
            v_rat_expr(&half),
            Expr::func(FuncKind::Asin, vec![v_rat_expr(&rv)]),
        ]);
        let c_as = Expr::add(vec![
            Expr::mul(vec![v_rat_expr(&half), pi.clone()]),
            Expr::mul(vec![Expr::int(-1), h_as.clone()]),
        ]);
        vec![base_fam, mk(h_as), mk(c_as)]
    };
    Some(Answer::PeriodicSet {
        var: var.clone(),
        families,
        completeness: Completeness::Complete,
    })
}

pub(super) fn v_check_0param_trig(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(RelOp::Eq, l, r) = ctx.original_problem else {
        return None;
    };
    let pi = Expr::Const(MathConst::Pi);
    let mk = |base: Expr| PeriodicFamily {
        base,
        period: pi.clone(),
        param: SymbolId::new("k"),
    };
    let families = if (v_is_cos2_over_1ps2(l, var) && v_is_zero_tan(r, var))
        || (v_is_cos2_over_1ps2(r, var) && v_is_zero_tan(l, var))
    {
        vec![mk(v_pi_quarter(false)?)]
    } else if v_match_sin2x_cube_const2(l, r, var) || v_match_sin2x_cube_const2(r, l, var) {
        vec![mk(v_pi_quarter(true)?), mk(v_pi_quarter(false)?)]
    } else {
        return None;
    };
    let exp = Answer::PeriodicSet {
        var: var.clone(),
        families,
        completeness: Completeness::Complete,
    };
    Some(if v_ans_match(ctx.answer?, &exp, None) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    })
}

fn v_is_zero_tan(e: &Expr, var: &SymbolId) -> bool {
    let ts = SymbolId::new("__z0t");
    MultiPoly::from_expr(&v_rep_atom(
        e,
        &Expr::func(FuncKind::Tan, vec![Expr::Symbol(var.clone())]),
        &Expr::Symbol(ts),
    ))
    .ok()
    .flatten()
    .is_some_and(|m| m.is_zero())
}

fn v_match_sin2x_cube_const2(lhs: &Expr, rhs: &Expr, var: &SymbolId) -> bool {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cx = Expr::func(FuncKind::Cos, vec![x.clone()]);
    let s2x = Expr::func(FuncKind::Sin, vec![Expr::mul(vec![Expr::int(2), x])]);
    let (ss, cs, s2s) = (
        SymbolId::new("__c2s"),
        SymbolId::new("__c2c"),
        SymbolId::new("__c2s2"),
    );
    let rep = |e: &Expr| {
        v_rep_atom(
            &v_rep_atom(
                &v_rep_atom(e, &s2x, &Expr::Symbol(s2s.clone())),
                &sx,
                &Expr::Symbol(ss.clone()),
            ),
            &cx,
            &Expr::Symbol(cs.clone()),
        )
    };
    let (Ok(Some(lmp)), Ok(Some(rmp))) = (
        MultiPoly::from_expr(&rep(lhs)),
        MultiPoly::from_expr(&rep(rhs)),
    ) else {
        return false;
    };
    let (sp, cp) = (MultiPoly::var(ss), MultiPoly::var(cs));
    let el = sp
        .checked_add(&cp)
        .ok()
        .and_then(|s| MultiPoly::var(s2s).checked_mul(&s).ok());
    let er = sp
        .checked_pow(3)
        .ok()
        .and_then(|s3| {
            cp.checked_pow(3)
                .ok()
                .and_then(|c3| s3.checked_add(&c3).ok())
        })
        .and_then(|s| s.checked_scale(&Rat::from_i64(2)).ok());
    Some(lmp) == el && Some(rmp) == er
}
