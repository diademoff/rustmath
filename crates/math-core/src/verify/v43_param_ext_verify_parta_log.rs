//! Independent verifier for Family D4 Part 2b: power-base and rational-base
//! parametric logarithmic equations and inequalities.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Expr, FuncKind, Interval, RelOp, Root,
    SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{decode_param_constraints, region_witnesses_tcb};
use super::v43_param_ext_verify_parta::v_ans_match;
use super::v43_param_ext_verify_util::{
    v_as_i64, v_as_rat, v_certified_roots, v_mp_to_uni, v_rat_expr,
};

pub(super) fn is_parta_log_problem(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    v_parse_power_base_log(prob, var, param).is_some()
        || v_parse_rat_base_log_quad(prob, var, param).is_some()
}

pub(super) fn v_check_parta_log(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    v_check_power_base_log(ctx, var, param).or_else(|| v_check_rat_base_log_quad(ctx, var, param))
}

pub(super) fn v_check_0param_log(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    v_check_0param_power_log(ctx, var).or_else(|| v_check_0param_log_quad(ctx, var))
}

fn v_parse_power_base_log(
    prob: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Vec<Rat>, Vec<UniPoly>)> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    let (be, pe, qe) = v_extract_sqrt_log(l, r).or_else(|| v_extract_sqrt_log(r, l))?;
    let (pu, qu) = (
        UniPoly::from_expr(&pe, var).ok()??,
        UniPoly::from_expr(&qe, var).ok()??,
    );
    let bmp = MultiPoly::from_expr(&be).ok()??;
    let cands: Vec<Rat> = v_certified_roots(&pu.checked_sub(&qu).ok()?)?
        .into_iter()
        .filter_map(|s| {
            (s.b().is_zero() && pu.eval_rat(s.a()).ok()?.is_positive()).then(|| s.a().clone())
        })
        .collect();
    let mut b_us = Vec::with_capacity(cands.len());
    for r in &cands {
        b_us.push(v_mp_to_uni(
            &bmp.substitute_var(var, &MultiPoly::constant(r.clone()))
                .ok()?,
            param,
        )?);
    }
    Some((cands, b_us))
}

fn v_extract_sqrt_log(sq: &Expr, tw: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Func(FuncKind::Log, la) = sq else {
        return None;
    };
    let Expr::Func(FuncKind::Sqrt, sa) = la.get(1)? else {
        return None;
    };
    let [be] = sa.as_slice() else { return None };
    let Expr::Mul(ms) = tw else { return None };
    if ms.len() != 2 {
        return None;
    }
    let le = match (v_as_i64(&ms[0]), &ms[1], &ms[0], v_as_i64(&ms[1])) {
        (Some(2), e, _, _) | (_, _, e, Some(2)) => e,
        _ => return None,
    };
    let Expr::Func(FuncKind::Log, ra) = le else {
        return None;
    };
    (ra.len() == 2 && ra[1] == *be).then(|| (be.clone(), la[0].clone(), ra[0].clone()))
}

fn v_check_power_base_log(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (cands, b_us) = v_parse_power_base_log(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let mut extra = Vec::new();
    for bu in &b_us {
        extra.extend(v_certified_roots(bu)?);
        extra.extend(v_certified_roots(&bu.checked_sub(&UniPoly::one()).ok()?)?);
    }
    let wits = region_witnesses_tcb(&pc, &extra)?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
        let kept: Vec<Root> = cands
            .iter()
            .zip(&b_us)
            .filter_map(|(r, bu)| {
                let bv = bu.eval_rat(pt.a()).ok()?;
                (bv.is_positive() && !bv.is_one()).then(|| Root {
                    expr: v_rat_expr(r),
                    multiplicity: 1,
                })
            })
            .collect();
        let exp = if kept.is_empty() {
            Answer::NoSolution {
                base_set: BaseSet::Real,
            }
        } else {
            Answer::RootSet {
                roots: kept,
                completeness: Completeness::Complete,
            }
        };
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_parse_rat_base_log_quad(
    prob: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(RelOp, Rat, UniPoly, UniPoly)> {
    let Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r) = prob else {
        return None;
    };
    if v_as_i64(r) != Some(1) {
        return None;
    }
    let Expr::Func(FuncKind::Log, args) = l.as_ref() else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let au = UniPoly::from_expr(&args[0], var).ok()??;
    if au.degree() != Some(2)
        || !au.coeff(2).is_one()
        || !au.coeff(1).is_zero()
        || au.coeff(0) <= Rat::one()
    {
        return None;
    }
    let (bn, bd) = extract_multivar_rational(&args[1]).ok()??;
    Some((
        *op,
        au.coeff(0),
        v_mp_to_uni(&bn, param)?,
        v_mp_to_uni(&bd, param)?,
    ))
}

fn v_check_rat_base_log_quad(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (op, c_val, bn, bd) = v_parse_rat_base_log_quad(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let bmc = bn.checked_sub(&bd.checked_scale(&c_val).ok()?).ok()?;
    let mut extra = Vec::new();
    for cp in [&bn, &bd, &bn.checked_sub(&bd).ok()?, &bmc] {
        extra.extend(v_certified_roots(cp)?);
    }
    let wits = region_witnesses_tcb(&pc, &extra)?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::IntervalSignMismatch));
        }
        let exp = v_expected_log_quad(var, op, &c_val, &bn, &bd, pt.a())?;
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::IntervalSignMismatch));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_expected_log_quad(
    var: &SymbolId,
    op: RelOp,
    c_val: &Rat,
    bn: &UniPoly,
    bd: &UniPoly,
    pv: &Rat,
) -> Option<Answer> {
    let (vn, vd) = (bn.eval_rat(pv).ok()?, bd.eval_rat(pv).ok()?);
    if vd.is_zero() {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    let bv = vn.checked_div(&vd).ok()?;
    if bv <= Rat::one() {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    let gap = bv.checked_sub(c_val).ok()?;
    if gap.is_negative() || (gap.is_zero() && op == RelOp::Ge) {
        return Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::all_reals()],
        });
    }
    if gap.is_zero() {
        return Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![
                Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).ok()?,
                Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?,
            ],
        });
    }
    let sg = QuadSurd::from_sqrt_rat(&gap).ok()?;
    let nsg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&sg).ok()?;
    let (lb, hb) = if op == RelOp::Gt {
        (Bound::open(nsg.to_expr()), Bound::open(sg.to_expr()))
    } else {
        (Bound::closed(nsg.to_expr()), Bound::closed(sg.to_expr()))
    };
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: vec![
            Interval::new(Bound::neg_inf(), lb).ok()?,
            Interval::new(hb, Bound::pos_inf()).ok()?,
        ],
    })
}

fn v_check_0param_power_log(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(RelOp::Eq, l, r) = ctx.original_problem else {
        return None;
    };
    let (be, pe, qe) = v_extract_sqrt_log(l, r).or_else(|| v_extract_sqrt_log(r, l))?;
    let (pu, qu, bu) = (
        UniPoly::from_expr(&pe, var).ok()??,
        UniPoly::from_expr(&qe, var).ok()??,
        UniPoly::from_expr(&be, var).ok()??,
    );
    let kept: Vec<Root> = v_certified_roots(&pu.checked_sub(&qu).ok()?)?
        .into_iter()
        .filter_map(|s| {
            if !s.b().is_zero() || !pu.eval_rat(s.a()).ok()?.is_positive() {
                return None;
            }
            let bv = bu.eval_rat(s.a()).ok()?;
            (bv.is_positive() && !bv.is_one()).then(|| Root {
                expr: v_rat_expr(s.a()),
                multiplicity: 1,
            })
        })
        .collect();
    let exp = if kept.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::RootSet {
            roots: kept,
            completeness: Completeness::Complete,
        }
    };
    Some(if v_ans_match(ctx.answer?, &exp, None) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    })
}

fn v_check_0param_log_quad(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r) = ctx.original_problem else {
        return None;
    };
    if v_as_i64(r) != Some(1) {
        return None;
    }
    let Expr::Func(FuncKind::Log, args) = l.as_ref() else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let au = UniPoly::from_expr(&args[0], var).ok()??;
    if au.degree() != Some(2)
        || !au.coeff(2).is_one()
        || !au.coeff(1).is_zero()
        || au.coeff(0) <= Rat::one()
    {
        return None;
    }
    let exp = match v_as_rat(&args[1]) {
        None => Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Some(bv) if bv <= Rat::one() => Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Some(bv) if bv == au.coeff(0) && *op == RelOp::Gt => Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![
                Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).ok()?,
                Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?,
            ],
        },
        Some(bv) if bv <= au.coeff(0) => Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::all_reals()],
        },
        _ => return None,
    };
    Some(if v_ans_match(ctx.answer?, &exp, None) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}
