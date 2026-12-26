//! Independent verifier for Family D4 Part 2a: misc dispatcher, cubic
//! `x*(A*x^2 + B) = 0`, and factored radical equations/inequalities.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Domain, Expr, FuncKind, Interval, RelOp,
    Root, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{decode_param_constraints, region_witnesses_tcb};
use super::v43_param_ext_verify_parta::v_ans_match;
use super::v43_param_ext_verify_parta_log::{
    is_parta_log_problem, v_check_0param_log, v_check_parta_log,
};
use super::v43_param_ext_verify_parta_trig::{
    is_parta_trig_problem, v_check_0param_trig, v_check_parta_trig,
};
use super::v43_param_ext_verify_util::{
    v_as_i64, v_certified_roots, v_diff_expr, v_mp_to_uni, v_rat_expr,
};

pub(super) fn is_parta_misc_problem(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    is_parta_log_problem(prob, var, param)
        || is_parta_trig_problem(prob, var, param)
        || v_parse_cubic_x_quad(prob, var, param).is_some()
        || v_parse_lin_sqrt_ineq(prob, var, param).is_some()
        || v_parse_lin_sqrt_shift(prob, var, param).is_some()
}

pub(super) fn v_check_parta_misc(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    v_check_parta_log(ctx, var, param)
        .or_else(|| v_check_parta_trig(ctx, var, param))
        .or_else(|| v_check_cubic_x_quad(ctx, var, param))
        .or_else(|| v_check_lin_sqrt_ineq(ctx, var, param))
        .or_else(|| v_check_lin_sqrt_shift_eq(ctx, var, param))
}

pub(super) fn v_check_0param_misc(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    v_check_0param_log(ctx, var)
        .or_else(|| v_check_0param_trig(ctx, var))
        .or_else(|| v_check_0param_cubic(ctx, var))
        .or_else(|| v_check_0param_sqrt_shift(ctx, var))
}

fn v_parse_cubic_x_quad(
    prob: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff_expr(l, r)).ok()??;
    if mp.degree_in(var) != 3 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    if !cs.get(&2).is_none_or(MultiPoly::is_zero) || !cs.get(&0).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    Some((
        v_mp_to_uni(cs.get(&3)?, param)?,
        v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?,
    ))
}

fn v_check_cubic_x_quad(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (a, b) = v_parse_cubic_x_quad(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let mut extra = v_certified_roots(&a)?;
    extra.extend(v_certified_roots(&b)?);
    let wits = region_witnesses_tcb(&pc, &extra)?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
        let exp = v_expected_cubic_at(&a, &b, pt.a())?;
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_expected_cubic_at(a: &UniPoly, b: &UniPoly, pv: &Rat) -> Option<Answer> {
    let (av, bv) = (a.eval_rat(pv).ok()?, b.eval_rat(pv).ok()?);
    if av.is_zero() && bv.is_zero() {
        return Some(Answer::Identity(Domain::real()));
    }
    if av.is_zero() || bv.is_zero() || !bv.neg_val().checked_div(&av).ok()?.is_positive() {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: Expr::int(0),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    let sr = QuadSurd::from_sqrt_rat(&bv.neg_val().checked_div(&av).ok()?).ok()?;
    let nsr = QuadSurd::from_rat(&Rat::zero()).checked_sub(&sr).ok()?;
    Some(Answer::RootSet {
        roots: vec![
            Root {
                expr: nsr.to_expr(),
                multiplicity: 1,
            },
            Root {
                expr: Expr::int(0),
                multiplicity: 1,
            },
            Root {
                expr: sr.to_expr(),
                multiplicity: 1,
            },
        ],
        completeness: Completeness::Complete,
    })
}

fn v_parse_lin_sqrt_ineq(prob: &Expr, var: &SymbolId, param: &SymbolId) -> Option<(RelOp, Rat)> {
    let Expr::Rel(op @ (RelOp::Le | RelOp::Lt), l, r) = prob else {
        return None;
    };
    if v_as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Mul(fs) = l.as_ref() else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    let (le, sq) = match (&fs[0], &fs[1]) {
        (e, Expr::Func(FuncKind::Sqrt, a)) | (Expr::Func(FuncKind::Sqrt, a), e) if a.len() == 1 => {
            (e, &a[0])
        }
        _ => return None,
    };
    let ru = UniPoly::from_expr(sq, var).ok()??;
    if ru.degree() != Some(1) || !ru.coeff(1).is_one() {
        return None;
    }
    (MultiPoly::from_expr(le).ok()??
        == MultiPoly::var(var.clone())
            .checked_sub(&MultiPoly::var(param.clone()))
            .ok()?)
    .then(|| (*op, ru.coeff(0).neg_val()))
}

fn v_check_lin_sqrt_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (op, d) = v_parse_lin_sqrt_ineq(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let wits = region_witnesses_tcb(&pc, &[QuadSurd::from_rat(&d)])?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::IntervalSignMismatch));
        }
        let exp = match (op, pt.a() <= &d) {
            (RelOp::Le, true) => Answer::RootSet {
                roots: vec![Root {
                    expr: v_rat_expr(&d),
                    multiplicity: 1,
                }],
                completeness: Completeness::Complete,
            },
            (RelOp::Le, false) => Answer::IntervalSet {
                var: var.clone(),
                intervals: vec![
                    Interval::new(
                        Bound::closed(v_rat_expr(&d)),
                        Bound::closed(v_rat_expr(pt.a())),
                    )
                    .ok()?,
                ],
            },
            (RelOp::Lt, true) => Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            (RelOp::Lt, false) => Answer::IntervalSet {
                var: var.clone(),
                intervals: vec![
                    Interval::new(Bound::open(v_rat_expr(&d)), Bound::open(v_rat_expr(pt.a())))
                        .ok()?,
                ],
            },
            _ => return None,
        };
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::IntervalSignMismatch));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_parse_lin_sqrt_shift(prob: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    if v_as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Mul(fs) = l.as_ref() else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    let (le, se) = if fs[0].free_symbols().contains(param) && !fs[1].free_symbols().contains(param)
    {
        (&fs[0], &fs[1])
    } else if fs[1].free_symbols().contains(param) && !fs[0].free_symbols().contains(param) {
        (&fs[1], &fs[0])
    } else {
        return None;
    };
    if MultiPoly::from_expr(le).ok()??
        != MultiPoly::var(var.clone())
            .checked_sub(&MultiPoly::var(param.clone()))
            .ok()?
    {
        return None;
    }
    let ss = SymbolId::new("__vsq");
    let su = UniPoly::from_expr(
        &v_rep_atom(
            se,
            &Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(var.clone())]),
            &Expr::Symbol(ss.clone()),
        ),
        &ss,
    )
    .ok()??;
    if su.degree() != Some(1) {
        return None;
    }
    let c = su.coeff(0).neg_val().checked_div(&su.coeff(1)).ok()?;
    (!c.is_negative()).then(|| c.checked_mul(&c).ok()).flatten()
}

fn v_check_lin_sqrt_shift_eq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let c2 = v_parse_lin_sqrt_shift(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let wits = region_witnesses_tcb(
        &pc,
        &[QuadSurd::from_rat(&Rat::zero()), QuadSurd::from_rat(&c2)],
    )?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
        let exp = if pt.a().is_negative() || pt.a() == &c2 {
            Answer::RootSet {
                roots: vec![Root {
                    expr: v_rat_expr(&c2),
                    multiplicity: 1,
                }],
                completeness: Completeness::Complete,
            }
        } else {
            Answer::RootSet {
                roots: vec![
                    Root {
                        expr: v_rat_expr(pt.a()),
                        multiplicity: 1,
                    },
                    Root {
                        expr: v_rat_expr(&c2),
                        multiplicity: 1,
                    },
                ],
                completeness: Completeness::Complete,
            }
        };
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_check_0param_cubic(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(RelOp::Eq, l, r) = ctx.original_problem else {
        return None;
    };
    let u = UniPoly::from_expr(&v_diff_expr(l, r), var).ok()??;
    if u.is_zero() {
        return Some(if matches!(ctx.answer?, Answer::Identity(_)) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    if u.degree() != Some(1) && u.degree() != Some(3) {
        return None;
    }
    if !u.coeff(0).is_zero() || (u.degree() == Some(3) && !u.coeff(2).is_zero()) {
        return None;
    }
    let roots: Vec<Root> = v_certified_roots(&u)?
        .into_iter()
        .map(|s| Root {
            expr: s.to_expr(),
            multiplicity: 1,
        })
        .collect();
    let exp = Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    };
    Some(if v_ans_match(ctx.answer?, &exp, None) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    })
}

fn v_check_0param_sqrt_shift(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (lin_r, c2) = v_parse_0param_sqrt_shift(ctx.original_problem, var)?;
    let mut rs = vec![Root {
        expr: v_rat_expr(&c2),
        multiplicity: 1,
    }];
    if !lin_r.is_negative() && lin_r != c2 {
        rs.push(Root {
            expr: v_rat_expr(&lin_r),
            multiplicity: 1,
        });
    }
    let exp = Answer::RootSet {
        roots: rs,
        completeness: Completeness::Complete,
    };
    Some(if v_ans_match(ctx.answer?, &exp, None) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    })
}

fn v_parse_0param_sqrt_shift(prob: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    if v_as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Mul(fs) = l.as_ref() else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    let sx = Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(var.clone())]);
    let ss = SymbolId::new("__z0sq");
    let (lin_u, sq_u) = match (
        UniPoly::from_expr(&fs[0], var).ok().flatten(),
        UniPoly::from_expr(&fs[1], var).ok().flatten(),
    ) {
        (Some(lu), None) => (
            lu,
            UniPoly::from_expr(&v_rep_atom(&fs[1], &sx, &Expr::Symbol(ss.clone())), &ss).ok()??,
        ),
        (None, Some(lu)) => (
            lu,
            UniPoly::from_expr(&v_rep_atom(&fs[0], &sx, &Expr::Symbol(ss.clone())), &ss).ok()??,
        ),
        _ => return None,
    };
    if lin_u.degree() != Some(1) || sq_u.degree() != Some(1) {
        return None;
    }
    let c = sq_u.coeff(0).neg_val().checked_div(&sq_u.coeff(1)).ok()?;
    if c.is_negative() {
        return None;
    }
    let c2 = c.checked_mul(&c).ok()?;
    let lin_r = lin_u.coeff(0).neg_val().checked_div(&lin_u.coeff(1)).ok()?;
    Some((lin_r, c2))
}

pub(super) fn v_rep_atom(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| v_rep_atom(i, from, to)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| v_rep_atom(i, from, to)).collect()),
        Expr::Pow(b, p) => Expr::pow(v_rep_atom(b, from, to), v_rep_atom(p, from, to)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|i| v_rep_atom(i, from, to)).collect()),
        _ => e.clone(),
    }
}
