//! Independent verifier for Family D4 Part 1a: dispatch, sum of nonnegative
//! terms = 0, and shared answer-matching helpers.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, ConditionalBranch, Confidence, Endpoint, Expr, FuncKind,
    Interval, MathConst, Obligation, PeriodicFamily, RelOp, Root, Step, StepKind, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::obligations::{VerificationContext, target_symbol};
use super::super::param_verify::check_partition_ctx;
use super::v43_param_ext_verify_match::{
    decode_param_constraints, expr_equiv_ext, periodic_match_tcb, region_witnesses_tcb,
    roots_match_tcb,
};
use super::v43_param_ext_verify_parta_exp::{
    is_exp_quad_irrat, v_check_0param_exp, v_check_exp_quad_irrat,
};
use super::v43_param_ext_verify_parta_misc::{
    is_parta_misc_problem, v_check_0param_misc, v_check_parta_misc,
};
use super::v43_param_ext_verify_util::{
    v_as_i64, v_as_rat, v_exact_poly_sqrt, v_rat_expr, v_subst,
};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
    {
        return None;
    }
    if matches!(step.obligation, Obligation::ParametricCaseSplit) {
        return verify_top_parta_split(ctx);
    }
    verify_parta_branch_or_uniform(ctx)
}

pub(super) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Option<VerifyFailure>> {
    let last = branch.steps.last()?;
    if last.rule.as_str() != "param_v43_quad_case"
        || last.kind != StepKind::Conclusion
        || last.before != last.after
    {
        return None;
    }
    verify_parta_branch_or_uniform(ctx).map(Result::err)
}

fn verify_top_parta_split(
    ctx: &VerificationContext<'_>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let var = target_symbol(ctx, ctx.original_problem)?;
    let param = detect_param(ctx.original_problem, &var)?;
    let is_ours = is_sum_nonneg(ctx.original_problem, &var, &param)
        || is_exp_quad_irrat(ctx.original_problem, &var, &param)
        || is_parta_misc_problem(ctx.original_problem, &var, &param);
    if !is_ours {
        return None;
    }
    Some(match check_partition_ctx(ctx) {
        Some(f) => Err(f),
        None => Ok(Confidence::Proved),
    })
}

fn verify_parta_branch_or_uniform(
    ctx: &VerificationContext<'_>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let var = target_symbol(ctx, ctx.original_problem)?;
    if let Some(p) = detect_param(ctx.original_problem, &var) {
        return v_check_sum_nonneg(ctx, &var, &p)
            .or_else(|| v_check_exp_quad_irrat(ctx, &var, &p))
            .or_else(|| v_check_parta_misc(ctx, &var, &p));
    }
    v_check_0param_branch(ctx, &var)
}

pub(super) fn detect_param(problem: &Expr, var: &SymbolId) -> Option<SymbolId> {
    let mut syms = problem.free_symbols();
    syms.remove(var);
    (syms.len() == 1).then(|| syms.into_iter().next()).flatten()
}

struct VNonneg {
    zero_at: Option<Rat>,
    is_sqrt: bool,
    a: Rat,
    b: Rat,
}

fn is_sum_nonneg(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    v_parse_sum_nonneg(prob, var, param).is_some()
}

fn v_parse_sum_nonneg(prob: &Expr, var: &SymbolId, param: &SymbolId) -> Option<(VNonneg, VNonneg)> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    let sum_e = if v_as_i64(r) == Some(0) {
        l.as_ref()
    } else if v_as_i64(l) == Some(0) {
        r.as_ref()
    } else {
        return None;
    };
    let Expr::Add(ts) = sum_e else { return None };
    if ts.len() != 2 {
        return None;
    }
    Some((
        v_parse_nn_term(&ts[0], var, param)?,
        v_parse_nn_term(&ts[1], var, param)?,
    ))
}

fn v_parse_nn_term(t: &Expr, var: &SymbolId, param: &SymbolId) -> Option<VNonneg> {
    let (ce, ae) = match t {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _) => (None, t),
        Expr::Mul(fs) if fs.len() == 2 => {
            if matches!(&fs[1], Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _)) {
                (Some(&fs[0]), &fs[1])
            } else if matches!(&fs[0], Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _)) {
                (Some(&fs[1]), &fs[0])
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let zero_at = match ce {
        None => None,
        Some(e) => {
            let u = UniPoly::from_expr(e, param).ok()??;
            if u.degree() == Some(0) && u.coeff(0).is_positive() {
                None
            } else if u.degree() == Some(2) && u.leading_coeff()?.is_positive() {
                let q = v_exact_poly_sqrt(&u)?;
                (q.degree() == Some(1))
                    .then(|| q.coeff(0).neg_val().checked_div(&q.coeff(1)).ok())
                    .flatten()
            } else {
                return None;
            }
        }
    };
    let (is_sqrt, inner) = match ae {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (true, &a[0]),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (false, &a[0]),
        _ => return None,
    };
    let u = UniPoly::from_expr(inner, var).ok()??;
    (u.degree() == Some(1)).then(|| VNonneg {
        zero_at,
        is_sqrt,
        a: u.coeff(1),
        b: u.coeff(0),
    })
}

fn v_check_sum_nonneg(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (t0, t1) = v_parse_sum_nonneg(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let extra: Vec<QuadSurd> = [t0.zero_at.as_ref(), t1.zero_at.as_ref()]
        .into_iter()
        .flatten()
        .map(QuadSurd::from_rat)
        .collect();
    let wits = region_witnesses_tcb(&pc, &extra)?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !pt.b().is_zero() {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
        let exp = v_expected_nonneg(
            &t0,
            &t1,
            t0.zero_at.as_ref() != Some(pt.a()),
            t1.zero_at.as_ref() != Some(pt.a()),
        )?;
        if !v_ans_match(claimed, &exp, Some((param, pt.a()))) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_expected_nonneg(t0: &VNonneg, t1: &VNonneg, a0: bool, a1: bool) -> Option<Answer> {
    let mut req: Option<Rat> = None;
    for (act, t) in [(a0, t0), (a1, t1)] {
        if act {
            let r = t.b.neg_val().checked_div(&t.a).ok()?;
            if req.as_ref().is_some_and(|p| *p != r) {
                return Some(Answer::NoSolution {
                    base_set: BaseSet::Real,
                });
            }
            req = Some(r);
        }
    }
    let r = req?;
    for t in [t0, t1] {
        if t.is_sqrt
            && t.a
                .checked_mul(&r)
                .ok()?
                .checked_add(&t.b)
                .ok()?
                .is_negative()
        {
            return Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            });
        }
    }
    Some(Answer::RootSet {
        roots: vec![Root {
            expr: v_rat_expr(&r),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    })
}

fn v_check_0param_branch(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some((t0, t1)) = v_parse_sum_nonneg_0param(ctx.original_problem, var) {
        let exp = v_expected_nonneg(&t0, &t1, t0.zero_at.is_none(), t1.zero_at.is_none())?;
        return Some(if v_ans_match(ctx.answer?, &exp, None) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    if let Some(res) = v_check_0param_exp(ctx, var) {
        return Some(res);
    }
    v_check_0param_misc(ctx, var)
}

fn v_parse_sum_nonneg_0param(prob: &Expr, var: &SymbolId) -> Option<(VNonneg, VNonneg)> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    let sum_e = if v_as_i64(r) == Some(0) {
        l.as_ref()
    } else if v_as_i64(l) == Some(0) {
        r.as_ref()
    } else {
        return None;
    };
    let Expr::Add(ts) = sum_e else { return None };
    if ts.len() != 2 {
        return None;
    }
    Some((
        v_parse_nn_0param_term(&ts[0], var)?,
        v_parse_nn_0param_term(&ts[1], var)?,
    ))
}

fn v_parse_nn_0param_term(t: &Expr, var: &SymbolId) -> Option<VNonneg> {
    let (zf, ae) = match t {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _) => (false, t),
        Expr::Mul(fs) if fs.len() == 2 => {
            if matches!(&fs[1], Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _)) {
                (v_as_rat(&fs[0])?.is_zero(), &fs[1])
            } else if matches!(&fs[0], Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _)) {
                (v_as_rat(&fs[1])?.is_zero(), &fs[0])
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let (is_sqrt, inner) = match ae {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (true, &a[0]),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (false, &a[0]),
        _ => return None,
    };
    let u = UniPoly::from_expr(inner, var).ok()??;
    (u.degree() == Some(1)).then(|| VNonneg {
        zero_at: zf.then(Rat::zero),
        is_sqrt,
        a: u.coeff(1),
        b: u.coeff(0),
    })
}

pub(super) fn v_ans_match(
    claimed: &Answer,
    expected: &Answer,
    sub: Option<(&SymbolId, &Rat)>,
) -> bool {
    match sub {
        Some((p, r)) => v_ans_match_surd(claimed, expected, p, &QuadSurd::from_rat(r)),
        None => v_ans_eq_raw(claimed, expected),
    }
}

pub(super) fn v_ans_match_surd(
    claimed: &Answer,
    expected: &Answer,
    param: &SymbolId,
    pv: &QuadSurd,
) -> bool {
    let sub_claimed = v_subst_answer_expr(claimed, param, &pv.to_expr());
    v_ans_eq_raw(&sub_claimed, expected)
}

fn v_subst_answer_expr(ans: &Answer, param: &SymbolId, pe: &Expr) -> Answer {
    match ans {
        Answer::RootSet {
            roots,
            completeness,
        } => Answer::RootSet {
            roots: roots
                .iter()
                .map(|r| Root {
                    expr: v_subst(&r.expr, param, pe),
                    multiplicity: r.multiplicity,
                })
                .collect(),
            completeness: *completeness,
        },
        Answer::IntervalSet { var, intervals } => Answer::IntervalSet {
            var: var.clone(),
            intervals: intervals
                .iter()
                .filter_map(|iv| {
                    Interval::new(
                        v_subst_bound(iv.lower(), param, pe),
                        v_subst_bound(iv.upper(), param, pe),
                    )
                    .ok()
                })
                .collect(),
        },
        Answer::PeriodicSet {
            var,
            families,
            completeness,
        } => Answer::PeriodicSet {
            var: var.clone(),
            families: families
                .iter()
                .map(|f| PeriodicFamily {
                    base: v_subst(&f.base, param, pe),
                    period: v_subst(&f.period, param, pe),
                    param: f.param.clone(),
                })
                .collect(),
            completeness: *completeness,
        },
        other => other.clone(),
    }
}

fn v_subst_bound(b: &Bound, param: &SymbolId, pe: &Expr) -> Bound {
    match b.endpoint() {
        Endpoint::NegInf => Bound::neg_inf(),
        Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(e) if b.is_inclusive() => Bound::closed(v_subst(e, param, pe)),
        Endpoint::Finite(e) => Bound::open(v_subst(e, param, pe)),
    }
}

fn v_ans_eq_raw(a: &Answer, b: &Answer) -> bool {
    match (a, b) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        )
        | (Answer::Identity(_), Answer::Identity(_)) => true,
        (Answer::RootSet { roots: r1, .. }, Answer::RootSet { roots: r2, .. }) => {
            roots_match_tcb(r1, r2)
        }
        (
            Answer::PeriodicSet {
                var: v1,
                families: f1,
                ..
            },
            Answer::PeriodicSet {
                var: v2,
                families: f2,
                ..
            },
        ) => v1 == v2 && periodic_match_tcb(f1, f2),
        (
            Answer::IntervalSet {
                var: v1,
                intervals: i1,
            },
            Answer::IntervalSet {
                var: v2,
                intervals: i2,
            },
        ) => {
            v1 == v2
                && i1.len() == i2.len()
                && i1.iter().zip(i2).all(|(x, y)| {
                    x.lower().is_inclusive() == y.lower().is_inclusive()
                        && x.upper().is_inclusive() == y.upper().is_inclusive()
                        && v_ep_eq(x.lower().endpoint(), y.lower().endpoint())
                        && v_ep_eq(x.upper().endpoint(), y.upper().endpoint())
                })
        }
        _ => false,
    }
}

fn v_ep_eq(a: &Endpoint, b: &Endpoint) -> bool {
    match (a, b) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(x), Endpoint::Finite(y)) => expr_equiv_ext(x, y),
        _ => false,
    }
}

pub(super) fn v_pi_quarter(neg: bool) -> Option<Expr> {
    let q = Rat::new(Int::from_i64(if neg { -1 } else { 1 }), Int::from_i64(4)).ok()?;
    Some(Expr::mul(vec![v_rat_expr(&q), Expr::Const(MathConst::Pi)]))
}
