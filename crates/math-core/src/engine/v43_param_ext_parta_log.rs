//! Family D4 (logarithmic): Power-base log equations and rational-base log quadratic inequalities.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Expr, FuncKind, Interval, MethodId, RelOp, Report, Root,
    Solution, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{
    build_merged_1d_rat_branches, finalize_conditional, finalize_uniform,
};
use super::v43_param_ext_util::{
    as_i64, certified_uni_roots, clean_expr, mp_to_uni, poly_ratio_expr, rat_expr,
};

pub(super) fn try_parta_log(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    try_power_base_log_eq(problem, var, param)
        .or_else(|| try_rat_base_log_quad_ineq(problem, var, param))
}

fn try_power_base_log_eq(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    let (base_e, p_e, q_e) =
        extract_sqrt_base_log_pair(l, r).or_else(|| extract_sqrt_base_log_pair(r, l))?;
    let p_u = UniPoly::from_expr(&p_e, var).ok()??;
    let q_u = UniPoly::from_expr(&q_e, var).ok()??;
    let b_mp = MultiPoly::from_expr(&base_e).ok()??;
    let cands: Vec<Rat> = certified_uni_roots(&p_u.checked_sub(&q_u).ok()?)?
        .into_iter()
        .filter_map(|s| {
            (s.b().is_zero() && p_u.eval_rat(s.a()).ok()?.is_positive()).then(|| s.a().clone())
        })
        .collect();
    if cands.is_empty() {
        let ans = Answer::NoSolution {
            base_set: BaseSet::Real,
        };
        return finalize_uniform(
            problem,
            vec![var.clone()],
            ans,
            MethodId::ParametricStandard,
        );
    }
    let (b_us, crit) = collect_log_base_crits(&b_mp, var, param, &cands)?;
    let branches = build_merged_1d_rat_branches(param, &crit, "param_v43_quad_case", |pv| {
        power_log_ans_at(&cands, &b_us, pv)
    })?;
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::ParametricStandard,
        branches,
    )
}

fn power_log_ans_at(cands: &[Rat], b_us: &[UniPoly], pv: &Rat) -> Option<Answer> {
    let mut kept = Vec::new();
    for (r, bu) in cands.iter().zip(b_us) {
        let bv = bu.eval_rat(pv).ok()?;
        if bv.is_positive() && !bv.is_one() {
            kept.push(Root {
                expr: rat_expr(r),
                multiplicity: 1,
            });
        }
    }
    Some(if kept.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::RootSet {
            roots: kept,
            completeness: Completeness::Complete,
        }
    })
}

fn collect_log_base_crits(
    b_mp: &MultiPoly,
    var: &SymbolId,
    param: &SymbolId,
    cands: &[Rat],
) -> Option<(Vec<UniPoly>, Vec<Rat>)> {
    let mut b_us = Vec::with_capacity(cands.len());
    let mut crit = Vec::new();
    for r in cands {
        let bu = mp_to_uni(
            &b_mp
                .substitute_var(var, &MultiPoly::constant(r.clone()))
                .ok()?,
            param,
        )?;
        for s in certified_uni_roots(&bu)?
            .into_iter()
            .chain(certified_uni_roots(&bu.checked_sub(&UniPoly::one()).ok()?)?)
        {
            if !s.b().is_zero() {
                return None;
            }
            crit.push(s.a().clone());
        }
        b_us.push(bu);
    }
    crit.sort();
    crit.dedup();
    (crit.len() <= 6).then_some((b_us, crit))
}

fn extract_sqrt_base_log_pair(sqrt_side: &Expr, two_side: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Func(FuncKind::Log, l_args) = sqrt_side else {
        return None;
    };
    let Expr::Func(FuncKind::Sqrt, sq_args) = l_args.get(1)? else {
        return None;
    };
    let [base_e] = sq_args.as_slice() else {
        return None;
    };
    let Expr::Mul(ms) = two_side else { return None };
    if ms.len() != 2 {
        return None;
    }
    let log_e = match (as_i64(&ms[0]), &ms[1], &ms[0], as_i64(&ms[1])) {
        (Some(2), e, _, _) | (_, _, e, Some(2)) => e,
        _ => return None,
    };
    let Expr::Func(FuncKind::Log, r_args) = log_e else {
        return None;
    };
    (r_args.len() == 2 && r_args[1] == *base_e)
        .then(|| (base_e.clone(), l_args[0].clone(), r_args[0].clone()))
}

fn try_rat_base_log_quad_ineq(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (op, c_val, bn, bd) = parse_rat_base_log_quad(problem, var, param)?;
    let b_minus_c = bn.checked_sub(&bd.checked_scale(&c_val).ok()?).ok()?;
    let b_minus_1 = bn.checked_sub(&bd).ok()?;
    let mut crit = Vec::new();
    for cp in [&bn, &bd, &b_minus_1, &b_minus_c] {
        for s in certified_uni_roots(cp)? {
            if !s.b().is_zero() {
                return None;
            }
            crit.push(s.a().clone());
        }
    }
    crit.sort();
    crit.dedup();
    let rad_e = clean_expr(Expr::func(
        FuncKind::Sqrt,
        vec![poly_ratio_expr(&b_minus_c, &bd, param)?],
    ));
    let neg_rad = clean_expr(Expr::mul(vec![Expr::int(-1), rad_e.clone()]));
    let strict = op == RelOp::Gt;
    let branches = build_merged_1d_rat_branches(param, &crit, "param_v43_quad_case", |pv| {
        log_quad_ineq_ans(var, &bn, &bd, &c_val, &neg_rad, &rad_e, strict, pv)
    })?;
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::InequalityParametric,
        branches,
    )
}

fn parse_rat_base_log_quad(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(RelOp, Rat, UniPoly, UniPoly)> {
    let Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r) = problem else {
        return None;
    };
    if as_i64(r) != Some(1) {
        return None;
    }
    let Expr::Func(FuncKind::Log, args) = l.as_ref() else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let arg_u = UniPoly::from_expr(&args[0], var).ok()??;
    if arg_u.degree() != Some(2)
        || !arg_u.coeff(2).is_one()
        || !arg_u.coeff(1).is_zero()
        || arg_u.coeff(0) <= Rat::one()
    {
        return None;
    }
    let (b_num, b_den) = extract_multivar_rational(&args[1]).ok()??;
    let (bn, bd) = (mp_to_uni(&b_num, param)?, mp_to_uni(&b_den, param)?);
    if bn.degree().unwrap_or(0) > 1 || bd.degree().unwrap_or(0) > 1 {
        return None;
    }
    Some((*op, arg_u.coeff(0), bn, bd))
}

#[allow(clippy::too_many_arguments)]
fn log_quad_ineq_ans(
    var: &SymbolId,
    bn: &UniPoly,
    bd: &UniPoly,
    c_val: &Rat,
    neg_rad: &Expr,
    rad_e: &Expr,
    strict: bool,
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
    if gap.is_negative() || (gap.is_zero() && !strict) {
        return Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::all_reals()],
        });
    }
    if gap.is_zero() {
        let ivs = vec![
            Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).ok()?,
            Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?,
        ];
        return Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: ivs,
        });
    }
    let (lb, hb) = if strict {
        (Bound::open(neg_rad.clone()), Bound::open(rad_e.clone()))
    } else {
        (Bound::closed(neg_rad.clone()), Bound::closed(rad_e.clone()))
    };
    let ivs = vec![
        Interval::new(Bound::neg_inf(), lb).ok()?,
        Interval::new(hb, Bound::pos_inf()).ok()?,
    ];
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: ivs,
    })
}
