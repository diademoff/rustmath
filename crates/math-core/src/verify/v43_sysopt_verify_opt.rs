//! Independent TCB verifier for Family C1 (part 1): O1 (trig+linear on `[a,b]`),
//! O2 (convex radical), O3 (weighted AM-GM power), O4 (2D `abs` LP dual),
//! O9 (`min2`/`max2` ineq), and O10 (`set_list` argopt).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Confidence, Endpoint, Expr, FuncKind, Interval, Obligation, RelOp, Step,
    StepKind, SymbolId, VerifyFailure,
};

use crate::num::{Int, Rat};

use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::sturm;
use super::common::{
    v_cmp, v_const_eq, v_const_rat, v_diff, v_func_args, v_intersect_ivs, v_intervals_equal,
    v_rat_expr, v_sub_one, v_union_ivs,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum VOptKind {
    Min,
    Max,
    ArgMin,
    ArgMax,
}

impl VOptKind {
    pub(super) fn from_name(s: &str) -> Option<Self> {
        match s {
            "opt_min" => Some(Self::Min),
            "opt_max" => Some(Self::Max),
            "opt_argmin" => Some(Self::ArgMin),
            "opt_argmax" => Some(Self::ArgMax),
            _ => None,
        }
    }
    pub(super) fn is_min(self) -> bool {
        matches!(self, Self::Min | Self::ArgMin)
    }
    pub(super) fn is_arg(self) -> bool {
        matches!(self, Self::ArgMin | Self::ArgMax)
    }
}

/// Checks Family C1 (part 1) optimization and `min2`/`max2` inequality steps.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if let Some(res) = check_minmax2_ineq(ctx, step) {
        return Some(res);
    }
    if step.obligation != Obligation::ExprIdentity || step.before != *ctx.original_problem {
        return None;
    }
    let Some(Answer::Expr(ans)) = ctx.answer else {
        return None;
    };
    if ans != &step.after {
        return None;
    }
    if check_set_list_argopt(ctx.original_problem, ans)
        || super::opt_univar_v::check_trig_linear_opt(ctx.original_problem, ans, &step.args)
        || super::opt_univar_v::check_convex_sqrt_opt(ctx.original_problem, ans, &step.args)
        || super::opt_bound_v::check_amgm_pow_opt(ctx.original_problem, ans, &step.args)
        || super::opt_bound_v::check_abs_2d_opt(ctx.original_problem, ans, &step.args)
    {
        return Some(Ok(Confidence::Proved));
    }
    None
}

fn check_minmax2_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op, l, r) = ctx.original_problem else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (is_min, [a, b], [c, d]) = if let (Some(la), Some(ra)) =
        (v_func_args(l, "min2", 2), v_func_args(r, "min2", 2))
    {
        (true, [&la[0], &la[1]], [&ra[0], &ra[1]])
    } else if let (Some(la), Some(ra)) = (v_func_args(l, "max2", 2), v_func_args(r, "max2", 2)) {
        (false, [&la[0], &la[1]], [&ra[0], &ra[1]])
    } else {
        return None;
    };
    if step.kind != StepKind::Conclusion || step.before != step.after {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let claimed_ivs: Vec<Interval> = match ctx.answer {
        Some(Answer::IntervalSet { var: av, intervals }) if av == &var => intervals.clone(),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => Vec::new(),
        _ => return Some(Err(VerifyFailure::IntervalSignMismatch)),
    };
    let ok = verify_minmax2_ivs(&var, *op, is_min, [a, b, c, d], &claimed_ivs);
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn verify_minmax2_ivs(
    var: &SymbolId,
    op: RelOp,
    is_min: bool,
    exprs: [&Expr; 4],
    claimed: &[Interval],
) -> bool {
    let [a, b, c, d] = exprs;
    let mut polys = Vec::with_capacity(4);
    for (x, y) in [(a, c), (a, d), (b, c), (b, d)] {
        let Ok(Some(p)) = UniPoly::from_expr(&v_diff(x, y), var) else {
            return false;
        };
        polys.push(p);
    }
    let Some(expected_crits) = collect_minmax2_crits(&polys, var, claimed) else {
        return false;
    };
    let iv_for = |p: &UniPoly| sign_chart_from_roots(p, var, op, &expected_crits);
    let left_or = (is_min && matches!(op, RelOp::Lt | RelOp::Le))
        || (!is_min && matches!(op, RelOp::Gt | RelOp::Ge));
    let (Some(i_ac), Some(i_ad), Some(i_bc), Some(i_bd)) = (
        iv_for(&polys[0]),
        iv_for(&polys[1]),
        iv_for(&polys[2]),
        iv_for(&polys[3]),
    ) else {
        return false;
    };
    let (Some(b1), Some(b2)) = (
        if left_or {
            v_intersect_ivs(&i_ac, &i_ad)
        } else {
            v_intersect_ivs(&i_ac, &i_bc)
        },
        if left_or {
            v_intersect_ivs(&i_bc, &i_bd)
        } else {
            v_intersect_ivs(&i_ad, &i_bd)
        },
    ) else {
        return false;
    };
    let mut comb = b1;
    comb.extend(b2);
    v_union_ivs(comb).is_some_and(|exp| v_intervals_equal(claimed, &exp))
}

fn collect_minmax2_crits(
    polys: &[UniPoly],
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Vec<Expr>> {
    let mut crit: Vec<Expr> = Vec::new();
    for iv in claimed {
        for ep in [iv.lower().endpoint(), iv.upper().endpoint()] {
            if let Endpoint::Finite(e) = ep {
                if !e.free_symbols().is_empty() {
                    return None;
                }
                if !crit.iter().any(|p| v_const_eq(p, e)) {
                    crit.push(e.clone());
                }
            }
        }
    }
    let mut expected_crits: Vec<Expr> = Vec::new();
    for p in polys {
        for r in collect_verified_roots(p, var, &crit)? {
            if !expected_crits.iter().any(|e| v_const_eq(e, &r)) {
                expected_crits.push(r);
            }
        }
    }
    for i in 0..expected_crits.len() {
        for j in (i + 1)..expected_crits.len() {
            if v_cmp(&expected_crits[i], &expected_crits[j]) == Some(Ordering::Greater) {
                expected_crits.swap(i, j);
            }
        }
    }
    Some(expected_crits)
}

fn collect_verified_roots(p: &UniPoly, var: &SymbolId, hint: &[Expr]) -> Option<Vec<Expr>> {
    if p.is_zero() || p.degree() == Some(0) {
        return Some(Vec::new());
    }
    let count = sturm::real_root_count(p).ok()?;
    let pe = p.to_expr(var);
    let mut found = Vec::new();
    for c in hint {
        if v_const_eq(&v_sub_one(&pe, var, c), &Expr::int(0))
            && !found.iter().any(|x| v_const_eq(x, c))
        {
            found.push(c.clone());
        }
    }
    if found.len() == count {
        return Some(found);
    }
    if matches!(p.degree(), Some(1 | 2)) {
        let a = if p.degree() == Some(2) {
            p.coeff(2)
        } else {
            Rat::zero()
        };
        let rts = super::common::v_quad_roots_rat(&a, &p.coeff(1), &p.coeff(0))?;
        if rts.len() == count {
            return Some(rts);
        }
    }
    for r in rational_root_candidates(p) {
        let re = v_rat_expr(&r);
        if p.eval_rat(&r).is_ok_and(|v| v.is_zero()) && !found.iter().any(|x| v_const_eq(x, &re)) {
            found.push(re);
        }
    }
    deflate_quad_roots(p, &mut found)?;
    (found.len() == count).then_some(found)
}

fn deflate_quad_roots(p: &UniPoly, found: &mut Vec<Expr>) -> Option<()> {
    let mut rem = p.clone();
    for r in found.iter() {
        if let Some(rr) = v_const_rat(r) {
            let lin = UniPoly::from_coeffs(vec![rr.neg_val(), Rat::one()]).ok()?;
            while !rem.is_zero() && rem.eval_rat(&rr).is_ok_and(|v| v.is_zero()) {
                rem = rem.checked_div_rem(&lin).ok()?.0;
            }
        }
    }
    if rem.degree() == Some(2) {
        for r in super::common::v_quad_roots_rat(&rem.coeff(2), &rem.coeff(1), &rem.coeff(0))? {
            if !found.iter().any(|x| v_const_eq(x, &r)) {
                found.push(r);
            }
        }
    }
    Some(())
}

fn rational_root_candidates(p: &UniPoly) -> Vec<Rat> {
    let Ok((_, ints)) = p.primitive_int_coeffs() else {
        return Vec::new();
    };
    let (Some(c0), Some(cn)) = (
        ints.first().and_then(|v| v.to_i64()),
        ints.last().and_then(|v| v.to_i64()),
    ) else {
        return Vec::new();
    };
    let mut out = vec![Rat::zero()];
    let p_divs = small_divisors(c0.abs());
    let q_divs = small_divisors(cn.abs());
    let mut seen = BTreeSet::new();
    for pd in &p_divs {
        for qd in &q_divs {
            for s in [-1i64, 1i64] {
                if let Ok(r) = Rat::new(Int::from_i64(s * pd), Int::from_i64(*qd))
                    && seen.insert(r.clone())
                {
                    out.push(r);
                }
            }
        }
    }
    out
}

fn small_divisors(n: i64) -> Vec<i64> {
    if n == 0 || n > 10_000 {
        return vec![1];
    }
    let mut out = Vec::new();
    let mut d = 1i64;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            if d * d != n {
                out.push(n / d);
            }
        }
        d += 1;
    }
    out
}

fn sign_chart_from_roots(
    p: &UniPoly,
    var: &SymbolId,
    op: RelOp,
    all_pts: &[Expr],
) -> Option<Vec<Interval>> {
    let pe = p.to_expr(var);
    let mut out = Vec::new();
    let n = all_pts.len();
    for idx in 0..=n {
        let sample = chart_sample_pt(idx, all_pts);
        let ord = v_cmp(&v_sub_one(&pe, var, &sample), &Expr::int(0))?;
        let ok = match op {
            RelOp::Lt | RelOp::Le => ord == Ordering::Less,
            RelOp::Gt | RelOp::Ge => ord == Ordering::Greater,
            _ => false,
        };
        if ok {
            let lo = if idx == 0 {
                crate::ast::Bound::neg_inf()
            } else {
                crate::ast::Bound::open(all_pts[idx - 1].clone())
            };
            let hi = if idx == n {
                crate::ast::Bound::pos_inf()
            } else {
                crate::ast::Bound::open(all_pts[idx].clone())
            };
            out.push(Interval::new(lo, hi).ok()?);
        }
    }
    if matches!(op, RelOp::Le | RelOp::Ge) {
        for pt in all_pts {
            let ord = v_cmp(&v_sub_one(&pe, var, pt), &Expr::int(0))?;
            let ok = (op == RelOp::Le && ord != Ordering::Greater)
                || (op == RelOp::Ge && ord != Ordering::Less);
            if ok {
                out.push(Interval::point(pt.clone()));
            }
        }
    }
    v_union_ivs(out)
}

fn chart_sample_pt(idx: usize, all_pts: &[Expr]) -> Expr {
    let n = all_pts.len();
    if n == 0 {
        Expr::int(0)
    } else if idx == 0 {
        Expr::add(vec![all_pts[0].clone(), Expr::int(-1)])
    } else if idx == n {
        Expr::add(vec![all_pts[n - 1].clone(), Expr::int(1)])
    } else {
        Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![all_pts[idx - 1].clone(), all_pts[idx].clone()]),
        ])
    }
}

fn check_set_list_argopt(problem: &Expr, claimed: &Expr) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    let [
        Expr::FuncCall {
            name: sn,
            order: 0,
            args: items,
        },
    ] = args.as_slice()
    else {
        return false;
    };
    if sn.as_str() != "set_list" || items.len() < 2 {
        return false;
    }
    if items.iter().any(|e| !e.free_symbols().is_empty()) {
        return false;
    }
    let mut best = &items[0];
    for it in &items[1..] {
        let Some(ord) = v_cmp_ext(it, best) else {
            return false;
        };
        if (kind.is_min() && ord == Ordering::Less) || (!kind.is_min() && ord == Ordering::Greater)
        {
            best = it;
        }
    }
    best == claimed || v_const_eq(best, claimed)
}

pub(super) fn v_cmp_ext(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if let Some(ord) = v_cmp(lhs, rhs) {
        return Some(ord);
    }
    if let (Some(a), Some(b)) = (v_as_log_n_plus_1(lhs), v_as_log_n_plus_1(rhs)) {
        return Some(b.cmp(&a));
    }
    None
}

fn v_as_log_n_plus_1(e: &Expr) -> Option<Rat> {
    let Expr::Func(FuncKind::Log, args) = e else {
        return None;
    };
    let [arg, base] = args.as_slice() else {
        return None;
    };
    let b = v_const_rat(base)?;
    let a = v_const_rat(arg)?;
    (b > Rat::one() && a == b.checked_add(&Rat::one()).ok()?).then_some(b)
}
