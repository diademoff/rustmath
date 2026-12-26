//! Independent TCB verification for single outer-logarithm inequalities
//! (`sum(const_logs) + c * log_B(A(x)) op const`) with complex arguments or surd bases.
#![forbid(unsafe_code)]

#[path = "ineq_outer_log_verify_parse.rs"]
mod parse;

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Bound, Condition, Constraint, Domain, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp,
    SymbolId, VerifyFailure,
};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use self::parse::{OuterLogModel, expected_exp_sub, parse_model};
use super::exp_subst_eval::{const_base_primes, eval_const_exp_rat, vec_ratio};
use super::ineq_exp_subst_parse::has_var_exp;
use super::ineq_varbase_verify::assemble_intervals;
use super::ineq_verify::holds;
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, exact_eval, rational_eval, sturm, trig_equiv};

/// Independently verifies a single outer-logarithm inequality against `claimed`.
pub(super) fn check_outer_log_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    let model = parse_model(op, left, right, var, false)?;
    let guarded = ctx.active_domain.constraints.iter().any(|c| {
        matches!(c,
        Constraint::Positive(e) if e == &model.arg
            || eval::eval_diff_is_zero(e, &model.arg)
            || super::exp_subst_common::opaque_diff_is_zero(e, &model.arg))
    });
    if !guarded {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let expected = expected_outer_intervals(&model, var, 0)?;
    let ok = expected.len() == claimed.len()
        && expected.iter().zip(claimed).all(|(e, g)| {
            bound_match(e.lower(), g.lower(), ctx.active_domain)
                && bound_match(e.upper(), g.upper(), ctx.active_domain)
        });
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies that a single outer-logarithm inequality has no real solutions.
pub(crate) fn check_outer_log_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    op != RelOp::Eq
        && parse_model(op, left, right, var, false)
            .and_then(|m| expected_outer_intervals(&m, var, 0))
            .is_some_and(|ivs| ivs.is_empty())
}

fn expected_outer_intervals(
    model: &OuterLogModel,
    var: &SymbolId,
    depth: u8,
) -> Option<Vec<Interval>> {
    let rel_ivs = expected_sub_intervals(model.eff_op, &model.arg, &model.target, var, depth)?;
    if matches!(model.eff_op, RelOp::Gt | RelOp::Ge) {
        return Some(rel_ivs);
    }
    if rel_ivs.is_empty() {
        return Some(Vec::new());
    }
    let dom_ivs = expected_sub_intervals(
        RelOp::Gt,
        &model.arg,
        &QuadSurd::from_rat(&Rat::zero()),
        var,
        depth,
    )?;
    intersect_intervals_ext(&dom_ivs, &rel_ivs)
}

fn expected_sub_intervals(
    op: RelOp,
    lhs: &Expr,
    rhs: &QuadSurd,
    var: &SymbolId,
    depth: u8,
) -> Option<Vec<Interval>> {
    let rhs_e = rhs.to_expr();
    if let Some((num, den)) = rational_eval::univariate_fraction(lhs, &rhs_e, var) {
        let neq = if den.degree().unwrap_or(0) > 0 {
            vec![den.clone()]
        } else {
            Vec::new()
        };
        return eval_factored_poly(op, &[num, den], &neq);
    }
    if !has_neg_pow_var(lhs, var)
        && let Some(ivs) = expected_surd_poly(op, lhs, &rhs_e, var)
    {
        return Some(ivs);
    }
    if let Some(ivs) = expected_abs_sub(op, lhs, rhs, var) {
        return Some(ivs);
    }
    if has_var_exp(lhs, var)
        && rhs.b().is_zero()
        && let Some(ivs) = expected_exp_sub(op, lhs, &rhs_e, var)
    {
        return Some(ivs);
    }
    if depth < 2
        && let Some(inner) = parse_model(op, lhs, &rhs_e, var, true)
    {
        return expected_outer_intervals(&inner, var, depth + 1);
    }
    super::ineq_rad_ext_verify::expected_single_sqrt_intervals(
        &Expr::rel(op, lhs.clone(), rhs_e),
        var,
    )
}

fn has_neg_pow_var(e: &Expr, var: &SymbolId) -> bool {
    matches!(e, Expr::Pow(b, p) if b.free_symbols().contains(var) && matches!(p.as_ref(), Expr::Int(v) if v.is_negative()))
        || e.any_child(|c| has_neg_pow_var(c, var))
}

pub(super) fn cert_roots(poly: &UniPoly, out: &mut Vec<QuadSurd>) -> Option<()> {
    if poly.is_zero() {
        return Some(());
    }
    let rs = roots_of(poly)?;
    (sturm::real_root_count(poly) == Ok(rs.len())).then(|| out.extend(rs))
}

fn scan_crit(
    crit: &[QuadSurd],
    eval_pt: impl Fn(&QuadSurd) -> Option<bool>,
) -> Option<Vec<Interval>> {
    let cell_ok: Vec<bool> = cell_samples(crit)?
        .iter()
        .map(&eval_pt)
        .collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = crit.iter().map(&eval_pt).collect::<Option<_>>()?;
    assemble_intervals(crit, &cell_ok, &pt_ok)
}

pub(super) fn eval_factored_poly(
    op: RelOp,
    factors: &[UniPoly],
    neq: &[UniPoly],
) -> Option<Vec<Interval>> {
    let mut crit = Vec::new();
    for p in factors.iter().chain(neq) {
        cert_roots(p, &mut crit)?;
    }
    let critical = sorted_critical(crit)?;
    scan_crit(&critical, |pt| {
        if neq
            .iter()
            .any(|p| p.eval_surd(pt).ok().and_then(|v| v.sign_real().ok()) == Some(Ordering::Equal))
        {
            return Some(false);
        }
        let mut s = Ordering::Greater;
        for f in factors {
            match f.eval_surd(pt).ok()?.sign_real().ok()? {
                Ordering::Equal => return Some(holds(op, Ordering::Equal)),
                Ordering::Less => s = s.reverse(),
                Ordering::Greater => {}
            }
        }
        Some(holds(op, s))
    })
}

fn solve_deg12_surd_poly(op: RelOp, [c0, c1, c2]: [QuadSurd; 3]) -> Option<Vec<Interval>> {
    let (a, b, c) = (c2, c1, c0);
    if a.is_zero() {
        if b.is_zero() {
            return Some(if holds(op, c.sign_real().ok()?) {
                vec![Interval::all_reals()]
            } else {
                Vec::new()
            });
        }
        let r = c
            .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?
            .checked_div(&b)
            .ok()?;
        return scan_crit(&[r], |pt| {
            let val = b.checked_mul(pt).ok()?.checked_add(&c).ok()?;
            Some(holds(op, val.sign_real().ok()?))
        });
    }
    let four_ac = QuadSurd::from_rat(&Rat::from_i64(4))
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    let disc = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
    (disc.sign_real().ok()? == Ordering::Less).then(|| {
        if holds(op, a.sign_real().ok().unwrap_or(Ordering::Equal)) {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        }
    })
}

fn expected_surd_poly(
    op: RelOp,
    lhs: &Expr,
    rhs_e: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (mut deg_max, mut coeffs) = (0usize, BTreeMap::new());
    for (mono, c) in eval::difference(lhs, rhs_e).ok()?? {
        if mono.len() > 1 || (mono.len() == 1 && !mono.contains_key(var)) {
            return None;
        }
        let d = usize::try_from(*mono.get(var).unwrap_or(&0))
            .ok()
            .filter(|&d| d <= 10)?;
        deg_max = deg_max.max(d);
        coeffs.insert(d, c);
    }
    if coeffs.values().all(|c| c.b().is_zero()) {
        let dense: Vec<Rat> = (0..=deg_max)
            .map(|i| coeffs.get(&i).map_or_else(Rat::zero, |s| s.a().clone()))
            .collect();
        return eval_factored_poly(op, &[UniPoly::from_coeffs(dense).ok()?], &[]);
    }
    if deg_max > 2 {
        return None;
    }
    let get = |k| {
        coeffs
            .get(&k)
            .cloned()
            .unwrap_or_else(|| QuadSurd::from_rat(&Rat::zero()))
    };
    solve_deg12_surd_poly(op, [get(0), get(1), get(2)])
}

fn expected_abs_sub(op: RelOp, lhs: &Expr, rv: &QuadSurd, var: &SymbolId) -> Option<Vec<Interval>> {
    let rhs_e = rv.to_expr();
    let crit_raw = super::ineq_shapes_abs_rat::rational_abs_critical_points(lhs, &rhs_e, var)
        .or_else(|| {
            let mut pts = Vec::new();
            super::ineq_shapes_abs::add_boundaries(lhs, &rhs_e, var, &mut pts);
            let sorted = sorted_critical(pts)?;
            super::ineq_shapes_abs::is_complete(lhs, &rhs_e, var, &sorted).then_some(sorted)
        })?;
    let critical = sorted_critical(crit_raw)?;
    let eval_pt = |pt: &QuadSurd, allow_pole: bool| match exact_eval::eval_at_point(lhs, var, pt) {
        Some(lv) => Some(holds(op, lv.checked_sub(rv).ok()?.sign_real().ok()?)),
        None => (allow_pole && has_zero_denom(lhs, var, pt)).then_some(false),
    };
    let cell_ok: Vec<bool> = cell_samples(&critical)?
        .iter()
        .map(|p| eval_pt(p, false))
        .collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical
        .iter()
        .map(|p| eval_pt(p, true))
        .collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}

fn has_zero_denom(e: &Expr, var: &SymbolId, pt: &QuadSurd) -> bool {
    matches!(e, Expr::Pow(b, p) if matches!(p.as_ref(), Expr::Int(v) if v.is_negative())
        && exact_eval::eval_at_point(b, var, pt).is_some_and(|v| v.is_zero()))
        || e.any_child(|c| has_zero_denom(c, var, pt))
}

pub(super) fn rat_to_i32(r: &Rat) -> Option<i32> {
    r.is_integer()
        .then(|| r.numer().to_i64())
        .flatten()
        .and_then(|n| i32::try_from(n).ok())
}

pub(super) fn surd_pow_int(s: &QuadSurd, exp: i32) -> Option<QuadSurd> {
    let p = (-8..=8)
        .contains(&exp)
        .then(|| s.checked_pow(exp.unsigned_abs()).ok())??;
    if exp >= 0 {
        Some(p)
    } else {
        QuadSurd::from_rat(&Rat::one()).checked_div(&p).ok()
    }
}

pub(super) fn scaled_log(expr: &Expr) -> Option<(Rat, Expr, Expr)> {
    let as_log = |e: &Expr| match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((a[0].clone(), a[1].clone())),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((a[0].clone(), Expr::int(10))),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => {
            Some((a[0].clone(), Expr::Const(MathConst::E)))
        }
        _ => None,
    };
    if let Some((a, b)) = as_log(expr) {
        return Some((Rat::one(), a, b));
    }
    let Expr::Mul(items) = expr else { return None };
    let (mut coeff, mut found) = (Rat::one(), None);
    for item in items {
        if let Some(r) = eval_const_exp_rat(item, 0) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none() {
            found = Some(as_log(item)?);
        } else {
            return None;
        }
    }
    found.map(|(a, b)| (coeff, a, b))
}

fn cmp_endpoint_ext(lhs: &Endpoint, rhs: &Endpoint) -> Option<Ordering> {
    if let Some(ord) = cmp_endpoint(lhs, rhs, &Condition::empty()) {
        return Some(ord);
    }
    let (Endpoint::Finite(a), Endpoint::Finite(b)) = (lhs, rhs) else {
        return None;
    };
    cmp_log_vs_rat(a, b).or_else(|| cmp_log_vs_rat(b, a).map(Ordering::reverse))
}

fn cmp_log_vs_rat(log_e: &Expr, rat_e: &Expr) -> Option<Ordering> {
    let (c, arg_e, base_e) = scaled_log(log_e)?;
    let (arg, r) = (
        exact_eval::constant_expr_value(&arg_e)?,
        eval_const_exp_rat(rat_e, 0)?,
    );
    if c.is_zero() || arg.sign_real().ok()? != Ordering::Greater {
        return None;
    }
    let base_ok = || eval_const_exp_rat(&base_e, 0).filter(|b| b.is_positive() && !b.is_one());
    let (mut ord, lt1) = if r.is_zero() {
        let lt1 =
            !matches!(base_e, Expr::Const(MathConst::E | MathConst::Pi)) && base_ok()? < Rat::one();
        (arg.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok()?, lt1)
    } else {
        let (base, q) = (base_ok()?, r.checked_div(&c).ok()?);
        let o = if arg.b().is_zero() {
            let p = i32::try_from(q.numer().to_i64()?)
                .ok()
                .filter(|k| k.abs() <= 16)?;
            let d = i32::try_from(q.denom().to_i64()?)
                .ok()
                .filter(|k| (1..=12).contains(k))?;
            arg.a().checked_pow(d).ok()?.cmp(&base.checked_pow(p).ok()?)
        } else {
            let m = rat_to_i32(&q.checked_mul(&Rat::from_i64(2)).ok()?)
                .filter(|k| (-16..=16).contains(k))?;
            arg.checked_mul(&arg)
                .ok()?
                .cmp_real(&QuadSurd::from_rat(&base.checked_pow(m).ok()?))
                .ok()?
        };
        (o, base < Rat::one())
    };
    if lt1 {
        ord = ord.reverse();
    }
    Some(if c.is_negative() { ord.reverse() } else { ord })
}

fn intersect_intervals_ext(left: &[Interval], right: &[Interval]) -> Option<Vec<Interval>> {
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while i < left.len() && j < right.len() {
        let (a, b) = (&left[i], &right[j]);
        let lo_ord = cmp_endpoint_ext(a.lower().endpoint(), b.lower().endpoint())?;
        let lo = if lo_ord == Ordering::Greater
            || (lo_ord == Ordering::Equal && !a.lower().is_inclusive())
        {
            a.lower()
        } else {
            b.lower()
        };
        let hi_ord = cmp_endpoint_ext(a.upper().endpoint(), b.upper().endpoint())?;
        let (hi, adv_a) = if hi_ord == Ordering::Less
            || (hi_ord == Ordering::Equal && !a.upper().is_inclusive())
        {
            (a.upper(), true)
        } else {
            (b.upper(), false)
        };
        let span = cmp_endpoint_ext(lo.endpoint(), hi.endpoint())?;
        if span == Ordering::Less
            || (span == Ordering::Equal && lo.is_inclusive() && hi.is_inclusive())
        {
            out.push(Interval::new(lo.clone(), hi.clone()).ok()?);
        }
        if adv_a {
            i += 1;
        } else {
            j += 1;
        }
    }
    Some(out)
}

fn same_scaled_log(ea: &Expr, eb: &Expr) -> bool {
    let (Some((c1, a1, b1)), Some((c2, a2, b2))) = (scaled_log(ea), scaled_log(eb)) else {
        return false;
    };
    let (Some(bp1), Some(bp2)) = (const_base_primes(&b1), const_base_primes(&b2)) else {
        return false;
    };
    let Some(r) = vec_ratio(&bp2, &bp1) else {
        return false;
    };
    if let (Some(ap1), Some(ap2)) = (const_base_primes(&a1), const_base_primes(&a2))
        && let Some(s) = vec_ratio(&ap2, &ap1)
    {
        return c2.checked_mul(&s).ok().and_then(|v| v.checked_div(&r).ok()) == Some(c1);
    }
    c2.checked_div(&r).ok() == Some(c1)
        && exact_eval::constant_expr_value(&a1) == exact_eval::constant_expr_value(&a2)
}

fn bound_match(a: &Bound, b: &Bound, domain: &Domain) -> bool {
    a.is_inclusive() == b.is_inclusive()
        && match (a.endpoint(), b.endpoint()) {
            (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
            (Endpoint::Finite(ea), Endpoint::Finite(eb)) => {
                eval::eval_diff_is_zero(ea, eb)
                    || trig_equiv::equivalent(ea, eb)
                    || super::log_normal::identity_under(ea, eb, domain)
                    || same_scaled_log(ea, eb)
                    || cmp_endpoint_ext(a.endpoint(), b.endpoint()) == Some(Ordering::Equal)
            }
            _ => false,
        }
}
