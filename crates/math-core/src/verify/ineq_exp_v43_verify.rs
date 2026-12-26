//! Independent TCB verifier for v4.3 extended exponential inequalities:
//! 1. Rational-in-`b^x` inequalities `R(b^x) op 0` with symbolic `log_b(r)` endpoints.
//! 2. Homogeneous multi-base `a*p^{2u(x)} + b*(pq)^{u(x)} + c*q^{2u(x)} op 0`.
//! 3. Factorable mixed poly-exp inequalities `(alpha*b^x + beta)*Q(x) op 0`.
#![forbid(unsafe_code)]

#[path = "ineq_exp_v43_verify_factored.rs"]
mod factored;
#[path = "ineq_exp_v43_verify_homog.rs"]
mod homog;
#[path = "ineq_exp_v43_verify_pv.rs"]
mod pv;
#[path = "ineq_exp_v43_verify_rat.rs"]
mod rat;

use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{const_base_primes, eval_const_exp_rat, scale_vec, vec_to_const_rat};
use super::ineq_exp_subst_parse::{PrimeVec, has_var_exp};
use super::interval_scan::{rel_parts, roots_of};
use super::obligations::VerificationContext;
use super::{eval, exact_eval, log_normal, sturm};
use crate::ast::{
    Bound, Constraint, Domain, Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use core::cmp::Ordering;

pub(super) type RatFrac = (UniPoly, UniPoly);

pub(super) struct ReqGuards {
    pub(super) neq: Vec<Expr>,
    pub(super) nonneg: Vec<Expr>,
}

pub(super) struct FactoredModel {
    pub(super) op: RelOp,
    pub(super) p_num: UniPoly,
    pub(super) p_den: UniPoly,
    pub(super) p_poles: Vec<UniPoly>,
    pub(super) e_num: UniPoly,
    pub(super) e_den: UniPoly,
    pub(super) e_poles: Vec<UniPoly>,
    pub(super) unit: PrimeVec,
    pub(super) shift: Rat,
    pub(super) guards: ReqGuards,
}

pub(super) struct MixedPt {
    pub(super) surd: Option<QuadSurd>,
    pub(super) log_t: Option<(QuadSurd, Option<(Rat, Rat)>)>,
    pub(super) expr: Expr,
    pub(super) is_p: bool,
    pub(super) e_flip: bool,
    pub(super) is_pole: bool,
    pub(super) is_zero: bool,
}

/// Independently verifies v4.3 rational-in-`b^x`, homogeneous multi-base, and factorable poly-exp inequalities.
pub(super) fn check_exp_v43_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq || !has_var_exp(ctx.original_problem, var) {
        return None;
    }
    let (expected, guards) = expected_solution(op, left, right, var)?;
    if !guards_ok(ctx, &guards) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let ok = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(a, b)| bound_equiv(a.lower(), b.lower()) && bound_equiv(a.upper(), b.upper()));
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies an empty real solution set for v4.3 exponential inequalities.
pub(crate) fn check_exp_v43_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    rel_parts(problem)
        .filter(|(op, _, _)| *op != RelOp::Eq && has_var_exp(problem, var))
        .and_then(|(op, l, r)| expected_solution(op, l, r, var))
        .is_some_and(|(ivs, _)| ivs.is_empty())
}

fn expected_solution(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Vec<Interval>, ReqGuards)> {
    rat::extract_rat_exp(op, left, right, var)
        .and_then(factored::expected_factored_ivs)
        .or_else(|| homog::expected_homog(op, left, right, var))
        .or_else(|| {
            factored::extract_factored_mul(op, left, right, var)
                .and_then(factored::expected_factored_ivs)
        })
        .or_else(|| {
            factored::extract_factored_sum(op, left, right, var)
                .and_then(factored::expected_factored_ivs)
        })
}

fn guards_ok(ctx: &VerificationContext<'_>, g: &ReqGuards) -> bool {
    let eq =
        |a: &Expr, b: &Expr| a == b || eval::eval_diff_is_zero(a, b) || opaque_diff_is_zero(a, b);
    g.neq.iter().all(|t| {
        let nt = Expr::mul(vec![Expr::int(-1), t.clone()]);
        ctx.active_domain
            .constraints
            .iter()
            .any(|c| matches!(c, Constraint::NonZero(e) if eq(e, t) || eq(e, &nt)))
    }) && g.nonneg.iter().all(|t| {
        ctx.active_domain
            .constraints
            .iter()
            .any(|c| matches!(c, Constraint::NonNegative(e) | Constraint::Positive(e) if eq(e, t)))
    })
}

fn bound_equiv(a: &Bound, b: &Bound) -> bool {
    if a.is_inclusive() != b.is_inclusive() {
        return false;
    }
    match (a.endpoint(), b.endpoint()) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(x), Endpoint::Finite(y)) => {
            x == y
                || eval::eval_diff_is_zero(x, y)
                || exact_eval::constant_expr_value(x)
                    .zip(exact_eval::constant_expr_value(y))
                    .is_some_and(|(u, v)| u == v)
                || log_normal::identity_under(x, y, &Domain::real())
        }
        _ => false,
    }
}

fn int_exp(e: &Expr) -> Option<i64> {
    eval_const_exp_rat(e, 0).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    (a, b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a, b);
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

fn root_mult(poly: &UniPoly, r: &QuadSurd) -> Option<usize> {
    let (mut d, mut m) = (poly.clone(), 0usize);
    while m < 6 && d.eval_surd(r).ok()?.is_zero() {
        d = d.derivative().ok()?;
        m += 1;
    }
    Some(m)
}

/// Sturm-certified roots: `0` = all reals, `1` = positive, `2` = non-negative.
fn cert_roots(p: &UniPoly, mode: u8) -> Option<Vec<QuadSurd>> {
    if p.is_zero() {
        return Some(Vec::new());
    }
    if mode == 0 {
        let rs = roots_of(p)?;
        return (sturm::real_root_count(p) == Ok(rs.len())).then_some(rs);
    }
    let above = sturm::real_root_count_above(p, &Rat::zero()).ok()?;
    let at0 = mode == 2 && p.eval_rat(&Rat::zero()).ok()?.is_zero();
    if above == 0 {
        return Some(if at0 {
            vec![QuadSurd::from_rat(&Rat::zero())]
        } else {
            Vec::new()
        });
    }
    let rs: Vec<_> = roots_of(p)?
        .into_iter()
        .filter(|r| {
            matches!(r.sign_real().ok(), Some(Ordering::Greater)) || (mode == 2 && r.is_zero())
        })
        .collect();
    (rs.len() == above + usize::from(at0)).then_some(rs)
}

type SpanBound = (Option<usize>, bool);
type SpanPair = (Option<usize>, bool, Option<usize>, bool);

fn build_intervals(crit: &[MixedPt], cell_ok: &[bool], pt_ok: &[bool]) -> Option<Vec<Interval>> {
    let (mut spans, mut open): (Vec<SpanPair>, Option<SpanBound>) = (Vec::new(), None);
    for i in 0..cell_ok.len() {
        if cell_ok[i] && open.is_none() {
            open = Some(if i == 0 {
                (None, false)
            } else {
                (Some(i - 1), pt_ok[i - 1])
            });
        }
        if i < crit.len() {
            match (open.take(), cell_ok[i + 1], pt_ok[i]) {
                (Some(s), true, true) => open = Some(s),
                (Some((lo, lc)), true, false) => {
                    spans.push((lo, lc, Some(i), false));
                    open = Some((Some(i), false));
                }
                (Some((lo, lc)), false, ok) => spans.push((lo, lc, Some(i), ok)),
                (None, false, true) => spans.push((Some(i), true, Some(i), true)),
                (None, true, ok) => open = Some((Some(i), ok)),
                (None, false, false) => {}
            }
        } else if let Some((lo, lc)) = open.take() {
            spans.push((lo, lc, None, false));
        }
    }
    let mk = |idx: Option<usize>, cl: bool, inf: fn() -> Bound| {
        idx.map_or_else(inf, |i| {
            if cl {
                Bound::closed(crit[i].expr.clone())
            } else {
                Bound::open(crit[i].expr.clone())
            }
        })
    };
    spans
        .into_iter()
        .map(|(lo, lc, hi, hc)| {
            Interval::new(mk(lo, lc, Bound::neg_inf), mk(hi, hc, Bound::pos_inf)).ok()
        })
        .collect()
}

fn parse_affine_pow(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    delta: &Rat,
) -> Option<(Rat, PrimeVec)> {
    let (b, e) = match base {
        Expr::Pow(ib, ie) => (
            ib.as_ref(),
            Expr::mul(vec![ie.as_ref().clone(), exp.clone()]),
        ),
        _ => (base, exp.clone()),
    };
    let (bp, ep) = (const_base_primes(b)?, UniPoly::from_expr(&e, var).ok()??);
    if ep.degree() != Some(1) {
        return None;
    }
    let (m, eff) = (
        ep.coeff(1),
        ep.coeff(0)
            .checked_add(&ep.coeff(1).checked_mul(delta).ok()?)
            .ok()?,
    );
    Some((
        if eff.is_zero() {
            Rat::one()
        } else {
            vec_to_const_rat(&scale_vec(&bp, &eff)?)?
        },
        scale_vec(&bp, &m)?,
    ))
}

fn collect_affine_vecs(expr: &Expr, var: &SymbolId, delta: &Rat, out: &mut Vec<PrimeVec>) -> bool {
    if eval_const_exp_rat(expr, 0).is_some() {
        return true;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| collect_affine_vecs(x, var, delta, out)),
        Expr::Pow(b, e) if b.free_symbols().is_empty() && e.free_symbols().contains(var) => {
            parse_affine_pow(b, e, var, delta).is_some_and(|(_, v)| {
                if !v.is_empty() {
                    out.push(v);
                }
                true
            })
        }
        Expr::Pow(b, e) if b.free_symbols().contains(var) => {
            int_exp(e).is_some_and(|k| (1..=4).contains(&k.unsigned_abs()))
                && collect_affine_vecs(b, var, delta, out)
        }
        _ => false,
    }
}
