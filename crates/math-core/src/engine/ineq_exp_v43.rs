//! Extended exponential inequalities (v4.3):
//! 1. Rational-in-`b^x` inequalities `R(b^x) op 0` with symbolic `log_b(r)` endpoints.
//! 2. Homogeneous multi-base `a*p^{2u(x)} + b*(pq)^{u(x)} + c*q^{2u(x)} op 0`.
//! 3. Factorable mixed poly-exp inequalities `(alpha*b^x + beta)*Q(x) op 0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use super::exp_eq_v43_helpers::{
    ExpSlot, PrimeVec, PvPoly, lcm_i64, pv_poly_to_unipoly, surd_prime_vec,
};
use super::exp_log_ext::push_unique;
use super::exp_subst_common::{
    add_scaled_vec, eval_const_rat, has_var_exp, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::ineq_extra::{relation, sample_between};
use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};
use crate::ast::{
    Bound, CalcKind, CalcLine, Confidence, Constraint, Expr, FuncKind, Interval, RelOp, StepDetail,
    SymbolId, Unsupported,
};
use crate::canon::{canon, surd::QuadSurd};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

#[path = "ineq_exp_v43_factored.rs"]
mod factored;
#[path = "ineq_exp_v43_homog.rs"]
mod homog;

/// Solves rational-in-`b^x`, homogeneous multi-base, and factorable mixed poly-exp inequalities.
pub(super) fn solve_exp_v43(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq || !has_var_exp(problem, var) {
        return Ok(None);
    }
    if let Some(out) = homog::try_pv_exp(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    let Some(f) = (if let Some(m) = factored::extract_factored_mul(op, left, right, var)? {
        Some(m)
    } else {
        factored::extract_factored_sum(op, left, right, var)?
    }) else {
        return Ok(None);
    };
    factored::finish_factored(current, problem, var, f)
}

fn int_exp(expr: &Expr) -> Option<i64> {
    eval_const_rat(expr).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
}

fn root_mult(poly: &UniPoly, r: &QuadSurd) -> Result<usize, Unsupported> {
    let (mut d, mut m) = (poly.clone(), 0usize);
    while m < 6 && d.eval_surd(r)?.is_zero() {
        d = d.derivative()?;
        m += 1;
    }
    Ok(m)
}

fn with_calc(
    res: Option<KernelOutcome>,
    problem: &Expr,
    current: &Expr,
    subst: Expr,
) -> Option<KernelOutcome> {
    let mut out = res?;
    if out.step.detail.is_none() {
        let mut used = problem.free_symbols();
        used.extend(current.free_symbols());
        let name = ["t", "u", "s", "w"]
            .into_iter()
            .find(|n| !used.contains(&SymbolId::new(*n)))
            .unwrap_or("t_0");
        out.step.detail = Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new(name))),
            formula: None,
            var: None,
            chain: vec![subst],
            confidence: Confidence::Proved,
        }]));
    }
    Some(out)
}

fn collect_neg_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            if int_exp(e).is_some_and(|k| k < 0) && b.free_symbols().contains(var) {
                push_unique(out, Constraint::non_zero(b.as_ref().clone()));
            }
            collect_neg_guards(b, var, out);
            collect_neg_guards(e, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_neg_guards(x, var, out))
        }
        _ => {}
    }
}

fn samples_for(crit: &[QuadSurd]) -> Result<Vec<QuadSurd>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let Some(first) = crit.first() else {
        return Ok(vec![QuadSurd::from_rat(&Rat::zero())]);
    };
    let mut out = vec![first.checked_sub(&one)?];
    for p in crit.windows(2) {
        out.push(sample_between(&p[0], &p[1])?);
    }
    if let Some(last) = crit.last() {
        out.push(last.checked_add(&one)?);
    }
    Ok(out)
}

type SpanBound = (Option<usize>, bool);
type SpanPair = (Option<usize>, bool, Option<usize>, bool);
type LiftLogOut = (Expr, Option<(Rat, Rat)>);

fn build_intervals<T, F>(
    crit: &[T],
    cell_ok: &[bool],
    pt_ok: &[bool],
    mut map: F,
) -> Result<Option<Vec<Interval>>, Unsupported>
where
    F: FnMut(&T) -> Result<Option<Expr>, Unsupported>,
{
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
    let mut mk =
        |idx: Option<usize>, cl: bool, inf: fn() -> Bound| -> Result<Option<Bound>, Unsupported> {
            let Some(i) = idx else { return Ok(Some(inf())) };
            Ok(map(&crit[i])?.map(|e| if cl { Bound::closed(e) } else { Bound::open(e) }))
        };
    let mut ivs = Vec::with_capacity(spans.len());
    for (lo, lc, hi, hc) in spans {
        let (Some(lb), Some(ub)) = (mk(lo, lc, Bound::neg_inf)?, mk(hi, hc, Bound::pos_inf)?)
        else {
            return Ok(None);
        };
        ivs.push(Interval::new(lb, ub)?);
    }
    Ok(Some(ivs))
}

fn pv_frac_to_unis(
    num: &PvPoly,
    den: &PvPoly,
    poles: &[PvPoly],
) -> Option<(PrimeVec, UniPoly, UniPoly, Vec<UniPoly>)> {
    let mut merged: PvPoly = BTreeMap::from([(BTreeMap::new(), Rat::one())]);
    let neg = Rat::from_i64(-1);
    for p in [num, den].into_iter().chain(poles) {
        let Some(orig) = p.keys().next() else {
            continue;
        };
        for k in p.keys() {
            let mut d = k.clone();
            add_scaled_vec(&mut d, orig, &neg)?;
            merged.insert(d, Rat::one());
        }
    }
    let (_, unit) = pv_poly_to_unipoly(&merged)?;
    let to_u = |p: &PvPoly| -> Option<UniPoly> {
        let Some(orig) = p.keys().next() else {
            return Some(UniPoly::zero());
        };
        let (mut lo, mut hi, mut es) = (0i64, 0i64, Vec::with_capacity(p.len()));
        for (k, c) in p {
            let mut df = k.clone();
            add_scaled_vec(&mut df, orig, &neg)?;
            let r = vec_ratio(&df, &unit)?;
            let d = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
            (lo, hi) = (lo.min(d), hi.max(d));
            es.push((d, c.clone()));
        }
        let mut cs = vec![Rat::zero(); usize::try_from(hi - lo).ok().filter(|&s| s <= 6)? + 1];
        for (d, c) in es {
            let i = usize::try_from(d - lo).ok()?;
            cs[i] = cs[i].checked_add(&c).ok()?;
        }
        UniPoly::from_coeffs(cs).ok()
    };
    let (un, ud) = (to_u(num)?, to_u(den)?);
    let up = poles.iter().map(to_u).collect::<Option<Vec<_>>>()?;
    Some((unit, un, ud, up))
}

fn unit_base_scale(unit: &PrimeVec) -> Option<(Rat, i32)> {
    let mut lcm = 1i64;
    for r in unit.values() {
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 6 {
            return None;
        }
    }
    Some((
        vec_to_const_rat(&scale_vec(unit, &Rat::from_i64(lcm))?)?,
        i32::try_from(lcm).ok()?,
    ))
}

fn lift_log(t: &QuadSurd, unit: &PrimeVec) -> Result<Option<LiftLogOut>, Unsupported> {
    if let Some(k) = surd_prime_vec(t).and_then(|pv| vec_ratio(&pv, unit)) {
        return Ok(Some((rat_expr(&k), None)));
    }
    let Some((base, q)) = unit_base_scale(unit) else {
        return Ok(None);
    };
    if t.b().is_zero() {
        let ea = t.a().checked_pow(q).map_err(num_error)?;
        return Ok(Some((
            canon(&Expr::func(
                FuncKind::Log,
                vec![rat_expr(&ea), rat_expr(&base)],
            ))?,
            Some((ea, base)),
        )));
    }
    if t.a().is_zero() && t.b().is_positive() {
        let sq = t
            .b()
            .checked_mul(t.b())
            .map_err(num_error)?
            .checked_mul(&Rat::from_int(t.d().clone()))
            .map_err(num_error)?;
        let (ea, eb) = (
            sq.checked_pow(q).map_err(num_error)?,
            base.checked_pow(2).map_err(num_error)?,
        );
        return Ok(Some((
            canon(&Expr::func(
                FuncKind::Log,
                vec![rat_expr(&ea), rat_expr(&eb)],
            ))?,
            Some((ea, eb)),
        )));
    }
    let log_e = Expr::func(FuncKind::Log, vec![t.to_expr(), rat_expr(&base)]);
    Ok(Some((
        if q == 1 {
            canon(&log_e)?
        } else {
            canon(&Expr::mul(vec![Expr::int(i64::from(q)), log_e]))?
        },
        None,
    )))
}

struct FactoredExp {
    op: RelOp,
    p_num: UniPoly,
    p_den: UniPoly,
    p_poles: Vec<UniPoly>,
    e_num: UniPoly,
    e_den: UniPoly,
    e_poles: Vec<UniPoly>,
    unit: PrimeVec,
    shift: Rat,
    guards: Vec<Constraint>,
}

struct MixedPt {
    surd: Option<QuadSurd>,
    log_t: Option<(QuadSurd, Option<(Rat, Rat)>)>,
    expr: Expr,
    is_p: bool,
    e_flip: bool,
    is_pole: bool,
    is_zero: bool,
}

fn is_bare_x(slot: &ExpSlot) -> bool {
    matches!(slot, ExpSlot::Poly(p) if p.degree() == Some(1) && p.coeff(0).is_zero() && p.coeff(1).is_one())
}

fn sort_and_merge_pts(mut pts: Vec<MixedPt>) -> Option<Vec<MixedPt>> {
    for i in 1..pts.len() {
        let mut j = i;
        while j > 0 {
            if cmp_pt(&pts[j - 1], &pts[j])? != Ordering::Greater {
                break;
            }
            pts.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut merged: Vec<MixedPt> = Vec::with_capacity(pts.len());
    for pt in pts {
        if let Some(last) = merged.last_mut()
            && cmp_pt(last, &pt) == Some(Ordering::Equal)
        {
            (last.is_p, last.e_flip, last.is_pole, last.is_zero) = (
                last.is_p || pt.is_p,
                last.e_flip ^ pt.e_flip,
                last.is_pole || pt.is_pole,
                last.is_zero || pt.is_zero,
            );
        } else {
            merged.push(pt);
        }
    }
    Some(merged)
}

fn cmp_log_rat(arg: &Rat, base: &Rat, q: &Rat) -> Option<Ordering> {
    let (p, d) = (
        i32::try_from(q.numer().to_i64()?).ok()?,
        i32::try_from(q.denom().to_i64()?).ok()?,
    );
    if p.abs() <= 32 && (1..=16).contains(&d) {
        Some(arg.checked_pow(d).ok()?.cmp(&base.checked_pow(p).ok()?))
    } else {
        None
    }
}

fn cmp_log_surd(arg: &Rat, base: &Rat, s: &QuadSurd) -> Option<Ordering> {
    if s.b().is_zero() {
        return cmp_log_rat(arg, base, s.a());
    }
    for n in -12i32..=12 {
        let (mut a, mut b) = (Rat::from_i64(i64::from(n)), Rat::from_i64(i64::from(n + 1)));
        if s.cmp_real(&QuadSurd::from_rat(&a)).ok()? != Ordering::Greater
            || s.cmp_real(&QuadSurd::from_rat(&b)).ok()? != Ordering::Less
        {
            continue;
        }
        for _ in 0..4 {
            if cmp_log_rat(arg, base, &a)? != Ordering::Greater {
                return Some(Ordering::Less);
            }
            if cmp_log_rat(arg, base, &b)? != Ordering::Less {
                return Some(Ordering::Greater);
            }
            let mid = a
                .checked_add(&b)
                .ok()?
                .checked_div(&Rat::from_i64(2))
                .ok()?;
            let (sm, lm) = (
                s.cmp_real(&QuadSurd::from_rat(&mid)).ok()?,
                cmp_log_rat(arg, base, &mid)?,
            );
            if lm != sm {
                return Some(lm);
            }
            if sm == Ordering::Less {
                b = mid;
            } else {
                a = mid;
            }
        }
        return None;
    }
    None
}

fn cmp_pt(a: &MixedPt, b: &MixedPt) -> Option<Ordering> {
    match (&a.surd, &b.surd, &a.log_t, &b.log_t) {
        (Some(x), Some(y), _, _) => x.cmp_real(y).ok(),
        (_, _, Some((t1, _)), Some((t2, _))) => t1.cmp_real(t2).ok(),
        (_, Some(y), Some((_, Some((arg, base)))), _) => cmp_log_surd(arg, base, y),
        (Some(x), _, _, Some((_, Some((arg, base))))) => {
            cmp_log_surd(arg, base, x).map(Ordering::reverse)
        }
        _ => None,
    }
}
