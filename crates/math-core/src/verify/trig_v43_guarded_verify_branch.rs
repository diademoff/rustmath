//! Branch completeness, emptiness, and fundamental-period checks for
//! guarded trigonometric equation verification.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Domain, Expr, FuncKind, PeriodicFamily, RelOp, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::num::harmonic::{freq_scale, numerator_scaled_ext};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::numeric_eval::rat_to_f64_opt;
use super::super::obligations::VerificationContext;
use super::super::trig_hom_proj::{Poles, RatSC, base_frequency, homogenize_to_tan_poly, neg_poly};
use super::super::trig_sc_poly::TargetVar;
use super::super::trig_sc_poly_helpers::{
    check_families, collapse_even_var, den_vanishes_at_sc, even_poly_to_cos_double, is_root_pole,
    strip_sc_factors,
};
use super::eval::eval_eq_at;
use super::{lcm_rat, pi_expr};

/// Computes the rational `pi`-multiple fundamental period of a pure trig expression.
pub(super) fn compute_period_pi(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    fn walk(e: &Expr, var: &SymbolId, out: &mut Vec<Rat>) -> Option<()> {
        use FuncKind::{Cos, Cot, Csc, Sec, Sin, Tan};
        match e {
            Expr::Symbol(s) if s == var => return None,
            Expr::Func(k @ (Sin | Cos | Tan | Cot | Sec | Csc), a)
                if a.len() == 1 && a[0].free_symbols().contains(var) =>
            {
                let (sl, _) = super::super::trig_eq_verify_poles::linear_pi_arg(&a[0], var)?;
                if sl.is_zero() {
                    return None;
                }
                let b = if matches!(k, Tan | Cot) {
                    Rat::one()
                } else {
                    Rat::from_i64(2)
                };
                let p = b.checked_div(&sl.abs()).ok()?;
                if !out.contains(&p) {
                    out.push(p);
                }
                return Some(());
            }
            Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
                xs.iter().try_for_each(|x| walk(x, var, out))?;
            }
            Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
                walk(a, var, out)?;
                walk(b, var, out)?;
            }
            _ => {}
        }
        Some(())
    }
    let mut ps = Vec::new();
    walk(expr, var, &mut ps)?;
    let mut acc = ps.first()?.clone();
    for p in &ps[1..] {
        acc = lcm_rat(&acc, p)?;
    }
    (acc.is_positive() && acc <= Rat::from_i64(24)).then_some(acc)
}

/// Checks that `all_pts` covers every real root of pure trig branch `b` mod `m_pi * pi`.
pub(super) fn branch_complete(
    b: &Expr,
    var: &SymbolId,
    all_pts: &[Expr],
    m_pi: &Rat,
    dom: &Domain,
) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = b else {
        return false;
    };
    let pts: Vec<Expr> = all_pts
        .iter()
        .filter(|pt| eval_eq_at(l, r, var, pt, dom).is_some_and(|(ok, _)| ok))
        .cloned()
        .collect();
    if pts.is_empty() {
        return branch_empty(b, var);
    }
    let tp = freq_scale(b, var)
        .map(|s| Rat::from_i64(2 * s))
        .unwrap_or_else(|| m_pi.clone());
    let (red, ep) = reduce_pts_period(&pts, m_pi, &tp);
    let param = SymbolId::new("k");
    let ans = Answer::PeriodicSet {
        var: var.clone(),
        families: red
            .into_iter()
            .map(|base| PeriodicFamily {
                base,
                period: pi_expr(&ep),
                param: param.clone(),
            })
            .collect(),
        completeness: Completeness::Complete,
    };
    let vars = [var.clone()];
    let bctx = VerificationContext::new(b, Some(var), &vars, dom, Some(&ans));
    super::super::harmonic::direct_coverage(&bctx) == Some(true)
        || super::super::harmonic_affine::affine_coverage(&bctx) == Some(true)
        || checker_sc_homog(b, var, &pts, m_pi)
}

fn branch_empty(b: &Expr, var: &SymbolId) -> bool {
    let ns = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    let (dom, vars) = (Domain::real(), [var.clone()]);
    let ectx = VerificationContext::new(b, Some(var), &vars, &dom, Some(&ns));
    if matches!(
        super::super::trig_eq_verify::check_no_solution(&ectx),
        Some(Ok(_))
    ) {
        return true;
    }
    if let Some(sc) = freq_scale(b, var)
        && let Some((p, _, _)) = numerator_scaled_ext(b, var, sc)
        && p.excludes_unit_roots() == Some(true)
    {
        return true;
    }
    if let Expr::Rel(RelOp::Eq, l, r) = b {
        let d = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        if d.free_symbols().is_empty()
            && (super::super::exact_eval::constant_expr_value(&d).is_some_and(|v| !v.is_zero())
                || super::super::rat_interval::is_interval_nonzero(&d))
        {
            return true;
        }
    }
    checker_sc_homog(b, var, &[], &Rat::from_i64(2))
}

fn sc_diff(b: &Expr, var: &SymbolId) -> Option<(RatSC, Poles, Rat)> {
    let Expr::Rel(RelOp::Eq, a, c) = b else {
        return None;
    };
    let (freq, _) = base_frequency(b, var)?;
    let mut poles = Poles::default();
    let la = super::super::trig_homogeneous::formal_sc(a, var, &freq, &mut poles)?;
    let rb = super::super::trig_homogeneous::formal_sc(c, var, &freq, &mut poles)?;
    let diff = la.add(&RatSC {
        num: neg_poly(&rb.num)?,
        den: rb.den,
    })?;
    (!diff.num.is_zero()).then_some((diff, poles, freq))
}

fn checker_sc_homog(b: &Expr, var: &SymbolId, pts: &[Expr], m_pi: &Rat) -> bool {
    let Some((diff, poles, freq)) = sc_diff(b, var) else {
        return false;
    };
    if let Some((st, hs, hc)) = strip_sc_factors(&diff.num)
        && let Some((q, t)) = collapse_even_var(&st, "s", "c")
            .map(|p| (p, TargetVar::Cos))
            .or_else(|| collapse_even_var(&st, "c", "s").map(|p| (p, TargetVar::Sin)))
            .or_else(|| {
                collapse_even_var(&st, "s", "c")
                    .and_then(|qc| even_poly_to_cos_double(&qc, true))
                    .map(|p| (p, TargetVar::CosDouble))
            })
        && let Some(valid) = exact_unit_roots(&q, t, &diff.den, &poles)
    {
        let es = hs && !poles.sin && !den_vanishes_at_sc(&diff.den, true);
        let ec = hc && !poles.cos && !den_vanishes_at_sc(&diff.den, false);
        if pts.is_empty() {
            return !es && !ec && valid.is_empty();
        }
        if let Ok(sp) = Rat::from_i64(2).checked_div(&freq) {
            let (red, ep) = reduce_pts_period(pts, m_pi, &sp);
            let param = SymbolId::new("k");
            let ans = Answer::PeriodicSet {
                var: var.clone(),
                families: red
                    .into_iter()
                    .map(|base| PeriodicFamily {
                        base,
                        period: pi_expr(&ep),
                        param: param.clone(),
                    })
                    .collect(),
                completeness: Completeness::Complete,
            };
            if check_families(&ans, var, &freq, es, ec, t, &valid) == Some(true) {
                return true;
            }
        }
    }
    check_homog_tan(&diff, &poles, &freq, pts, m_pi) == Some(true)
}

fn check_homog_tan(
    diff: &RatSC,
    poles: &Poles,
    freq: &Rat,
    pts: &[Expr],
    m_pi: &Rat,
) -> Option<bool> {
    let (poly, has_cos) = homogenize_to_tan_poly(&diff.num, 8)?;
    let sf = super::super::sturm::square_free_part(&poly).ok()?;
    let roots = super::super::interval_roots::roots_of(&sf)?;
    if roots.len() != super::super::sturm::real_root_count(&sf).ok()? {
        return Some(false);
    }
    let (fv, span) = (
        rat_to_f64_opt(freq)?,
        core::f64::consts::PI / rat_to_f64_opt(freq)?,
    );
    let mut exp: Vec<f64> = roots
        .iter()
        .filter_map(|r| {
            let pm1 = r == &QuadSurd::from_rat(&Rat::one())
                || r == &QuadSurd::from_rat(&Rat::from_i64(-1));
            if (r.is_zero() && poles.sin)
                || (poles.pm1 && pm1)
                || poles
                    .extra
                    .iter()
                    .any(|p| r.b().is_zero() && p.eval_rat(r.a()).is_ok_and(|v| v.is_zero()))
            {
                return None;
            }
            let v =
                rat_to_f64_opt(r.a())? + rat_to_f64_opt(r.b())? * (r.d().to_i64()? as f64).sqrt();
            Some((v.atan() / fv).rem_euclid(span))
        })
        .collect();
    if has_cos && !poles.cos && !den_vanishes_at_sc(&diff.den, false) {
        exp.push((core::f64::consts::FRAC_PI_2 / fv).rem_euclid(span));
    }
    if pts.is_empty() {
        return Some(exp.is_empty());
    }
    let sp = Rat::one().checked_div(freq).ok()?;
    let (red, ep) = reduce_pts_period(pts, m_pi, &sp);
    if ep != sp {
        return Some(false);
    }
    let act: Vec<f64> = red
        .iter()
        .map(|p| super::super::numeric_eval::numeric_value(p).map(|v| v.rem_euclid(span)))
        .collect::<Option<_>>()?;
    Some(
        exp.len() == act.len()
            && exp
                .iter()
                .all(|&e| act.iter().any(|&a| (a - e).abs() < 1e-6)),
    )
}

fn exact_unit_roots(
    q: &UniPoly,
    t: TargetVar,
    den: &MultiPoly,
    poles: &Poles,
) -> Option<Vec<QuadSurd>> {
    let sf = super::super::sturm::square_free_part(q).ok()?;
    let (n1, p1) = (Rat::from_i64(-1), Rat::one());
    let cnt = super::super::sturm::real_root_count_in(&sf, &n1, &p1).ok()?
        + usize::from(sf.eval_rat(&n1).ok()?.is_zero())
        + usize::from(sf.eval_rat(&p1).ok()?.is_zero());
    let (qn, qp) = (QuadSurd::from_rat(&n1), QuadSurd::from_rat(&p1));
    let in_u: Vec<QuadSurd> = super::super::interval_roots::roots_of(&sf)?
        .into_iter()
        .filter(|r| {
            r.cmp_real(&qn).ok().is_some_and(|o| !o.is_lt())
                && r.cmp_real(&qp).ok().is_some_and(|o| !o.is_gt())
        })
        .collect();
    if in_u.len() != cnt {
        return None;
    }
    in_u.into_iter()
        .filter_map(|r| match is_root_pole(&r, t, den, poles) {
            Some(false) => Some(Some(r)),
            Some(true) => None,
            None => Some(None),
        })
        .collect()
}

fn reduce_pts_period(pts: &[Expr], m_pi: &Rat, tp: &Rat) -> (Vec<Expr>, Rat) {
    let Ok(rat) = m_pi.checked_div(tp) else {
        return (pts.to_vec(), m_pi.clone());
    };
    if m_pi <= tp || !rat.is_integer() {
        return (pts.to_vec(), m_pi.clone());
    }
    let (Some(mv), Some(tv)) = (
        rat_to_f64_opt(m_pi).map(|v| v * core::f64::consts::PI),
        rat_to_f64_opt(tp).map(|v| v * core::f64::consts::PI),
    ) else {
        return (pts.to_vec(), m_pi.clone());
    };
    let Some(vs) = pts
        .iter()
        .map(|p| super::super::numeric_eval::numeric_value(p).map(|v| v.rem_euclid(mv)))
        .collect::<Option<Vec<_>>>()
    else {
        return (pts.to_vec(), m_pi.clone());
    };
    if !vs.iter().all(|&v| {
        let sh = (v + tv).rem_euclid(mv);
        vs.iter()
            .any(|&u| (u - sh).abs() < 1e-6 || (u - sh).abs() > mv - 1e-6)
    }) {
        return (pts.to_vec(), m_pi.clone());
    }
    let (mut red, mut seen) = (Vec::new(), Vec::<f64>::new());
    for (pt, v) in pts.iter().zip(vs) {
        let mut r = v.rem_euclid(tv);
        if (r - tv).abs() < 1e-6 {
            r = 0.0;
        }
        if !seen.iter().any(|&s| (s - r).abs() < 1e-6) {
            seen.push(r);
            red.push(pt.clone());
        }
    }
    (red, tp.clone())
}
