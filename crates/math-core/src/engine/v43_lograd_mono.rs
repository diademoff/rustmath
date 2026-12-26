//! Strict monotonicity solver with bisection-guided exact rational, `QuadSurd`,
//! and logarithmic candidate discovery for `v43_lograd`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::verify::{eval_at_point, trans_const_eq_holds};

use super::super::poly_extract::rat_expr;
use super::dom::{
    CritPt, RawSet, build_cells_from_crits, crit_from_expr, crit_from_surd, eval_at_f64,
    eval_const_f64, sort_dedup_crits,
};
use super::mono_dir::{Mono, collect_const_bases, collect_const_radicands, mono_dir};
use super::poly::{diff_expr, extract_domain_crits, substitute};

/// Attempts to solve a relation where `left - right` is strictly monotone on
/// each connected component of its real domain.
pub(super) fn try_solve_mono(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RawSet, &'static str, MethodId)> {
    let diff = diff_expr(left, right);
    if mono_dir(&diff, var)? == Mono::Const {
        return None;
    }
    let dom_crits = sort_dedup_crits(extract_domain_crits(raw_input, var))?;
    let mut rads = BTreeSet::new();
    collect_const_radicands(left, &mut rads);
    collect_const_radicands(right, &mut rads);
    let mut bases = Vec::new();
    collect_const_bases(left, &mut bases);
    collect_const_bases(right, &mut bases);

    let mut roots = Vec::new();
    for (lo, hi) in domain_probe_brackets(&dom_crits) {
        if let Some(cand) = find_root_on_bracket(left, right, &diff, var, lo, hi, &rads, &bases)? {
            roots.push(cand);
        }
    }
    let set = build_cells_from_crits(raw_input, op, left, right, var, roots)?;
    let (rule, method) = if op == RelOp::Eq {
        ("ineq_find_critical_points", MethodId::LogarithmicEqStandard)
    } else {
        ("ineq_poly_sign_chart", MethodId::InequalityTranscendental)
    };
    Some((set, rule, method))
}

#[allow(clippy::too_many_arguments)]
fn find_root_on_bracket(
    left: &Expr,
    right: &Expr,
    diff: &Expr,
    var: &SymbolId,
    lo: Option<f64>,
    hi: Option<f64>,
    rads: &BTreeSet<i64>,
    bases: &[Expr],
) -> Option<Option<CritPt>> {
    let mut valid: Vec<(f64, f64)> = Vec::new();
    for x in bracket_samples(lo, hi) {
        if let Some(v) = eval_at_f64(diff, var, x) {
            if v.abs() <= 1e-12 {
                return Some(Some(match_exact_root(
                    left, right, diff, var, x, rads, bases,
                )?));
            }
            valid.push((x, v));
        }
    }
    if valid.is_empty() {
        return Some(None);
    }
    for pair in valid.windows(2) {
        let ((x1, v1), (x2, v2)) = (pair[0], pair[1]);
        if (v1 < 0.0 && v2 > 0.0) || (v1 > 0.0 && v2 < 0.0) {
            let approx = bisect_mono(diff, var, x1, x2, v1)?;
            return Some(Some(match_exact_root(
                left, right, diff, var, approx, rads, bases,
            )?));
        }
    }
    for ep in [lo, hi].into_iter().flatten() {
        if let Some(v) = eval_at_f64(diff, var, ep)
            && v.abs() <= 1e-10
        {
            return Some(Some(match_exact_root(
                left, right, diff, var, ep, rads, bases,
            )?));
        }
    }
    Some(None)
}

fn domain_probe_brackets(crits: &[CritPt]) -> Vec<(Option<f64>, Option<f64>)> {
    if crits.is_empty() {
        return vec![(None, None)];
    }
    let mut out = Vec::with_capacity(crits.len() + 1);
    out.push((None, Some(crits[0].approx)));
    for pair in crits.windows(2) {
        out.push((Some(pair[0].approx), Some(pair[1].approx)));
    }
    out.push((Some(crits[crits.len() - 1].approx), None));
    out
}

fn bracket_samples(lo: Option<f64>, hi: Option<f64>) -> Vec<f64> {
    match (lo, hi) {
        (Some(a), Some(b)) => {
            let span = b - a;
            if span <= 1e-12 {
                return vec![0.5 * (a + b)];
            }
            let mut xs = vec![a + 1e-6 * span, a + 1e-3 * span];
            for k in 1..16 {
                xs.push(a + (k as f64) / 16.0 * span);
            }
            xs.push(b - 1e-3 * span);
            xs.push(b - 1e-6 * span);
            xs
        }
        (None, Some(b)) => vec![
            b - 100.0,
            b - 20.0,
            b - 5.0,
            b - 2.0,
            b - 1.0,
            b - 0.5,
            b - 0.1,
            b - 1e-3,
            b - 1e-6,
        ],
        (Some(a), None) => vec![
            a + 1e-6,
            a + 1e-3,
            a + 0.1,
            a + 0.5,
            a + 1.0,
            a + 2.0,
            a + 5.0,
            a + 20.0,
            a + 100.0,
        ],
        (None, None) => vec![
            -100.0, -20.0, -5.0, -2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, 5.0, 20.0, 100.0,
        ],
    }
}

fn bisect_mono(diff: &Expr, var: &SymbolId, mut a: f64, mut b: f64, mut fa: f64) -> Option<f64> {
    for _ in 0..60 {
        let mid = 0.5 * (a + b);
        let fm = eval_at_f64(diff, var, mid)?;
        if (fa < 0.0 && fm <= 0.0) || (fa > 0.0 && fm >= 0.0) {
            a = mid;
            fa = fm;
        } else {
            b = mid;
        }
    }
    Some(0.5 * (a + b))
}

fn match_exact_root(
    left: &Expr,
    right: &Expr,
    diff: &Expr,
    var: &SymbolId,
    x: f64,
    rads: &BTreeSet<i64>,
    bases: &[Expr],
) -> Option<CritPt> {
    match_rat_root(left, right, diff, var, x)
        .or_else(|| match_surd_root(left, right, diff, var, x, rads))
        .or_else(|| match_log_root(left, right, diff, var, x, bases))
}

fn match_rat_root(
    left: &Expr,
    right: &Expr,
    diff: &Expr,
    var: &SymbolId,
    x: f64,
) -> Option<CritPt> {
    for q in 1i64..=24 {
        let p = (x * (q as f64)).round() as i64;
        if p.abs() <= 200 && (x - (p as f64) / (q as f64)).abs() <= 1e-11 * (1.0 + x.abs()) {
            let r = Rat::new(Int::from_i64(p), Int::from_i64(q)).ok()?;
            let surd = QuadSurd::from_rat(&r);
            if verify_candidate(left, right, diff, var, &surd.to_expr(), Some(&surd)) {
                return crit_from_surd(surd);
            }
        }
    }
    None
}

fn match_surd_root(
    left: &Expr,
    right: &Expr,
    diff: &Expr,
    var: &SymbolId,
    x: f64,
    rads: &BTreeSet<i64>,
) -> Option<CritPt> {
    for &d in rads {
        let sd = (d as f64).sqrt();
        for q in 1i64..=6 {
            let qx = x * (q as f64);
            for k in -12i64..=12 {
                if k == 0 {
                    continue;
                }
                let pf = qx - (k as f64) * sd;
                let p = pf.round() as i64;
                if p.abs() <= 24 && (pf - p as f64).abs() <= 1e-10 * (1.0 + qx.abs()) {
                    let a = Rat::new(Int::from_i64(p), Int::from_i64(q)).ok()?;
                    let b = Rat::new(Int::from_i64(k), Int::from_i64(q)).ok()?;
                    let Ok(surd) = QuadSurd::new(a, b, Int::from_i64(d)) else {
                        continue;
                    };
                    if verify_candidate(left, right, diff, var, &surd.to_expr(), Some(&surd)) {
                        return crit_from_surd(surd);
                    }
                }
            }
        }
    }
    None
}

fn match_log_root(
    left: &Expr,
    right: &Expr,
    diff: &Expr,
    var: &SymbolId,
    x: f64,
    bases: &[Expr],
) -> Option<CritPt> {
    for base in bases {
        let Some(bv) = eval_const_f64(base) else {
            continue;
        };
        if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
            continue;
        }
        let target = bv.powf(x);
        if !target.is_finite() || target <= 0.0 || target > 200.0 {
            continue;
        }
        for q in 1i64..=12 {
            let p = (target * (q as f64)).round() as i64;
            if (1..=200).contains(&p)
                && (target - (p as f64) / (q as f64)).abs() <= 1e-10 * (1.0 + target)
            {
                let arg = rat_expr(&Rat::new(Int::from_i64(p), Int::from_i64(q)).ok()?);
                let cand = canon(&Expr::log(arg, base.clone())).ok()?;
                if verify_candidate(left, right, diff, var, &cand, None) {
                    return crit_from_expr(cand);
                }
            }
        }
    }
    None
}

fn verify_candidate(
    left: &Expr,
    right: &Expr,
    diff: &Expr,
    var: &SymbolId,
    cand: &Expr,
    surd: Option<&QuadSurd>,
) -> bool {
    if let Some(s) = surd
        && let Some(v) = eval_at_point(diff, var, s)
        && v.is_zero()
    {
        return true;
    }
    let sl = substitute(left, var, cand);
    let sr = substitute(right, var, cand);
    if trans_const_eq_holds(&sl, &sr) {
        return true;
    }
    let Some(x) = eval_const_f64(cand) else {
        return false;
    };
    let (Some(lv), Some(rv)) = (eval_at_f64(left, var, x), eval_at_f64(right, var, x)) else {
        return false;
    };
    (lv - rv).abs() <= 1e-12 * (1.0 + lv.abs() + rv.abs())
}
