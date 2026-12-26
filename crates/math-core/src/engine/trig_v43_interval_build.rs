//! Answer builders and canonicalization helpers for `trig_v43_interval`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Endpoint, Expr, Interval, Obligation, PeriodicFamily,
    Root, SymbolId,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::verify::trig_v43_interval_verify::{
    BoundVal, Bounds, RawIv, all_rels_hold, as_pi_linear, bounds_contradictory, clamp_pair,
    cmp_const_real, congruent_mod, const_eq, expand_fams, fold_periods, k_range_exact, parse_fams,
    pi_mul, point_in_bounds, shift_raw,
};

pub(super) fn build_box_root_answer(
    fams: &[PeriodicFamily],
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
) -> Option<(Answer, &'static str, Obligation)> {
    if bounds_contradictory(bnd)? {
        return Some(roots_or_empty(Vec::new()));
    }
    let (lo, hi) = (bnd.0.as_ref()?, bnd.1.as_ref()?);
    let mut raw = Vec::new();
    for f in fams {
        let ok = f.base.free_symbols().is_empty() && f.period.free_symbols().is_empty();
        let (k0, k1) =
            ok.then(|| k_range_exact((&f.base, true), (&f.base, true), &f.period, lo, hi))??;
        for k in k0..=k1 {
            raw.push(canonicalize_shift(&f.base, &f.period, k));
        }
    }
    build_root_answer(raw, bnd, others, var)
}

pub(super) fn build_root_answer(
    candidates: Vec<Expr>,
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
) -> Option<(Answer, &'static str, Obligation)> {
    let mut kept = Vec::new();
    for pt in candidates {
        if point_in_bounds(&pt, bnd)? && all_rels_hold(others, var, &pt)? {
            let clean = canon(&pt).unwrap_or(pt);
            if !kept.iter().any(|prev| const_eq(prev, &clean)) {
                kept.push(clean);
            }
        }
    }
    sort_const_exprs(&mut kept);
    Some(roots_or_empty(kept))
}

pub(super) fn build_periodic_guard_answer(
    fams: &[PeriodicFamily],
    others: &[&Expr],
    var: &SymbolId,
) -> Option<(Answer, &'static str, Obligation)> {
    let mut lcm = fold_periods(others.iter().copied(), var)?;
    let src = parse_fams(fams, var, false, &mut lcm)?;
    let mut kept = Vec::new();
    for pt in expand_fams(&src, &lcm, false)? {
        if all_rels_hold(others, var, &pt)? {
            let base = reduce_base_mod(&pt, &lcm);
            if !kept.iter().any(|prev| congruent_mod(prev, &base, &lcm)) {
                kept.push(base);
            }
        }
    }
    if kept.is_empty() {
        return Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            "trig_eq_no_solution",
            Obligation::NoSolutionProof,
        ));
    }
    sort_const_exprs(&mut kept);
    let period = canon(&pi_mul(lcm.clone())).unwrap_or_else(|_| pi_mul(lcm));
    let param = SymbolId::new(if var.as_str() == "k" { "n" } else { "k" });
    let families = kept
        .into_iter()
        .map(|base| PeriodicFamily {
            base,
            period: period.clone(),
            param: param.clone(),
        })
        .collect();
    Some((
        Answer::PeriodicSet {
            var: var.clone(),
            families,
            completeness: Completeness::Complete,
        },
        "trig_eq_basic",
        Obligation::TrigEquationProof,
    ))
}

pub(super) fn build_interval_answer(
    sub_ans: &Answer,
    lo: &BoundVal,
    hi: &BoundVal,
    var: &SymbolId,
) -> Option<(Answer, &'static str, Obligation)> {
    let mut raw: Vec<RawIv> = Vec::new();
    if !bounds_contradictory(&(Some(lo.clone()), Some(hi.clone())))? {
        collect_clamped_spans(sub_ans, lo, hi, &mut raw)?;
    }
    let merged = coalesce_raw(raw)?;
    if merged.is_empty() {
        return Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            "ineq_system_empty",
            Obligation::NoSolutionProof,
        ));
    }
    let intervals = merged
        .into_iter()
        .map(|(l, lc, u, uc)| {
            let lb = if lc { Bound::closed(l) } else { Bound::open(l) };
            let ub = if uc { Bound::closed(u) } else { Bound::open(u) };
            Interval::new(lb, ub).ok()
        })
        .collect::<Option<Vec<_>>>()?;
    Some((
        Answer::IntervalSet {
            var: var.clone(),
            intervals,
        },
        "ineq_system_intersect",
        Obligation::IntervalSignProof,
    ))
}

fn collect_clamped_spans(
    sub_ans: &Answer,
    lo: &BoundVal,
    hi: &BoundVal,
    raw: &mut Vec<RawIv>,
) -> Option<()> {
    match sub_ans {
        Answer::PeriodicIntervalSet { intervals, .. } => {
            for iv in intervals {
                let (k0, k1) = k_range_exact(
                    (&iv.lower, iv.lower_closed),
                    (&iv.upper, iv.upper_closed),
                    &iv.period,
                    lo,
                    hi,
                )?;
                for k in k0..=k1 {
                    let l = Endpoint::Finite(canonicalize_shift(&iv.lower, &iv.period, k));
                    let u = Endpoint::Finite(canonicalize_shift(&iv.upper, &iv.period, k));
                    let (le, ue) = ((&l, iv.lower_closed), (&u, iv.upper_closed));
                    if let Some(c) = clamp_pair(le, ue, lo, hi)? {
                        raw.push(c);
                    }
                }
            }
        }
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                let lo_end = (iv.lower().endpoint(), iv.lower().is_inclusive());
                let hi_end = (iv.upper().endpoint(), iv.upper().is_inclusive());
                if let Some(c) = clamp_pair(lo_end, hi_end, lo, hi)? {
                    raw.push(c);
                }
            }
        }
        _ => return None,
    }
    Some(())
}

fn coalesce_raw(mut raw: Vec<RawIv>) -> Option<Vec<RawIv>> {
    if raw.is_empty() {
        return Some(raw);
    }
    for (l, _, u, _) in &mut raw {
        *l = canon(l).unwrap_or_else(|_| l.clone());
        *u = canon(u).unwrap_or_else(|_| u.clone());
    }
    let mut bad = false;
    raw.sort_by(|a, b| {
        let ord = cmp_const_real(&a.0, &b.0).unwrap_or_else(|| {
            bad = true;
            Ordering::Equal
        });
        ord.then_with(|| b.1.cmp(&a.1))
    });
    if bad {
        return None;
    }
    let mut out: Vec<RawIv> = Vec::with_capacity(raw.len());
    for (l, lc, u, uc) in raw {
        if let Some(last) = out.last_mut() {
            let cmp = cmp_const_real(&l, &last.2)?;
            if cmp == Ordering::Less || (cmp == Ordering::Equal && (last.3 || lc)) {
                let u_cmp = cmp_const_real(&u, &last.2)?;
                if u_cmp == Ordering::Greater {
                    last.2 = u;
                    last.3 = uc;
                } else if u_cmp == Ordering::Equal {
                    last.3 |= uc;
                }
                continue;
            }
        }
        out.push((l, lc, u, uc));
    }
    Some(out)
}

fn canonicalize_shift(base: &Expr, period: &Expr, k: i64) -> Expr {
    let raw = shift_raw(base, period, k);
    if let Some((a, b)) = as_pi_linear(&raw) {
        let built = match (a.is_zero(), b.is_zero()) {
            (true, true) => Expr::int(0),
            (false, true) => Expr::Rat(a),
            (true, false) => pi_mul(b),
            (false, false) => Expr::add(vec![Expr::Rat(a), pi_mul(b)]),
        };
        return canon(&built).unwrap_or(built);
    }
    canon(&raw).unwrap_or(raw)
}

fn reduce_base_mod(pt: &Expr, period_pi: &Rat) -> Expr {
    if let Some((a, b)) = as_pi_linear(pt)
        && let Ok(q) = b.checked_div(period_pi)
        && let Ok(k) = q.numer().checked_div_euclid(&q.denom())
        && let Ok(shift) = Rat::from_int(k).checked_mul(period_pi)
        && let Ok(rem) = b.checked_sub(&shift)
    {
        let built = match (a.is_zero(), rem.is_zero()) {
            (true, true) => Expr::int(0),
            (false, true) => Expr::Rat(a),
            (true, false) => pi_mul(rem),
            (false, false) => Expr::add(vec![Expr::Rat(a), pi_mul(rem)]),
        };
        return canon(&built).unwrap_or(built);
    }
    canon(pt).unwrap_or_else(|_| pt.clone())
}

pub(super) fn roots_or_empty(vals: Vec<Expr>) -> (Answer, &'static str, Obligation) {
    if vals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            "trig_eq_no_solution",
            Obligation::NoSolutionProof,
        );
    }
    let roots = vals
        .into_iter()
        .map(|expr| Root {
            expr,
            multiplicity: 1,
        })
        .collect();
    (
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
        "kernel_filter_domain_roots",
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    )
}

pub(super) fn sort_const_exprs(vals: &mut [Expr]) {
    vals.sort_by(|a, b| cmp_const_real(a, b).unwrap_or_else(|| a.cmp(b)));
}
