//! Core 1D exact real set representation (`CritPt`, `Span`, `RawSet`) for `v43_lograd`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Condition, Endpoint, Expr, Interval, Obligation, Root,
    SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;

pub(super) use super::cells::{build_cells_from_crits, eval_rel_at_crit, finalize_solution};
pub(super) use super::eval_num::{eval_at_f64, eval_const_f64};

/// One exact critical point or endpoint with cached real approximation.
#[derive(Clone, Debug)]
pub(super) struct CritPt {
    pub(super) expr: Expr,
    pub(super) approx: f64,
    pub(super) surd: Option<QuadSurd>,
}

/// One real interval span with exact endpoints.
#[derive(Clone, Debug)]
pub(super) struct Span {
    pub(super) lo: Option<(CritPt, bool)>,
    pub(super) hi: Option<(CritPt, bool)>,
}

/// Sorted, disjoint, coalesced union of exact real spans.
#[derive(Clone, Debug)]
pub(super) struct RawSet {
    pub(super) spans: Vec<Span>,
}

impl RawSet {
    pub(super) fn empty() -> Self {
        Self { spans: Vec::new() }
    }

    pub(super) fn all_reals() -> Self {
        Self {
            spans: vec![Span { lo: None, hi: None }],
        }
    }

    pub(super) fn single(lo: Option<(CritPt, bool)>, hi: Option<(CritPt, bool)>) -> Self {
        Self {
            spans: vec![Span { lo, hi }],
        }
    }

    pub(super) fn coalesce(mut spans: Vec<Span>) -> Option<Self> {
        spans.retain(span_nonempty);
        let mut ok = true;
        spans.sort_by(|a, b| match cmp_lo(&a.lo, &b.lo) {
            Some(ord) => ord,
            None => {
                ok = false;
                Ordering::Equal
            }
        });
        if !ok {
            return None;
        }
        let mut out: Vec<Span> = Vec::with_capacity(spans.len());
        for next in spans {
            let Some(cur) = out.last_mut() else {
                out.push(next);
                continue;
            };
            if spans_touch(&cur.hi, &next.lo)? {
                cur.hi = max_hi(&cur.hi, &next.hi)?;
            } else {
                out.push(next);
            }
        }
        Some(Self { spans: out })
    }

    pub(super) fn union(&self, other: &Self) -> Option<Self> {
        let mut all = self.spans.clone();
        all.extend(other.spans.iter().cloned());
        Self::coalesce(all)
    }

    pub(super) fn intersect(&self, other: &Self) -> Option<Self> {
        let mut out = Vec::new();
        for a in &self.spans {
            for b in &other.spans {
                let lo = max_lo(&a.lo, &b.lo)?;
                let hi = min_hi(&a.hi, &b.hi)?;
                let cand = Span { lo, hi };
                if span_nonempty(&cand) {
                    out.push(cand);
                }
            }
        }
        Self::coalesce(out)
    }

    pub(super) fn to_answer(
        &self,
        var: &SymbolId,
        is_eq: bool,
    ) -> Result<(Answer, Obligation), Unsupported> {
        if self.spans.is_empty() {
            return Ok((
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                Obligation::NoSolutionProof,
            ));
        }
        if is_eq && self.spans.iter().all(span_is_point) {
            let roots = self
                .spans
                .iter()
                .filter_map(|s| s.lo.as_ref().map(|(pt, _)| &pt.expr))
                .map(|e| {
                    Ok(Root {
                        expr: canon(e)?,
                        multiplicity: 1,
                    })
                })
                .collect::<Result<Vec<_>, Unsupported>>()?;
            return Ok((
                Answer::RootSet {
                    roots,
                    completeness: Completeness::Complete,
                },
                Obligation::DomainFilter {
                    discarded: Vec::new(),
                },
            ));
        }
        let intervals = self
            .spans
            .iter()
            .map(span_to_interval)
            .collect::<Result<Vec<_>, Unsupported>>()?;
        Ok((
            Answer::IntervalSet {
                var: var.clone(),
                intervals,
            },
            Obligation::IntervalSignProof,
        ))
    }
}

fn span_to_interval(s: &Span) -> Result<Interval, Unsupported> {
    let lb = match &s.lo {
        None => Bound::neg_inf(),
        Some((pt, true)) => Bound::closed(canon(&pt.expr)?),
        Some((pt, false)) => Bound::open(canon(&pt.expr)?),
    };
    let ub = match &s.hi {
        None => Bound::pos_inf(),
        Some((pt, true)) => Bound::closed(canon(&pt.expr)?),
        Some((pt, false)) => Bound::open(canon(&pt.expr)?),
    };
    Interval::new(lb, ub)
}

pub(super) fn crit_from_expr(expr: Expr) -> Option<CritPt> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let expr = canon(&expr).unwrap_or(expr);
    let surd = QuadSurd::try_from_expr(&expr).ok().flatten();
    let approx = eval_const_f64(&expr)?;
    approx.is_finite().then_some(CritPt { expr, approx, surd })
}

pub(super) fn crit_from_surd(s: QuadSurd) -> Option<CritPt> {
    let expr = canon(&s.to_expr()).ok()?;
    let approx = eval_const_f64(&expr)?;
    approx.is_finite().then_some(CritPt {
        expr,
        approx,
        surd: Some(s),
    })
}

fn cmp_crit(a: &CritPt, b: &CritPt) -> Option<Ordering> {
    if let (Some(sa), Some(sb)) = (&a.surd, &b.surd)
        && let Ok(ord) = sa.cmp_real(sb)
    {
        return Some(ord);
    }
    if a.expr == b.expr {
        return Some(Ordering::Equal);
    }
    let cond = Condition::empty();
    if let Some(ord) = cmp_endpoint(
        &Endpoint::Finite(a.expr.clone()),
        &Endpoint::Finite(b.expr.clone()),
        &cond,
    ) {
        return Some(ord);
    }
    let diff = a.approx - b.approx;
    let tol = 1e-9 * (1.0 + a.approx.abs().max(b.approx.abs()));
    if diff.abs() <= tol {
        Some(Ordering::Equal)
    } else if diff < 0.0 {
        Some(Ordering::Less)
    } else {
        Some(Ordering::Greater)
    }
}

pub(super) fn sort_dedup_crits(mut crits: Vec<CritPt>) -> Option<Vec<CritPt>> {
    let mut ok = true;
    crits.sort_by(|a, b| match cmp_crit(a, b) {
        Some(o) => o,
        None => {
            ok = false;
            Ordering::Equal
        }
    });
    if !ok {
        return None;
    }
    let mut out: Vec<CritPt> = Vec::with_capacity(crits.len());
    for pt in crits {
        if let Some(prev) = out.last_mut()
            && cmp_crit(prev, &pt) == Some(Ordering::Equal)
        {
            if prev.surd.is_none() && pt.surd.is_some() {
                *prev = pt;
            }
            continue;
        }
        out.push(pt);
    }
    Some(out)
}

fn span_nonempty(s: &Span) -> bool {
    match (&s.lo, &s.hi) {
        (Some((l, lc)), Some((h, hc))) => match cmp_crit(l, h) {
            Some(Ordering::Less) => true,
            Some(Ordering::Equal) => *lc && *hc,
            _ => false,
        },
        _ => true,
    }
}

fn span_is_point(s: &Span) -> bool {
    matches!((&s.lo, &s.hi), (Some((l, true)), Some((h, true))) if cmp_crit(l, h) == Some(Ordering::Equal))
}

fn cmp_lo(a: &Option<(CritPt, bool)>, b: &Option<(CritPt, bool)>) -> Option<Ordering> {
    match (a, b) {
        (None, None) => Some(Ordering::Equal),
        (None, Some(_)) => Some(Ordering::Less),
        (Some(_), None) => Some(Ordering::Greater),
        (Some((pa, ca)), Some((pb, cb))) => Some(cmp_crit(pa, pb)?.then_with(|| (!ca).cmp(&(!cb)))),
    }
}

fn spans_touch(hi: &Option<(CritPt, bool)>, lo: &Option<(CritPt, bool)>) -> Option<bool> {
    let (Some((h, hc)), Some((l, lc))) = (hi, lo) else {
        return Some(true);
    };
    Some(match cmp_crit(h, l)? {
        Ordering::Greater => true,
        Ordering::Equal => *hc || *lc,
        Ordering::Less => false,
    })
}

fn max_hi(
    a: &Option<(CritPt, bool)>,
    b: &Option<(CritPt, bool)>,
) -> Option<Option<(CritPt, bool)>> {
    match (a, b) {
        (None, _) | (_, None) => Some(None),
        (Some((pa, ca)), Some((pb, cb))) => Some(Some(match cmp_crit(pa, pb)? {
            Ordering::Greater => (pa.clone(), *ca),
            Ordering::Less => (pb.clone(), *cb),
            Ordering::Equal => (pa.clone(), *ca || *cb),
        })),
    }
}

fn max_lo(
    a: &Option<(CritPt, bool)>,
    b: &Option<(CritPt, bool)>,
) -> Option<Option<(CritPt, bool)>> {
    match (a, b) {
        (None, x) | (x, None) => Some(x.clone()),
        (Some((pa, ca)), Some((pb, cb))) => Some(Some(match cmp_crit(pa, pb)? {
            Ordering::Greater => (pa.clone(), *ca),
            Ordering::Less => (pb.clone(), *cb),
            Ordering::Equal => (pa.clone(), *ca && *cb),
        })),
    }
}

fn min_hi(
    a: &Option<(CritPt, bool)>,
    b: &Option<(CritPt, bool)>,
) -> Option<Option<(CritPt, bool)>> {
    match (a, b) {
        (None, x) | (x, None) => Some(x.clone()),
        (Some((pa, ca)), Some((pb, cb))) => Some(Some(match cmp_crit(pa, pb)? {
            Ordering::Less => (pa.clone(), *ca),
            Ordering::Greater => (pb.clone(), *cb),
            Ordering::Equal => (pa.clone(), *ca && *cb),
        })),
    }
}
