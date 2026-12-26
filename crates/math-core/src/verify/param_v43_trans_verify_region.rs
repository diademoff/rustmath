//! Parameter-region decoding, witness generation, and symbolic answer matchers for TCB verification.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Constraint, Domain, Endpoint, Expr, FuncKind, Interval, PeriodicFamily,
    PeriodicInterval, Root, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::domain_check;
use super::util::{diff_expr_tcb, expr_equiv_tcb, rat_expr_tcb};

/// Parameter cell region independently decoded from `Domain::constraints`.
#[derive(Clone, Debug)]
pub(super) enum VParamRegion {
    AllReals,
    Point(Rat),
    Open {
        lo: Option<(Rat, bool)>,
        hi: Option<(Rat, bool)>,
        neqs: Vec<Rat>,
    },
    TrigZero(Expr),
    TrigNonZero(Expr),
}

struct RegionAccum {
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
    eq_pt: Option<Rat>,
    neqs: Vec<Rat>,
    trig_guard: Option<(bool, Expr)>,
}

/// Decodes a 1D parameter region from `domain.constraints`.
pub(super) fn extract_param_region_tcb(domain: &Domain, param: &SymbolId) -> Option<VParamRegion> {
    let mut acc = RegionAccum {
        lo: None,
        hi: None,
        eq_pt: None,
        neqs: Vec::new(),
        trig_guard: None,
    };
    for c in &domain.constraints {
        apply_constraint_to_region(c, param, &mut acc)?;
    }
    if let Some((is_zero, e)) = acc.trig_guard {
        return Some(if is_zero {
            VParamRegion::TrigZero(e)
        } else {
            VParamRegion::TrigNonZero(e)
        });
    }
    if let Some(p) = acc.eq_pt {
        return Some(VParamRegion::Point(p));
    }
    if acc.lo.is_none() && acc.hi.is_none() && acc.neqs.is_empty() {
        return Some(VParamRegion::AllReals);
    }
    if let (Some((l, li)), Some((h, hi_i))) = (&acc.lo, &acc.hi)
        && (l > h || (l == h && !(*li && *hi_i)))
    {
        return None;
    }
    Some(VParamRegion::Open {
        lo: acc.lo,
        hi: acc.hi,
        neqs: acc.neqs,
    })
}

fn apply_constraint_to_region(
    c: &Constraint,
    param: &SymbolId,
    acc: &mut RegionAccum,
) -> Option<()> {
    let (expr, kind) = match c {
        Constraint::Zero(e) => (e, 0u8),
        Constraint::NonZero(e) => (e, 1u8),
        Constraint::Positive(e) => (e, 2u8),
        Constraint::NonNegative(e) => (e, 3u8),
        Constraint::Negative(e) => (e, 4u8),
    };
    let syms = expr.free_symbols();
    if syms.len() != 1 || !syms.contains(param) {
        return Some(());
    }
    if matches!(expr, Expr::Func(FuncKind::Sin | FuncKind::Cos, _)) && matches!(kind, 0 | 1) {
        acc.trig_guard = Some((kind == 0, expr.clone()));
        return Some(());
    }
    let Some(uni) = UniPoly::from_expr(expr, param).ok().flatten() else {
        return Some(());
    };
    if uni.degree() != Some(1) {
        return Some(());
    }
    let a = uni.coeff(1);
    let root = uni.coeff(0).neg_val().checked_div(&a).ok()?;
    let neg = a.is_negative();
    match (kind, neg) {
        (0, _) => acc.eq_pt = Some(root),
        (1, _) => acc.neqs.push(root),
        (2, false) | (4, true) => tighten_lo(&mut acc.lo, root, false),
        (3, false) => tighten_lo(&mut acc.lo, root, true),
        (4, false) | (2, true) => tighten_hi(&mut acc.hi, root, false),
        (3, true) => tighten_hi(&mut acc.hi, root, true),
        _ => {}
    }
    Some(())
}

fn tighten_lo(cur: &mut Option<(Rat, bool)>, r: Rat, incl: bool) {
    *cur = match cur.take() {
        None => Some((r, incl)),
        Some((p, pi)) => match r.cmp(&p) {
            Ordering::Greater => Some((r, incl)),
            Ordering::Less => Some((p, pi)),
            Ordering::Equal => Some((p, pi && incl)),
        },
    };
}

fn tighten_hi(cur: &mut Option<(Rat, bool)>, r: Rat, incl: bool) {
    *cur = match cur.take() {
        None => Some((r, incl)),
        Some((p, pi)) => match r.cmp(&p) {
            Ordering::Less => Some((r, incl)),
            Ordering::Greater => Some((p, pi)),
            Ordering::Equal => Some((p, pi && incl)),
        },
    };
}

/// Produces exact rational witnesses covering every `crit`-induced open subcell,
/// interior critical point, and closed critical boundary of `region`.
pub(super) fn region_subcell_witnesses_tcb(
    region: &VParamRegion,
    crit: &[Rat],
) -> Option<Vec<(Rat, bool)>> {
    match region {
        VParamRegion::Point(p) => Some(vec![(p.clone(), true)]),
        VParamRegion::AllReals => subcell_witnesses_open(None, None, &[], crit),
        VParamRegion::Open { lo, hi, neqs } => {
            subcell_witnesses_open(lo.as_ref(), hi.as_ref(), neqs, crit)
        }
        VParamRegion::TrigZero(_) | VParamRegion::TrigNonZero(_) => None,
    }
}

fn subcell_witnesses_open(
    lo: Option<&(Rat, bool)>,
    hi: Option<&(Rat, bool)>,
    neqs: &[Rat],
    crit: &[Rat],
) -> Option<Vec<(Rat, bool)>> {
    let mut inner: Vec<Rat> = crit
        .iter()
        .filter(|c| {
            !neqs.contains(c) && lo.is_none_or(|(l, _)| *c > l) && hi.is_none_or(|(h, _)| *c < h)
        })
        .cloned()
        .collect();
    inner.sort();
    inner.dedup();
    if inner.len() > 8 {
        return None;
    }
    let mut out = Vec::new();
    if let Some((l, true)) = lo
        && !neqs.contains(l)
        && crit.contains(l)
    {
        out.push((l.clone(), true));
    }
    for i in 0..=inner.len() {
        let sub_lo = if i == 0 {
            lo.map(|(l, _)| l)
        } else {
            Some(&inner[i - 1])
        };
        let sub_hi = if i == inner.len() {
            hi.map(|(h, _)| h)
        } else {
            Some(&inner[i])
        };
        out.push((pick_open_witness(sub_lo, sub_hi, neqs, crit)?, false));
        if i < inner.len() {
            out.push((inner[i].clone(), true));
        }
    }
    if let Some((h, true)) = hi
        && !neqs.contains(h)
        && crit.contains(h)
    {
        out.push((h.clone(), true));
    }
    Some(out)
}

fn pick_open_witness(
    lo: Option<&Rat>,
    hi: Option<&Rat>,
    neqs: &[Rat],
    crit: &[Rat],
) -> Option<Rat> {
    let two = Rat::from_i64(2);
    let mut w = match (lo, hi) {
        (Some(l), Some(h)) => l.checked_add(h).ok()?.checked_div(&two).ok()?,
        (Some(l), None) => l.checked_add(&Rat::one()).ok()?,
        (None, Some(h)) => h.checked_sub(&Rat::one()).ok()?,
        (None, None) => Rat::zero(),
    };
    for step in 0..32 {
        if !neqs.contains(&w) && !crit.contains(&w) {
            return Some(w);
        }
        if let (Some(l), Some(h)) = (lo, hi) {
            let frac = Rat::new(Int::from_i64(step + 1), Int::from_i64(35)).ok()?;
            w = l
                .checked_add(&h.checked_sub(l).ok()?.checked_mul(&frac).ok()?)
                .ok()?;
        } else if lo.is_none() && hi.is_some() {
            w = w.checked_sub(&Rat::one()).ok()?;
        } else {
            w = w.checked_add(&Rat::one()).ok()?;
        }
    }
    None
}

/// Substitutes `param -> val` throughout a claimed `Answer` for point-subcell checks.
pub(super) fn subst_answer_tcb(ans: &Answer, param: &SymbolId, val: &Rat) -> Answer {
    let re = rat_expr_tcb(val);
    let sub = |e: &Expr| domain_check::substitute_expr(e, param, &re);
    match ans {
        Answer::RootSet {
            roots,
            completeness,
        } => Answer::RootSet {
            roots: roots
                .iter()
                .map(|r| Root {
                    expr: sub(&r.expr),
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
                        sub_bound_tcb(iv.lower(), param, &re),
                        sub_bound_tcb(iv.upper(), param, &re),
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
            families: subst_families_tcb(families, param, &re),
            completeness: *completeness,
        },
        Answer::PeriodicIntervalSet { var, intervals } => Answer::PeriodicIntervalSet {
            var: var.clone(),
            intervals: subst_per_ivs_tcb(intervals, param, &re),
        },
        other => other.clone(),
    }
}

fn subst_families_tcb(
    families: &[PeriodicFamily],
    param: &SymbolId,
    re: &Expr,
) -> Vec<PeriodicFamily> {
    families
        .iter()
        .map(|f| PeriodicFamily {
            base: domain_check::substitute_expr(&f.base, param, re),
            period: domain_check::substitute_expr(&f.period, param, re),
            param: f.param.clone(),
        })
        .collect()
}

fn subst_per_ivs_tcb(
    intervals: &[PeriodicInterval],
    param: &SymbolId,
    re: &Expr,
) -> Vec<PeriodicInterval> {
    intervals
        .iter()
        .map(|iv| PeriodicInterval {
            lower: domain_check::substitute_expr(&iv.lower, param, re),
            lower_closed: iv.lower_closed,
            upper: domain_check::substitute_expr(&iv.upper, param, re),
            upper_closed: iv.upper_closed,
            period: domain_check::substitute_expr(&iv.period, param, re),
            param: iv.param.clone(),
        })
        .collect()
}

fn sub_bound_tcb(b: &crate::ast::Bound, param: &SymbolId, re: &Expr) -> crate::ast::Bound {
    match b.endpoint() {
        Endpoint::NegInf => crate::ast::Bound::neg_inf(),
        Endpoint::PosInf => crate::ast::Bound::pos_inf(),
        Endpoint::Finite(e) if b.is_inclusive() => {
            crate::ast::Bound::closed(domain_check::substitute_expr(e, param, re))
        }
        Endpoint::Finite(e) => crate::ast::Bound::open(domain_check::substitute_expr(e, param, re)),
    }
}

/// Checks exact equivalence of two `Answer` values (symbolic + periodic + interval + root).
pub(super) fn answers_match_tcb(a: &Answer, b: &Answer, sub: Option<(&SymbolId, &Rat)>) -> bool {
    match (a, b) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => true,
        (Answer::Identity(_), Answer::Identity(_)) => true,
        (Answer::RootSet { roots: r1, .. }, Answer::RootSet { roots: r2, .. }) => {
            root_lists_match_tcb(r1, r2)
        }
        (
            Answer::IntervalSet {
                var: v1,
                intervals: i1,
            },
            Answer::IntervalSet {
                var: v2,
                intervals: i2,
            },
        ) => v1 == v2 && interval_lists_match_tcb(i1, i2),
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
        ) => v1 == v2 && periodic_sets_match_tcb(f1, f2, sub),
        (
            Answer::PeriodicIntervalSet {
                var: v1,
                intervals: i1,
            },
            Answer::PeriodicIntervalSet {
                var: v2,
                intervals: i2,
            },
        ) => v1 == v2 && periodic_intervals_match_tcb(i1, i2),
        _ => false,
    }
}

/// Checks exact equivalence of two `PeriodicFamily` lists (bijective, modulo period shifts).
pub(super) fn periodic_sets_match_tcb(
    claimed: &[PeriodicFamily],
    expected: &[PeriodicFamily],
    sub: Option<(&SymbolId, &Rat)>,
) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    let mut used = vec![false; expected.len()];
    for cf in claimed {
        let Some(pos) = expected
            .iter()
            .enumerate()
            .position(|(i, ef)| !used[i] && families_equiv_tcb(cf, ef, sub))
        else {
            return false;
        };
        used[pos] = true;
    }
    true
}

fn families_equiv_tcb(
    a: &PeriodicFamily,
    b: &PeriodicFamily,
    sub: Option<(&SymbolId, &Rat)>,
) -> bool {
    if !expr_equiv_tcb(&a.period, &b.period) {
        return false;
    }
    if expr_equiv_tcb(&a.base, &b.base) {
        return true;
    }
    let diff = diff_expr_tcb(&a.base, &b.base);
    for k in [-1_i64, 0, 1] {
        let shift = Expr::mul(vec![Expr::int(k), a.period.clone()]);
        if expr_equiv_tcb(&diff, &shift) {
            return true;
        }
        if let Some((p, r)) = sub {
            let re = rat_expr_tcb(r);
            let ds = domain_check::substitute_expr(&diff, p, &re);
            let ss = domain_check::substitute_expr(&shift, p, &re);
            if expr_equiv_tcb(&ds, &ss) {
                return true;
            }
        }
    }
    false
}

/// Checks exact equivalence of two `PeriodicInterval` lists.
fn periodic_intervals_match_tcb(
    claimed: &[PeriodicInterval],
    expected: &[PeriodicInterval],
) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    let mut used = vec![false; expected.len()];
    for ci in claimed {
        let Some(pos) = expected.iter().enumerate().position(|(i, ei)| {
            !used[i]
                && ci.lower_closed == ei.lower_closed
                && ci.upper_closed == ei.upper_closed
                && expr_equiv_tcb(&ci.period, &ei.period)
                && expr_equiv_tcb(&ci.lower, &ei.lower)
                && expr_equiv_tcb(&ci.upper, &ei.upper)
        }) else {
            return false;
        };
        used[pos] = true;
    }
    true
}

/// Checks exact equivalence of two `Interval` lists (symbolic endpoints + inclusivity).
fn interval_lists_match_tcb(claimed: &[Interval], expected: &[Interval]) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    claimed.iter().zip(expected).all(|(a, b)| {
        a.lower().is_inclusive() == b.lower().is_inclusive()
            && a.upper().is_inclusive() == b.upper().is_inclusive()
            && endpoints_equiv_tcb(a.lower().endpoint(), b.lower().endpoint())
            && endpoints_equiv_tcb(a.upper().endpoint(), b.upper().endpoint())
    })
}

fn endpoints_equiv_tcb(a: &Endpoint, b: &Endpoint) -> bool {
    match (a, b) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(x), Endpoint::Finite(y)) => expr_equiv_tcb(x, y),
        _ => false,
    }
}

/// Checks exact equivalence of two `Root` lists (unordered set match with multiplicity).
fn root_lists_match_tcb(claimed: &[Root], expected: &[Root]) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    let mut used = vec![false; expected.len()];
    for cr in claimed {
        let Some(pos) = expected.iter().enumerate().position(|(i, er)| {
            !used[i] && cr.multiplicity == er.multiplicity && expr_equiv_tcb(&cr.expr, &er.expr)
        }) else {
            return false;
        };
        used[pos] = true;
    }
    true
}
