//! Independent TCB CAD verifier and exact interval/root equality checker for Part B queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Endpoint, Expr, Interval, Obligation, RelOp,
    Root, Step, StepKind, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, interval_roots, interval_scan};
use super::query_crit::collect_vmodel_crit_tcb;
use super::query_eval::{VModel, build_vmodel_tcb, eval_vmodel_tcb};
use super::query_parse::{parse_core_tcb, unwrap_outer_tcb};
use super::util::certified_roots_tcb;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VQKind {
    ForAll,
    Exists,
    NotExists,
    ExistsUnique,
    Card(RelOp, usize),
}

#[derive(Clone, Debug)]
pub(super) struct VDomRange {
    pub(super) lo: Option<(Rat, bool)>,
    pub(super) hi: Option<(Rat, bool)>,
    pub(super) pi_scaled: bool,
    pub(super) excl: Vec<Rat>,
}

impl VDomRange {
    pub(super) fn all_reals() -> Self {
        Self {
            lo: None,
            hi: None,
            pi_scaled: false,
            excl: Vec::new(),
        }
    }

    pub(super) fn is_all_reals(&self) -> bool {
        self.lo.is_none() && self.hi.is_none() && self.excl.is_empty()
    }

    pub(super) fn contains_surd(&self, v: &QuadSurd) -> Option<bool> {
        if self.pi_scaled {
            return None;
        }
        if let Some((lo, inc)) = &self.lo {
            let ord = interval_roots::compare_surds(v, &QuadSurd::from_rat(lo))?;
            if ord == Ordering::Less || (ord == Ordering::Equal && !inc) {
                return Some(false);
            }
        }
        if let Some((hi, inc)) = &self.hi {
            let ord = interval_roots::compare_surds(v, &QuadSurd::from_rat(hi))?;
            if ord == Ordering::Greater || (ord == Ordering::Equal && !inc) {
                return Some(false);
            }
        }
        for e in &self.excl {
            if interval_roots::compare_surds(v, &QuadSurd::from_rat(e))? == Ordering::Equal {
                return Some(false);
            }
        }
        Some(true)
    }
}

struct VQueryTask {
    param: SymbolId,
    param_dom: VDomRange,
    kind: VQKind,
    model: VModel,
}

type SurdSpan = (Option<(QuadSurd, bool)>, Option<(QuadSurd, bool)>);

pub(super) fn is_query_problem_tcb(expr: &Expr) -> bool {
    match expr {
        Expr::FuncCall { name, order: 0, .. } => matches!(
            name.as_str(),
            "forall_rel"
                | "exists_rel"
                | "exists_uniq_rel"
                | "nexists_rel"
                | "set_builder"
                | "and_rel"
        ),
        Expr::Rel(_, l, r) => is_card_opt_tcb(l) || is_card_opt_tcb(r),
        Expr::System(items) if items.len() == 2 => items.iter().any(is_query_problem_tcb),
        _ => false,
    }
}

fn is_card_opt_tcb(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "card_set" | "set_builder" | "opt_min" | "opt_max")
    )
}

/// Independently verifies a Part B transcendental query conclusion step.
pub(super) fn verify_part_b(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if step.kind != StepKind::Conclusion
        || step.before != step.after
        || step.detail.is_some()
        || !step.substeps.is_empty()
        || !step.args.is_empty()
    {
        return None;
    }
    let task = parse_vquery(ctx.original_problem, ctx.target_var)?;
    let expected = compute_expected_intervals_tcb(&task)?;
    let ok = match (&step.obligation, ctx.answer?) {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => expected.is_empty(),
        (Obligation::IntervalSignProof, Answer::IntervalSet { var, intervals }) => {
            var == &task.param
                && !expected.is_empty()
                && exact_intervals_equal_tcb(intervals, &expected)
        }
        (
            Obligation::DomainFilter { discarded },
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
        ) if discarded.is_empty() => exact_roots_equal_tcb(roots, &expected),
        (
            Obligation::RootIsolation { .. },
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
        ) => exact_roots_equal_tcb(roots, &expected),
        _ => false,
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn compute_expected_intervals_tcb(task: &VQueryTask) -> Option<Vec<SurdSpan>> {
    let mut crit_polys = Vec::new();
    collect_vmodel_crit_tcb(&task.model, &mut crit_polys)?;
    let mut crit = Vec::new();
    if let Some((lo, _)) = &task.param_dom.lo {
        crit.push(QuadSurd::from_rat(lo));
    }
    if let Some((hi, _)) = &task.param_dom.hi {
        crit.push(QuadSurd::from_rat(hi));
    }
    for e in &task.param_dom.excl {
        crit.push(QuadSurd::from_rat(e));
    }
    for p in &crit_polys {
        crit.extend(certified_roots_tcb(p)?);
    }
    let crit = interval_roots::sorted_critical(crit)?;
    if crit.len() > 48 {
        return None;
    }
    let samples = interval_scan::cell_samples(&crit)?;
    let mut open_h = Vec::with_capacity(samples.len());
    for s in &samples {
        open_h
            .push(task.param_dom.contains_surd(s)? && eval_vmodel_tcb(&task.model, task.kind, s)?);
    }
    let mut pt_h = Vec::with_capacity(crit.len());
    for c in &crit {
        pt_h.push(task.param_dom.contains_surd(c)? && eval_vmodel_tcb(&task.model, task.kind, c)?);
    }
    assemble_surd_spans(&crit, &open_h, &pt_h)
}

fn assemble_surd_spans(crit: &[QuadSurd], open_h: &[bool], pt_h: &[bool]) -> Option<Vec<SurdSpan>> {
    if open_h.len() != crit.len() + 1 || pt_h.len() != crit.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut cur_lo: Option<Option<(QuadSurd, bool)>> = open_h[0].then_some(None);
    for (i, c) in crit.iter().enumerate() {
        match (cur_lo.take(), pt_h[i], open_h[i + 1]) {
            (Some(lo), true, true) => cur_lo = Some(lo),
            (Some(lo), true, false) => out.push((lo, Some((c.clone(), true)))),
            (Some(lo), false, true) => {
                out.push((lo, Some((c.clone(), false))));
                cur_lo = Some(Some((c.clone(), false)));
            }
            (Some(lo), false, false) => out.push((lo, Some((c.clone(), false)))),
            (None, true, true) => cur_lo = Some(Some((c.clone(), true))),
            (None, true, false) => out.push((Some((c.clone(), true)), Some((c.clone(), true)))),
            (None, false, true) => cur_lo = Some(Some((c.clone(), false))),
            (None, false, false) => {}
        }
    }
    if let Some(lo) = cur_lo {
        out.push((lo, None));
    }
    Some(out)
}

fn exact_intervals_equal_tcb(claimed: &[Interval], expected: &[SurdSpan]) -> bool {
    if claimed.len() != expected.len() {
        return false;
    }
    claimed.iter().zip(expected).all(|(iv, (elo, ehi))| {
        bound_eq_tcb(iv.lower(), elo.as_ref(), true)
            && bound_eq_tcb(iv.upper(), ehi.as_ref(), false)
    })
}

fn bound_eq_tcb(b: &Bound, exp: Option<&(QuadSurd, bool)>, is_lo: bool) -> bool {
    match (b.endpoint(), exp) {
        (Endpoint::NegInf, None) if is_lo => !b.is_inclusive(),
        (Endpoint::PosInf, None) if !is_lo => !b.is_inclusive(),
        (Endpoint::Finite(e), Some((ev, ei))) => {
            b.is_inclusive() == *ei
                && exact_eval::constant_expr_value(e).is_some_and(|cv| {
                    interval_roots::compare_surds(&cv, ev) == Some(Ordering::Equal)
                })
        }
        _ => false,
    }
}

fn exact_roots_equal_tcb(claimed: &[Root], expected: &[SurdSpan]) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    let mut exp_pts = Vec::with_capacity(expected.len());
    for (lo, hi) in expected {
        let (Some((a, true)), Some((b, true))) = (lo, hi) else {
            return false;
        };
        if interval_roots::compare_surds(a, b) != Some(Ordering::Equal) {
            return false;
        }
        exp_pts.push(a);
    }
    let mut used = vec![false; exp_pts.len()];
    for r in claimed {
        if r.multiplicity != 1 {
            return false;
        }
        let Some(cv) = exact_eval::constant_expr_value(&r.expr) else {
            return false;
        };
        let Some(pos) = exp_pts.iter().enumerate().position(|(i, ev)| {
            !used[i] && interval_roots::compare_surds(&cv, ev) == Some(Ordering::Equal)
        }) else {
            return false;
        };
        used[pos] = true;
    }
    true
}

fn parse_vquery(input: &Expr, opt_target: Option<&SymbolId>) -> Option<VQueryTask> {
    let (p_hint, p_dom, core) = unwrap_outer_tcb(input);
    let (kind, x_var, x_dom, body) = parse_core_tcb(&core)?;
    let mut syms = body.free_symbols();
    syms.remove(&x_var);
    let param = match p_hint {
        Some(p) => {
            if !syms.is_empty() && (syms.len() != 1 || !syms.contains(&p)) {
                return None;
            }
            p
        }
        None => {
            if syms.len() != 1 {
                return None;
            }
            syms.into_iter().next()?
        }
    };
    if opt_target.is_some_and(|t| t != &param) {
        return None;
    }
    let model = build_vmodel_tcb(&body, &x_var, &x_dom, &param, kind)?;
    Some(VQueryTask {
        param,
        param_dom: p_dom,
        kind,
        model,
    })
}
