//! Independent TCB CAD verifier and exact interval/root equality checker for Part B queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use super::super::param_claim::Grid;
use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::obligations::VerificationContext;
use super::super::{interval_roots, interval_scan};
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
    let task = parse_vquery(ctx.original_problem, ctx.target_var)?;
    let crit = query_grid(&task)?;
    let samples = interval_scan::cell_samples(&crit)?;
    let grid = Grid {
        cuts: &crit,
        samples: &samples,
        integer: false,
    };
    Some(
        grid.verify(ctx, step, &task.param, "param_v43_trans_query", |p| {
            Some(task.param_dom.contains_surd(p)? && eval_vmodel_tcb(&task.model, task.kind, p)?)
        }),
    )
}

fn query_grid(task: &VQueryTask) -> Option<Vec<QuadSurd>> {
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
    (crit.len() <= 48).then_some(crit)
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
