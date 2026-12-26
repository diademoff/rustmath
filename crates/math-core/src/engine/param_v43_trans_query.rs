//! Part B parametric transcendental quantifier & root-count query solver (`param_v43_trans`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, Interval, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::build::{assemble_intervals, finalize_part_b};
use super::query_eval::{collect_model_crit, eval_model_at};
use super::query_parse::{parse_core_query, unwrap_outer_param};
use super::query_sub::{TransModel, build_trans_model};
use super::roots::{cell_samples_surd, certified_poly_roots, sort_dedup_surds};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum QKind {
    ForAll,
    Exists,
    NotExists,
    ExistsUnique,
    Card(RelOp, usize),
}

/// Real-line interval for parameter or bound-variable domain.
#[derive(Clone, Debug)]
pub(super) struct DomRange {
    pub(super) lo: Option<(Rat, bool)>,
    pub(super) hi: Option<(Rat, bool)>,
    pub(super) pi_scaled: bool,
    pub(super) excl: Vec<Rat>,
}

impl DomRange {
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
            let ord = v.cmp_real(&QuadSurd::from_rat(lo)).ok()?;
            if ord == core::cmp::Ordering::Less || (ord == core::cmp::Ordering::Equal && !inc) {
                return Some(false);
            }
        }
        if let Some((hi, inc)) = &self.hi {
            let ord = v.cmp_real(&QuadSurd::from_rat(hi)).ok()?;
            if ord == core::cmp::Ordering::Greater || (ord == core::cmp::Ordering::Equal && !inc) {
                return Some(false);
            }
        }
        for e in &self.excl {
            if v.cmp_real(&QuadSurd::from_rat(e)).ok()? == core::cmp::Ordering::Equal {
                return Some(false);
            }
        }
        Some(true)
    }
}

struct TransQueryTask {
    param: SymbolId,
    param_dom: DomRange,
    kind: QKind,
    model: TransModel,
}

/// Quick syntactic check for Part B quantifier / cardinality / opt-threshold inputs.
pub(super) fn is_query_candidate(expr: &Expr) -> bool {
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
        Expr::Rel(_, l, r) => is_card_opt_set(l) || is_card_opt_set(r),
        Expr::System(items) if items.len() == 2 => items.iter().any(is_query_candidate),
        _ => false,
    }
}

fn is_card_opt_set(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "card_set" | "set_builder" | "opt_min" | "opt_max")
    )
}

/// Attempts to parse and solve a Part B transcendental parametric query.
pub(super) fn try_solve_query(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(task) = parse_query(input, opts.target_var()) else {
        return Ok(None);
    };
    let Some(intervals) = solve_query(&task) else {
        return Ok(None);
    };
    Ok(finalize_part_b(input, &task.param, intervals))
}

fn solve_query(task: &TransQueryTask) -> Option<Vec<Interval>> {
    let mut crit_polys = Vec::new();
    collect_model_crit(&task.model, &mut crit_polys)?;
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
        crit.extend(certified_poly_roots(p)?);
    }
    let crit = sort_dedup_surds(crit)?;
    if crit.len() > 48 {
        return None;
    }
    let samples = cell_samples_surd(&crit)?;
    let mut open_holds = Vec::with_capacity(samples.len());
    for s in &samples {
        let ok = task.param_dom.contains_surd(s)? && eval_model_at(&task.model, task.kind, s)?;
        open_holds.push(ok);
    }
    let mut pt_holds = Vec::with_capacity(crit.len());
    for c in &crit {
        let ok = task.param_dom.contains_surd(c)? && eval_model_at(&task.model, task.kind, c)?;
        pt_holds.push(ok);
    }
    assemble_intervals(&crit, &open_holds, &pt_holds)
}

fn parse_query(input: &Expr, opt_target: Option<&SymbolId>) -> Option<TransQueryTask> {
    let (param_hint, param_dom, core) = unwrap_outer_param(input);
    let (kind, x_var, x_dom, body) = parse_core_query(&core)?;
    let mut syms = body.free_symbols();
    syms.remove(&x_var);
    let param = match param_hint {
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
    let model = build_trans_model(&body, &x_var, &x_dom, &param, kind)?;
    Some(TransQueryTask {
        param,
        param_dom,
        kind,
        model,
    })
}
