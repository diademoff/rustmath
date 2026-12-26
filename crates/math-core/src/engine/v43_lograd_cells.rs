//! Intrinsic domain extraction, 1D cell decomposition, and verified solution
//! construction for `v43_lograd`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Confidence, Constraint, Domain, Expr, FuncKind, MethodId, RelOp, Report, RuleId, Solution,
    Step, SymbolId,
};
use crate::canon::eval::as_rat;
use crate::num::Int;
use crate::verify::{eval_at_point, verify, violated_constraint};

use super::dom::{CritPt, RawSet, Span, sort_dedup_crits};
use super::eval_num::eval_rel_at_f64;
use super::poly::extract_domain_crits;

/// Collects intrinsic variable-dependent domain guards matching `domain_check`.
fn collect_intrinsic_domain(expr: &Expr, var: &SymbolId) -> Domain {
    let mut domain = Domain::real();
    walk_domain(expr, var, &mut domain);
    domain
}

fn walk_domain(expr: &Expr, var: &SymbolId, dom: &mut Domain) {
    match expr {
        Expr::Pow(b, e) => walk_pow_domain(b, e, var, dom),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            if a[0].free_symbols().contains(var) {
                dom.insert(Constraint::non_negative(a[0].clone()));
            }
            walk_domain(&a[0], var, dom);
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let even = as_rat(&a[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .is_none_or(|n| n < 2 || n % 2 == 0);
            if even && a[1].free_symbols().contains(var) {
                dom.insert(Constraint::non_negative(a[1].clone()));
            }
            walk_domain(&a[1], var, dom);
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => {
            if a[0].free_symbols().contains(var) {
                dom.insert(Constraint::positive(a[0].clone()));
            }
            walk_domain(&a[0], var, dom);
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => walk_log_domain(&a[0], &a[1], var, dom),
        _ => {
            let _ = expr.any_child(|c| {
                walk_domain(c, var, dom);
                false
            });
        }
    }
}

fn walk_pow_domain(b: &Expr, e: &Expr, var: &SymbolId, dom: &mut Domain) {
    if b.free_symbols().contains(var) {
        match as_rat(e) {
            Some(r) => {
                if r.is_negative() || r.is_zero() {
                    dom.insert(Constraint::non_zero(b.clone()));
                }
                if r.denom()
                    .checked_rem_euclid(&Int::from_i64(2))
                    .is_ok_and(|m| m.is_zero())
                {
                    dom.insert(Constraint::non_negative(b.clone()));
                }
            }
            None => dom.insert(Constraint::positive(b.clone())),
        }
    }
    walk_domain(b, var, dom);
    walk_domain(e, var, dom);
}

fn walk_log_domain(arg: &Expr, base: &Expr, var: &SymbolId, dom: &mut Domain) {
    if arg.free_symbols().contains(var) {
        dom.insert(Constraint::positive(arg.clone()));
    }
    if base.free_symbols().contains(var) {
        dom.insert(Constraint::positive(base.clone()));
        dom.insert(Constraint::non_zero(Expr::add(vec![
            base.clone(),
            Expr::int(-1),
        ])));
    }
    walk_domain(arg, var, dom);
    walk_domain(base, var, dom);
}

/// Evaluates `raw_input` (`left op right`) at an exact `CritPt` (endpoint or interior).
pub(super) fn eval_rel_at_crit(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    pt: &CritPt,
    at_ep: bool,
) -> Option<bool> {
    if let Some(surd) = &pt.surd {
        let diff = Expr::add(vec![
            left.clone(),
            Expr::mul(vec![Expr::int(-1), right.clone()]),
        ]);
        if let Some(val) = eval_at_point(&diff, var, surd)
            && let Ok(ord) = val.sign_real()
        {
            let dom = collect_intrinsic_domain(raw_input, var);
            if violated_constraint(&dom, raw_input, var, surd).is_none() {
                return Some(rel_holds(op, ord));
            }
        }
    }
    eval_rel_at_f64(op, left, right, var, pt.approx, at_ep)
}

fn rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

/// Builds a coalesced `RawSet` from exact critical points by testing every open
/// cell and every critical point against the untouched `raw_input`.
pub(super) fn build_cells_from_crits(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    mut crits: Vec<CritPt>,
) -> Option<RawSet> {
    crits.extend(extract_domain_crits(raw_input, var));
    let crits = sort_dedup_crits(crits)?;
    if crits.len() > 60 {
        return None;
    }
    let n = crits.len();
    let mut cell_ok = Vec::with_capacity(n + 1);
    if n == 0 {
        cell_ok.push(sample_ray(op, left, right, var, 0.0, 1.0)?);
    } else {
        cell_ok.push(sample_ray(op, left, right, var, crits[0].approx, -1.0)?);
        for pair in crits.windows(2) {
            let mid = 0.5 * (pair[0].approx + pair[1].approx);
            cell_ok.push(eval_rel_at_f64(op, left, right, var, mid, false)?);
        }
        cell_ok.push(sample_ray(op, left, right, var, crits[n - 1].approx, 1.0)?);
    }
    let mut pt_ok = Vec::with_capacity(n);
    for pt in &crits {
        pt_ok.push(eval_rel_at_crit(raw_input, op, left, right, var, pt, true)?);
    }
    assemble_spans(&crits, &cell_ok, &pt_ok)
}

fn sample_ray(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    anchor: f64,
    dir: f64,
) -> Option<bool> {
    for &step in &[1.0, 0.25, 0.05, 5.0] {
        if let Some(ok) = eval_rel_at_f64(op, left, right, var, anchor + dir * step, false) {
            return Some(ok);
        }
    }
    None
}

fn assemble_spans(crits: &[CritPt], cell_ok: &[bool], pt_ok: &[bool]) -> Option<RawSet> {
    let mut spans = Vec::new();
    let mut open: Option<Option<(CritPt, bool)>> = None;
    for i in 0..cell_ok.len() {
        if cell_ok[i] && open.is_none() {
            open = Some(if i == 0 {
                None
            } else {
                Some((crits[i - 1].clone(), pt_ok[i - 1]))
            });
        }
        if i < crits.len() {
            let p = crits[i].clone();
            match (open.take(), cell_ok[i + 1], pt_ok[i]) {
                (Some(lo), true, true) => open = Some(lo),
                (Some(lo), true, false) => {
                    spans.push(Span {
                        lo,
                        hi: Some((p.clone(), false)),
                    });
                    open = Some(Some((p, false)));
                }
                (Some(lo), false, inc) => spans.push(Span {
                    lo,
                    hi: Some((p, inc)),
                }),
                (None, false, true) => spans.push(Span {
                    lo: Some((p.clone(), true)),
                    hi: Some((p, true)),
                }),
                (None, true, inc) => open = Some(Some((p, inc))),
                (None, false, false) => {}
            }
        } else if let Some(lo) = open.take() {
            spans.push(Span { lo, hi: None });
        }
    }
    RawSet::coalesce(spans)
}

/// Builds and independently verifies a `Solution` (`Proved` first, then `Numeric`).
pub(super) fn finalize_solution(
    input: &Expr,
    var: &SymbolId,
    op: RelOp,
    set: &RawSet,
    rule: &'static str,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = set.to_answer(var, op == RelOp::Eq).ok()?;
    let domain = collect_intrinsic_domain(input, var);
    let build = |conf: Confidence| {
        let step = Step::conclusion(
            RuleId::new(rule),
            input.clone(),
            input.clone(),
            obligation.clone(),
            conf,
            Vec::new(),
        );
        Solution {
            problem: input.clone(),
            method,
            target_vars: vec![var.clone()],
            steps: vec![step],
            answer: answer.clone(),
            alternatives: Vec::new(),
            domain: domain.clone(),
            confidence: conf,
            alternative_eligible_count: 1,
        }
    };
    let proved = build(Confidence::Proved);
    let rep = verify(&proved);
    if rep.passed() {
        return Some((proved, rep));
    }
    let numeric = build(Confidence::Numeric);
    let num_rep = verify(&numeric);
    num_rep.passed().then_some((numeric, num_rep))
}
