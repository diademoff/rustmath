//! Intrinsic domain collection and branch substitution helpers for `param_v43_trans`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Bound, Completeness, Condition, Constraint, Domain, Endpoint, Expr, FuncKind, Guard,
    Interval, MathConst, PeriodicFamily, PeriodicInterval, RelOp, Root, SymbolId,
};

use super::util::{as_exact_rat, clean_expr, subst_expr};

/// Applies a map of symbol substitutions sequentially to `expr`.
pub(super) fn apply_bindings(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>) -> Expr {
    let mut cur = expr.clone();
    for (s, val) in bindings {
        cur = subst_expr(&cur, s, val);
    }
    cur
}

/// Substitutes point-branch parameter bindings into an `Answer`.
pub(super) fn substitute_answer(
    ans: &Answer,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Option<Answer> {
    if bindings.is_empty() {
        return Some(ans.clone());
    }
    match ans {
        Answer::RootSet {
            roots,
            completeness,
        } => Some(sub_root_set(roots, *completeness, bindings)),
        Answer::IntervalSet { var, intervals } => sub_interval_set(var, intervals, bindings),
        Answer::PeriodicSet {
            var,
            families,
            completeness,
        } => Some(sub_periodic_set(var, families, *completeness, bindings)),
        Answer::PeriodicIntervalSet { var, intervals } => {
            Some(sub_periodic_ivs(var, intervals, bindings))
        }
        other => Some(other.clone()),
    }
}

fn sub_root_set(
    roots: &[Root],
    completeness: Completeness,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Answer {
    let mut out: Vec<Root> = roots
        .iter()
        .map(|r| Root {
            expr: clean_expr(apply_bindings(&r.expr, bindings)),
            multiplicity: r.multiplicity,
        })
        .collect();
    out.sort_by(|a, b| a.expr.cmp(&b.expr));
    Answer::RootSet {
        roots: out,
        completeness,
    }
}

fn sub_interval_set(
    var: &SymbolId,
    intervals: &[Interval],
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Option<Answer> {
    let mut out = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let lo = sub_bound(iv.lower(), bindings);
        let hi = sub_bound(iv.upper(), bindings);
        out.push(Interval::new(lo, hi).ok()?);
    }
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: out,
    })
}

fn sub_periodic_set(
    var: &SymbolId,
    families: &[PeriodicFamily],
    completeness: Completeness,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Answer {
    Answer::PeriodicSet {
        var: var.clone(),
        families: families
            .iter()
            .map(|f| PeriodicFamily {
                base: clean_expr(apply_bindings(&f.base, bindings)),
                period: clean_expr(apply_bindings(&f.period, bindings)),
                param: f.param.clone(),
            })
            .collect(),
        completeness,
    }
}

fn sub_periodic_ivs(
    var: &SymbolId,
    intervals: &[PeriodicInterval],
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Answer {
    Answer::PeriodicIntervalSet {
        var: var.clone(),
        intervals: intervals
            .iter()
            .map(|iv| PeriodicInterval {
                lower: clean_expr(apply_bindings(&iv.lower, bindings)),
                upper: clean_expr(apply_bindings(&iv.upper, bindings)),
                lower_closed: iv.lower_closed,
                upper_closed: iv.upper_closed,
                period: clean_expr(apply_bindings(&iv.period, bindings)),
                param: iv.param.clone(),
            })
            .collect(),
    }
}

fn sub_bound(b: &Bound, bindings: &BTreeMap<SymbolId, Expr>) -> Bound {
    match b.endpoint() {
        Endpoint::NegInf => Bound::neg_inf(),
        Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(e) => {
            let sub = clean_expr(apply_bindings(e, bindings));
            if b.is_inclusive() {
                Bound::closed(sub)
            } else {
                Bound::open(sub)
            }
        }
    }
}

/// Builds a branch domain from the problem's intrinsic domain and the branch's guard constraints.
pub(super) fn build_branch_domain(intrinsic: &Domain, cond: &Condition) -> Domain {
    let mut dom = intrinsic.clone();
    for g in cond.guards() {
        dom.insert(guard_to_constraint(g));
    }
    dom
}

fn guard_to_constraint(g: &Guard) -> Constraint {
    match g.op() {
        RelOp::Eq => Constraint::Zero(g.lhs().clone()),
        RelOp::Neq => Constraint::NonZero(g.lhs().clone()),
        RelOp::Gt => Constraint::Positive(g.lhs().clone()),
        RelOp::Ge => Constraint::NonNegative(g.lhs().clone()),
        RelOp::Lt => Constraint::Negative(g.lhs().clone()),
        RelOp::Le => Constraint::NonNegative(Expr::mul(vec![Expr::int(-1), g.lhs().clone()])),
    }
}

/// Collects intrinsic real-domain constraints for a transcendental problem.
pub(super) fn intrinsic_domain(expr: &Expr) -> Domain {
    let mut dom = Domain::real();
    collect_dom(expr, &mut dom);
    dom
}

fn collect_dom(expr: &Expr, dom: &mut Domain) {
    match expr {
        Expr::Pow(b, e) => {
            collect_pow_dom(b, e, dom);
            collect_dom(b, dom);
            collect_dom(e, dom);
        }
        Expr::Func(k, args) => {
            collect_func_dom(*k, args, dom);
            for a in args {
                collect_dom(a, dom);
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            for x in xs {
                collect_dom(x, dom);
            }
        }
        Expr::Rel(_, l, r) => {
            collect_dom(l, dom);
            collect_dom(r, dom);
        }
        Expr::FuncCall { args, .. } => {
            for a in args {
                collect_dom(a, dom);
            }
        }
        _ => {}
    }
}

fn collect_pow_dom(base: &Expr, exp: &Expr, dom: &mut Domain) {
    if let Some(r) = as_exact_rat(exp) {
        if (r.is_negative() || r.is_zero()) && !base.free_symbols().is_empty() {
            dom.insert(Constraint::NonZero(base.clone()));
        }
        if r.denom().to_i64().is_some_and(|d| d % 2 == 0) && !base.free_symbols().is_empty() {
            dom.insert(Constraint::NonNegative(base.clone()));
        }
    } else if !base.free_symbols().is_empty() {
        dom.insert(Constraint::Positive(base.clone()));
    }
}

fn collect_func_dom(kind: FuncKind, args: &[Expr], dom: &mut Domain) {
    match (kind, args) {
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonNegative(a.clone()));
        }
        (FuncKind::Ln | FuncKind::Log10, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::Positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => {
            if !a.free_symbols().is_empty() {
                dom.insert(Constraint::Positive(a.clone()));
            }
            if !b.free_symbols().is_empty()
                && !matches!(b, Expr::Const(MathConst::E | MathConst::Pi))
            {
                dom.insert(Constraint::Positive(b.clone()));
                dom.insert(Constraint::NonZero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
        (FuncKind::Tan | FuncKind::Sec, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonZero(Expr::func(
                FuncKind::Cos,
                vec![a.clone()],
            )));
        }
        (FuncKind::Cot | FuncKind::Csc, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonZero(Expr::func(
                FuncKind::Sin,
                vec![a.clone()],
            )));
        }
        (FuncKind::Asin | FuncKind::Acos, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonNegative(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(a.clone(), Expr::int(2))]),
            ])));
        }
        _ => {}
    }
}
