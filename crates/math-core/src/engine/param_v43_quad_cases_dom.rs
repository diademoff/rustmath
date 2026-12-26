//! Branch domain specialization and answer substitution helpers for Part B
//! parametric `Answer::Conditional` solutions.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Constraint, Domain, Endpoint, Expr, Guard, Interval, RelOp,
    Root, SymbolId,
};
use crate::canon::canon;
use crate::num::Rat;

use super::super::parametric_helpers::substitute_into;

pub(super) fn intrinsic_domain(problem: &Expr) -> Domain {
    let mut required = BTreeSet::new();
    collect_neg_pow_denoms(problem, &mut required);
    Domain {
        base_set: BaseSet::Real,
        constraints: required,
    }
}

fn collect_neg_pow_denoms(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    if let Expr::Pow(base, exp) = expr {
        if let Expr::Int(v) = exp.as_ref()
            && v.is_negative()
        {
            out.insert(Constraint::NonZero(base.as_ref().clone()));
        }
        collect_neg_pow_denoms(base, out);
        collect_neg_pow_denoms(exp, out);
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_neg_pow_denoms(item, out);
            }
        }
        Expr::Rel(_, a, b) => {
            collect_neg_pow_denoms(a, out);
            collect_neg_pow_denoms(b, out);
        }
        _ => {}
    }
}

pub(super) fn build_branch_domain(
    intrinsic: &Domain,
    cond: &Condition,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Domain {
    let mut dom = intrinsic.clone();
    if !bindings.is_empty() {
        for c in &intrinsic.constraints {
            dom.insert(specialize_constraint(c, bindings));
        }
    }
    for g in cond.guards() {
        dom.insert(guard_to_constraint(g));
    }
    dom
}

fn specialize_constraint(c: &Constraint, bindings: &BTreeMap<SymbolId, Expr>) -> Constraint {
    let sub = |e: &Expr| substitute_into(e, bindings);
    match c {
        Constraint::NonZero(e) => Constraint::NonZero(sub(e)),
        Constraint::NonNegative(e) => Constraint::NonNegative(sub(e)),
        Constraint::Positive(e) => Constraint::Positive(sub(e)),
        Constraint::Negative(e) => Constraint::Negative(sub(e)),
        Constraint::Zero(e) => Constraint::Zero(sub(e)),
    }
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

/// Mirrors `param_verify::substitute_params` exactly: only monic `s = 0` or `s + c = 0`.
pub(super) fn constant_root_bindings(cond: &Condition) -> BTreeMap<SymbolId, Expr> {
    let mut out = BTreeMap::new();
    for g in cond.guards() {
        if g.op() == RelOp::Eq
            && let Some((sym, val)) = monic_const_root(g.lhs())
        {
            let e = if val.is_integer() {
                Expr::Int(val.numer())
            } else {
                Expr::Rat(val)
            };
            out.insert(sym, e);
        }
    }
    out
}

fn monic_const_root(lhs: &Expr) -> Option<(SymbolId, Rat)> {
    match lhs {
        Expr::Symbol(s) => Some((s.clone(), Rat::zero())),
        Expr::Add(items) if items.len() == 2 => {
            let (mut sym, mut c) = (None, None);
            for it in items {
                match it {
                    Expr::Symbol(s) if sym.is_none() => sym = Some(s.clone()),
                    Expr::Int(v) if c.is_none() => c = Some(Rat::from_int(v.clone())),
                    Expr::Rat(v) if c.is_none() => c = Some(v.clone()),
                    _ => return None,
                }
            }
            Some((sym?, c?.neg_val()))
        }
        _ => None,
    }
}

pub(super) fn substitute_branch_answer(
    answer: &Answer,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Option<Answer> {
    if bindings.is_empty() {
        return Some(answer.clone());
    }
    match answer {
        Answer::IntervalSet { var, intervals } => {
            let mut out = Vec::with_capacity(intervals.len());
            for iv in intervals {
                let lo = sub_bound(iv.lower(), bindings)?;
                let hi = sub_bound(iv.upper(), bindings)?;
                out.push(Interval::new(lo, hi).ok()?);
            }
            Some(Answer::IntervalSet {
                var: var.clone(),
                intervals: out,
            })
        }
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let mut out = Vec::with_capacity(roots.len());
            for r in roots {
                let expr = canon(&substitute_into(&r.expr, bindings)).ok()?;
                out.push(Root {
                    expr,
                    multiplicity: r.multiplicity,
                });
            }
            out.sort_by(|a, b| a.expr.cmp(&b.expr));
            Some(Answer::RootSet {
                roots: out,
                completeness: *completeness,
            })
        }
        other => Some(other.clone()),
    }
}

fn sub_bound(b: &Bound, bindings: &BTreeMap<SymbolId, Expr>) -> Option<Bound> {
    match b.endpoint() {
        Endpoint::NegInf => Some(Bound::neg_inf()),
        Endpoint::PosInf => Some(Bound::pos_inf()),
        Endpoint::Finite(e) => {
            let sub = canon(&substitute_into(e, bindings)).ok()?;
            Some(if b.is_inclusive() {
                Bound::closed(sub)
            } else {
                Bound::open(sub)
            })
        }
    }
}
