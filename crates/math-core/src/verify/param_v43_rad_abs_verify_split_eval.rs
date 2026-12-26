//! Independent TCB answer specialization, guard evaluation, branch parameter-region
//! extraction, and Part A split-task parsing.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, ConditionalBranch, Constraint, Domain, Endpoint,
    Expr, Interval, RelOp, Root, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::ir::{RBound, RadNum, RealIv, RealSet, RelAtom, SplitTask, VarDom};
use super::num::{cmp_rad, rel_holds};
use super::parse::{contains_rad_or_abs, math_free_symbols};
use super::parse_expr::{flatten_chained_rel, parse_rad_abs_expr, rat_to_expr};
use super::parse_set::flip_op;

use super::super::domain_check::substitute_expr;
use super::super::exact_eval::{constant_expr_value, eval_at_point};
use super::super::param_partition_1d::linear_boundary;

/// Independently evaluates a claimed branch `Answer` at `param = p_val` into a `RealSet`.
pub(super) fn eval_answer_at(
    answer: &Answer,
    task: &SplitTask,
    param: Option<&SymbolId>,
    p_val: &QuadSurd,
) -> Option<RealSet> {
    match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(RealSet::empty()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if !roots.is_empty() => eval_roots_at(roots, task, param, p_val),
        Answer::IntervalSet {
            var: ans_var,
            intervals,
        } if ans_var == &task.var && !intervals.is_empty() => {
            eval_intervals_at(intervals, param, p_val)
        }
        _ => None,
    }
}

/// If a quadratic has a repeated root it must be its unique stationary point.
/// Set membership is established independently by the sign chart.
fn stationary_root(task: &SplitTask, p: &QuadSurd) -> Option<Option<QuadSurd>> {
    use super::ir::RadAbsExpr;
    let (RadAbsExpr::Poly(l), RadAbsExpr::Poly(r)) = (&task.rel.lhs, &task.rel.rhs) else {
        return Some(None);
    };
    let poly = super::bipoly::bipoly_sub(l, r)?;
    if poly.deg_x()? > 2 {
        return None;
    }
    let a = poly.coeff(2).eval_surd(p).ok()?;
    if a.is_zero() {
        return Some(None);
    }
    let b = poly.coeff(1).checked_neg().ok()?.eval_surd(p).ok()?;
    Some(Some(b.checked_div(&a.checked_add(&a).ok()?).ok()?))
}

fn eval_roots_at(
    roots: &[Root],
    task: &SplitTask,
    param: Option<&SymbolId>,
    p_val: &QuadSurd,
) -> Option<RealSet> {
    let mut vals: Vec<QuadSurd> = Vec::with_capacity(roots.len());
    let stationary = stationary_root(task, p_val)?;
    for root in roots {
        let v = eval_param_expr(&root.expr, param, p_val)?;
        let repeated = stationary
            .as_ref()
            .map(|s| s.cmp_real(&v))
            .transpose()
            .ok()?
            == Some(Ordering::Equal);
        if root.multiplicity != 1 + u8::from(repeated) {
            return None;
        }
        if vals
            .iter()
            .any(|prev| prev.cmp_real(&v).ok() == Some(Ordering::Equal))
        {
            return None;
        }
        vals.push(v);
    }
    let raw: Vec<RealIv> = vals
        .into_iter()
        .map(|v| {
            let rn = RadNum::from_surd(v);
            RealIv {
                lo: RBound::Finite {
                    val: rn.clone(),
                    incl: true,
                },
                hi: RBound::Finite {
                    val: rn,
                    incl: true,
                },
            }
        })
        .collect();
    RealSet::from_raw(raw)
}

fn eval_intervals_at(
    intervals: &[Interval],
    param: Option<&SymbolId>,
    p_val: &QuadSurd,
) -> Option<RealSet> {
    let mut raw = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let lo = eval_ep(
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
            param,
            p_val,
        )?;
        let hi = eval_ep(
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
            param,
            p_val,
        )?;
        if let (RBound::Finite { val: a, incl: ai }, RBound::Finite { val: b, incl: bi }) =
            (&lo, &hi)
        {
            match cmp_rad(a, b)? {
                Ordering::Less => {}
                Ordering::Equal if *ai && *bi => {}
                _ => return None,
            }
        }
        raw.push(RealIv { lo, hi });
    }
    RealSet::from_raw(raw)
}

fn eval_ep(
    ep: &Endpoint,
    incl: bool,
    param: Option<&SymbolId>,
    p_val: &QuadSurd,
) -> Option<RBound> {
    match ep {
        Endpoint::NegInf => Some(RBound::NegInf),
        Endpoint::PosInf => Some(RBound::PosInf),
        Endpoint::Finite(expr) => Some(RBound::Finite {
            val: RadNum::from_surd(eval_param_expr(expr, param, p_val)?),
            incl,
        }),
    }
}

fn eval_param_expr(expr: &Expr, param: Option<&SymbolId>, p_val: &QuadSurd) -> Option<QuadSurd> {
    let Some(p) = param else {
        return constant_expr_value(expr);
    };
    if !expr.free_symbols().contains(p) {
        return constant_expr_value(expr);
    }
    if p_val.b().is_zero() {
        let sub = substitute_expr(expr, p, &rat_to_expr(p_val.a()));
        return constant_expr_value(&sub);
    }
    eval_at_point(expr, p, p_val)
}

/// Evaluates whether every guard in `cond` holds at `param = p_val`.
pub(super) fn condition_holds_at(
    cond: &Condition,
    param: &SymbolId,
    p_val: &QuadSurd,
) -> Option<bool> {
    for g in cond.guards() {
        let holds = if let Some((op, root)) = linear_boundary(g.lhs(), g.op(), param) {
            rel_holds(op, p_val.cmp_real(&root).ok()?)
        } else {
            let uni = UniPoly::from_expr(g.lhs(), param).ok()??;
            rel_holds(g.op(), uni.eval_surd(p_val).ok()?.sign_real().ok()?)
        };
        if !holds {
            return Some(false);
        }
    }
    Some(true)
}

/// Collects all exact guard boundary parameter values across every conditional branch.
pub(super) fn collect_guard_points(
    branches: &[ConditionalBranch],
    param: &SymbolId,
) -> Option<Vec<QuadSurd>> {
    let mut pts = Vec::new();
    for b in branches {
        for g in b.condition.guards() {
            if let Some((_, root)) = linear_boundary(g.lhs(), g.op(), param) {
                pts.push(root);
                continue;
            }
            let uni = UniPoly::from_expr(g.lhs(), param).ok()??;
            pts.extend(super::num::certified_poly_roots(&uni)?);
        }
    }
    Some(pts)
}

/// Extracts the exact 1D parameter region `RealSet` implied by pure-`param` constraints.
pub(super) fn extract_branch_param_region(
    domain: &Domain,
    param: &SymbolId,
) -> Option<(RealSet, Vec<QuadSurd>)> {
    let mut region = RealSet::all();
    let mut pts = Vec::new();
    for c in &domain.constraints {
        let (op, expr) = match c {
            Constraint::Zero(e) => (RelOp::Eq, e),
            Constraint::NonZero(e) => (RelOp::Neq, e),
            Constraint::Positive(e) => (RelOp::Gt, e),
            Constraint::NonNegative(e) => (RelOp::Ge, e),
            Constraint::Negative(e) => (RelOp::Lt, e),
        };
        let syms = expr.free_symbols();
        if syms.len() != 1 || !syms.contains(param) {
            continue;
        }
        let Some((eff, surd)) = linear_boundary(expr, op, param) else {
            continue;
        };
        pts.push(surd.clone());
        let piece = RealSet::relation(eff, RadNum::from_surd(surd))?;
        region = region.intersect(&piece)?;
    }
    Some((region, pts))
}

pub(super) fn parse_split_task(input: &Expr, var: &SymbolId) -> Option<SplitTask> {
    let syms = math_free_symbols(input);
    if syms.len() != 2 || !syms.contains(var) {
        return None;
    }
    let param = syms.into_iter().find(|s| s != var)?;
    parse_split_with_param(input, var, &param)
}

pub(super) fn parse_concrete_task(
    input: &Expr,
    var: &SymbolId,
    dummy: &SymbolId,
) -> Option<SplitTask> {
    parse_split_with_param(input, var, dummy)
}

fn parse_split_with_param(input: &Expr, var: &SymbolId, param: &SymbolId) -> Option<SplitTask> {
    match input {
        Expr::Rel(op, l, r) => {
            if matches!(l.as_ref(), Expr::Rel(..)) || matches!(r.as_ref(), Expr::Rel(..)) {
                return None;
            }
            Some(SplitTask {
                var: var.clone(),
                param: param.clone(),
                param_dom: VarDom::all_reals(),
                x_dom: VarDom::all_reals(),
                rel: RelAtom {
                    op: *op,
                    lhs: parse_rad_abs_expr(l, var, param, 0)?,
                    rhs: parse_rad_abs_expr(r, var, param, 0)?,
                },
            })
        }
        Expr::System(items) if items.len() >= 2 => parse_guarded_system(items, var, param),
        _ => None,
    }
}

fn parse_guarded_system(items: &[Expr], var: &SymbolId, param: &SymbolId) -> Option<SplitTask> {
    let mut main_rel: Option<RelAtom> = None;
    let mut p_acc = VarDom::all_reals();
    let mut x_acc = VarDom::all_reals();
    for item in items {
        let mut parts = Vec::new();
        flatten_chained_rel(item, &mut parts);
        if parts.is_empty() {
            return None;
        }
        for (op, l, r) in parts {
            let has_x = l.free_symbols().contains(var) || r.free_symbols().contains(var);
            if !has_x {
                apply_param_bound(op, &l, &r, param, &mut p_acc)?;
            } else if !contains_rad_or_abs(&l)
                && !contains_rad_or_abs(&r)
                && op != RelOp::Eq
                && apply_x_bound(op, &l, &r, var, param, &mut x_acc)
            {
                continue;
            } else {
                if main_rel.is_some() {
                    return None;
                }
                main_rel = Some(RelAtom {
                    op,
                    lhs: parse_rad_abs_expr(&l, var, param, 0)?,
                    rhs: parse_rad_abs_expr(&r, var, param, 0)?,
                });
            }
        }
    }
    Some(SplitTask {
        var: var.clone(),
        param: param.clone(),
        param_dom: p_acc,
        x_dom: x_acc,
        rel: main_rel?,
    })
}

fn apply_param_bound(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    param: &SymbolId,
    acc: &mut VarDom,
) -> Option<()> {
    let diff = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
    let uni = UniPoly::from_expr(&diff, param).ok()??;
    if uni.degree() != Some(1) {
        return None;
    }
    let lead = uni.coeff(1);
    let root = uni.coeff(0).neg_val().checked_div(&lead).ok()?;
    let eff = if lead.is_negative() { flip_op(op) } else { op };
    acc.tighten(eff, UniPoly::constant(root))
}

fn apply_x_bound(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    acc: &mut VarDom,
) -> bool {
    let (eff, b_expr) = if l == &Expr::Symbol(var.clone()) && !r.free_symbols().contains(var) {
        (op, r)
    } else if r == &Expr::Symbol(var.clone()) && !l.free_symbols().contains(var) {
        (flip_op(op), l)
    } else {
        return false;
    };
    let Ok(Some(poly)) = UniPoly::from_expr(b_expr, param) else {
        return false;
    };
    acc.tighten(eff, poly).is_some()
}
