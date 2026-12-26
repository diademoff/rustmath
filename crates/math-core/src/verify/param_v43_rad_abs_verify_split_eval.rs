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

use super::ir::{EndSpec, RBound, RadNum, RealIv, RealSet, RelAtom, SplitTask, VarDom};
use super::num::{cmp_rad, rel_holds};
use super::parse::{contains_rad_or_abs, math_free_symbols};
use super::parse_expr::{flatten_chained_rel, parse_rad_abs_expr, rat_to_expr};
use super::parse_set::flip_op;

use super::super::domain_check::substitute_expr;
use super::super::exact_eval::{constant_expr_value, eval_at_point};
use super::super::param_partition::constant_root;

/// Independently evaluates a claimed branch `Answer` at `param = p_val` into a `RealSet`.
pub(super) fn eval_answer_at(
    answer: &Answer,
    var: &SymbolId,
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
        } if !roots.is_empty() => eval_roots_at(roots, param, p_val),
        Answer::IntervalSet {
            var: ans_var,
            intervals,
        } if ans_var == var && !intervals.is_empty() => eval_intervals_at(intervals, param, p_val),
        _ => None,
    }
}

fn eval_roots_at(roots: &[Root], param: Option<&SymbolId>, p_val: &QuadSurd) -> Option<RealSet> {
    let mut vals: Vec<QuadSurd> = Vec::with_capacity(roots.len());
    for root in roots {
        if root.multiplicity == 0 {
            return None;
        }
        let v = eval_param_expr(&root.expr, param, p_val)?;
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
        let uni = UniPoly::from_expr(g.lhs(), param).ok()??;
        let val = uni.eval_surd(p_val).ok()?;
        let ord = val.sign_real().ok()?;
        if !rel_holds(g.op(), ord) {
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
            if let Some((sym, r)) = constant_root(g.lhs())
                && &sym == param
            {
                pts.push(QuadSurd::from_rat(&r));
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
        let Ok(Some(uni)) = UniPoly::from_expr(expr, param) else {
            continue;
        };
        if uni.degree() != Some(1) {
            continue;
        }
        let lead = uni.coeff(1);
        let root = uni.coeff(0).neg_val().checked_div(&lead).ok()?;
        let eff = if lead.is_negative() { flip_op(op) } else { op };
        let surd = QuadSurd::from_rat(&root);
        pts.push(surd.clone());
        let piece = linear_rel_set(eff, RadNum::from_surd(surd))?;
        region = region.intersect(&piece)?;
    }
    Some((region, pts))
}

fn linear_rel_set(op: RelOp, root: RadNum) -> Option<RealSet> {
    match op {
        RelOp::Eq => Some(RealSet::point(root)),
        RelOp::Neq => RealSet::point(root).complement(),
        RelOp::Gt => RealSet::from_raw(vec![RealIv {
            lo: RBound::Finite {
                val: root,
                incl: false,
            },
            hi: RBound::PosInf,
        }]),
        RelOp::Ge => RealSet::from_raw(vec![RealIv {
            lo: RBound::Finite {
                val: root,
                incl: true,
            },
            hi: RBound::PosInf,
        }]),
        RelOp::Lt => RealSet::from_raw(vec![RealIv {
            lo: RBound::NegInf,
            hi: RBound::Finite {
                val: root,
                incl: false,
            },
        }]),
        RelOp::Le => RealSet::from_raw(vec![RealIv {
            lo: RBound::NegInf,
            hi: RBound::Finite {
                val: root,
                incl: true,
            },
        }]),
    }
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

struct BoundAcc {
    lo: EndSpec,
    lo_i: bool,
    hi: EndSpec,
    hi_i: bool,
}

impl BoundAcc {
    fn all() -> Self {
        Self {
            lo: EndSpec::NegInf,
            lo_i: false,
            hi: EndSpec::PosInf,
            hi_i: false,
        }
    }

    fn apply(&mut self, op: RelOp, poly: UniPoly) -> Option<()> {
        match op {
            RelOp::Gt => {
                self.lo = EndSpec::Poly(poly);
                self.lo_i = false;
            }
            RelOp::Ge => {
                self.lo = EndSpec::Poly(poly);
                self.lo_i = true;
            }
            RelOp::Lt => {
                self.hi = EndSpec::Poly(poly);
                self.hi_i = false;
            }
            RelOp::Le => {
                self.hi = EndSpec::Poly(poly);
                self.hi_i = true;
            }
            _ => return None,
        }
        Some(())
    }
}

fn parse_guarded_system(items: &[Expr], var: &SymbolId, param: &SymbolId) -> Option<SplitTask> {
    let mut main_rel: Option<RelAtom> = None;
    let mut p_acc = BoundAcc::all();
    let mut x_acc = BoundAcc::all();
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
        param_dom: VarDom::single(p_acc.lo, p_acc.lo_i, p_acc.hi, p_acc.hi_i),
        x_dom: VarDom::single(x_acc.lo, x_acc.lo_i, x_acc.hi, x_acc.hi_i),
        rel: main_rel?,
    })
}

fn apply_param_bound(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    param: &SymbolId,
    acc: &mut BoundAcc,
) -> Option<()> {
    let diff = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
    let uni = UniPoly::from_expr(&diff, param).ok()??;
    if uni.degree() != Some(1) {
        return None;
    }
    let lead = uni.coeff(1);
    let root = uni.coeff(0).neg_val().checked_div(&lead).ok()?;
    let eff = if lead.is_negative() { flip_op(op) } else { op };
    acc.apply(eff, UniPoly::constant(root))
}

fn apply_x_bound(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    acc: &mut BoundAcc,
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
    acc.apply(eff, poly).is_some()
}
