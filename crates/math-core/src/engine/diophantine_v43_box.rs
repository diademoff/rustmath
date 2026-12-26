//! Bounded Diophantine dispatcher, explicit digit boxes, and 1D radical boxes.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::parse::{
    DiophProblem, IntKind, assignment_satisfies, ceil_rat_i64, const_i64, const_rat, floor_rat_i64,
    rat_map_to_expr_map,
};

#[path = "diophantine_v43_box_elim.rs"]
mod elim;
#[path = "diophantine_v43_box_ellipsoid.rs"]
mod ellipsoid;
#[path = "diophantine_v43_box_polytope.rs"]
mod polytope;

pub(super) const MAX_ENUM_POINTS: i64 = 10_000;
pub(super) use ellipsoid::ceil_sqrt_rat;

/// Dispatches bounded Diophantine strategies.
pub(super) fn try_solve_bounded(
    prob: &DiophProblem,
) -> Result<Option<Vec<BTreeMap<SymbolId, Expr>>>, Unsupported> {
    if let Some(res) = try_explicit_box_with_derived(prob) {
        return Ok(Some(res));
    }
    if let Some(res) = try_1d_radical_box(prob) {
        return Ok(Some(res));
    }
    if let Some(res) = ellipsoid::try_ellipsoid_box(prob) {
        return Ok(Some(res));
    }
    if let Some(res) = ellipsoid::try_1int_1real_ellipse(prob) {
        return Ok(Some(res));
    }
    if let Some(res) = elim::try_2d_elimination_box(prob) {
        return Ok(Some(res));
    }
    if let Some(res) = polytope::try_2d_radical_polytope(prob) {
        return Ok(Some(res));
    }
    Ok(None)
}

fn try_explicit_box_with_derived(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let mut bounds: BTreeMap<SymbolId, (Option<i64>, Option<i64>)> = BTreeMap::new();
    for v in &prob.vars {
        bounds.insert(v.clone(), (prob.var_kind(v).min_int(), None));
    }
    for rel in &prob.rels {
        tighten_single_var_bound(rel, &mut bounds);
    }
    let mut bounded_vars = Vec::new();
    let mut derived: Vec<(SymbolId, MultiPoly)> = Vec::new();
    for v in &prob.vars {
        if let Some((Some(lo), Some(hi))) = bounds.get(v)
            && prob.var_kind(v) != IntKind::Real
            && lo <= hi
        {
            bounded_vars.push((v.clone(), *lo, *hi));
        } else {
            let def = find_explicit_definition(prob, v)?;
            derived.push((v.clone(), def));
        }
    }
    if bounded_vars.is_empty() {
        return None;
    }
    let total = bounded_vars
        .iter()
        .try_fold(1i64, |acc, (_, lo, hi)| acc.checked_mul(hi - lo + 1))?;
    if total <= 0 || total > MAX_ENUM_POINTS {
        return None;
    }
    let mut cur = BTreeMap::new();
    let mut out = Vec::new();
    enumerate_box_with_derived(prob, &bounded_vars, 0, &derived, &mut cur, &mut out);
    Some(out)
}

fn extract_var_bound(rel: &Expr) -> Option<(&SymbolId, Rat, bool, bool)> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    match (lhs.as_ref(), rhs.as_ref()) {
        (Expr::Symbol(s), other) => {
            let r = const_rat(other)?;
            match op {
                RelOp::Ge => Some((s, r, true, false)),
                RelOp::Gt => Some((s, r, true, true)),
                RelOp::Le => Some((s, r, false, false)),
                RelOp::Lt => Some((s, r, false, true)),
                _ => None,
            }
        }
        (other, Expr::Symbol(s)) => {
            let r = const_rat(other)?;
            match op {
                RelOp::Le => Some((s, r, true, false)),
                RelOp::Lt => Some((s, r, true, true)),
                RelOp::Ge => Some((s, r, false, false)),
                RelOp::Gt => Some((s, r, false, true)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn tighten_single_var_bound(
    rel: &Expr,
    bounds: &mut BTreeMap<SymbolId, (Option<i64>, Option<i64>)>,
) {
    let Some((var, val, is_lower, strict)) = extract_var_bound(rel) else {
        return;
    };
    let Some((lo, hi)) = bounds.get_mut(var) else {
        return;
    };
    if is_lower {
        let cand = if strict {
            floor_rat_i64(&val).and_then(|v| v.checked_add(1))
        } else {
            ceil_rat_i64(&val)
        };
        if let Some(c) = cand {
            *lo = Some(lo.map_or(c, |p| p.max(c)));
        }
    } else {
        let cand = if strict {
            ceil_rat_i64(&val).and_then(|v| v.checked_sub(1))
        } else {
            floor_rat_i64(&val)
        };
        if let Some(c) = cand {
            *hi = Some(hi.map_or(c, |p| p.min(c)));
        }
    }
}

fn find_explicit_definition(prob: &DiophProblem, var: &SymbolId) -> Option<MultiPoly> {
    for rel in &prob.rels {
        let Expr::Rel(RelOp::Eq, lhs, rhs) = rel else {
            continue;
        };
        let other = if matches!(lhs.as_ref(), Expr::Symbol(s) if s == var) {
            rhs.as_ref()
        } else if matches!(rhs.as_ref(), Expr::Symbol(s) if s == var) {
            lhs.as_ref()
        } else {
            continue;
        };
        if !other.free_symbols().contains(var)
            && let Ok(Some(poly)) = MultiPoly::from_expr(other)
        {
            return Some(poly);
        }
    }
    None
}

pub(super) fn enumerate_box_with_derived(
    prob: &DiophProblem,
    boxes: &[(SymbolId, i64, i64)],
    idx: usize,
    derived: &[(SymbolId, MultiPoly)],
    cur: &mut BTreeMap<SymbolId, Rat>,
    out: &mut Vec<BTreeMap<SymbolId, Expr>>,
) {
    if idx == boxes.len() {
        let mut full = cur.clone();
        for (sym, poly) in derived {
            let Ok(v) = poly.eval(&full) else { return };
            full.insert(sym.clone(), v);
        }
        if assignment_satisfies(prob, &full) {
            out.push(rat_map_to_expr_map(&full));
        }
        return;
    }
    let (ref sym, lo, hi) = boxes[idx];
    for x in lo..=hi {
        cur.insert(sym.clone(), Rat::from_i64(x));
        enumerate_box_with_derived(prob, boxes, idx + 1, derived, cur, out);
    }
    cur.remove(sym);
}

fn try_1d_radical_box(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if prob.vars.len() != 1 || !prob.all_integer() {
        return None;
    }
    let v = &prob.vars[0];
    let mut lo = prob.var_kind(v).min_int();
    let mut hi: Option<i64> = None;
    for rel in &prob.rels {
        collect_even_radicand_bounds(rel, v, &mut lo, &mut hi)?;
    }
    let (a, b) = (lo?, hi?);
    if a > b || b - a > MAX_ENUM_POINTS {
        return None;
    }
    let mut out = Vec::new();
    for x in a..=b {
        let mut m = BTreeMap::new();
        m.insert(v.clone(), Rat::from_i64(x));
        if assignment_satisfies(prob, &m) {
            out.push(rat_map_to_expr_map(&m));
        }
    }
    Some(out)
}

fn collect_even_radicand_bounds(
    expr: &Expr,
    var: &SymbolId,
    lo: &mut Option<i64>,
    hi: &mut Option<i64>,
) -> Option<()> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            tighten_linear_nonneg(&args[0], var, lo, hi);
            collect_even_radicand_bounds(&args[0], var, lo, hi)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if const_i64(&args[0]).is_some_and(|d| d >= 2 && d % 2 == 0) {
                tighten_linear_nonneg(&args[1], var, lo, hi);
            }
            collect_even_radicand_bounds(&args[1], var, lo, hi)
        }
        Expr::Rel(_, l, r) => {
            collect_even_radicand_bounds(l, var, lo, hi)?;
            collect_even_radicand_bounds(r, var, lo, hi)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_even_radicand_bounds(x, var, lo, hi)?;
            }
            Some(())
        }
        Expr::Pow(b, e) => {
            collect_even_radicand_bounds(b, var, lo, hi)?;
            collect_even_radicand_bounds(e, var, lo, hi)
        }
        _ => Some(()),
    }
}

fn tighten_linear_nonneg(rad: &Expr, var: &SymbolId, lo: &mut Option<i64>, hi: &mut Option<i64>) {
    let Ok(Some(p)) = UniPoly::from_expr(rad, var) else {
        return;
    };
    if p.degree() != Some(1) {
        return;
    }
    let Ok(root) = p.coeff(0).neg_val().checked_div(&p.coeff(1)) else {
        return;
    };
    if p.coeff(1).is_positive() {
        if let Some(c) = ceil_rat_i64(&root) {
            *lo = Some(lo.map_or(c, |prev| prev.max(c)));
        }
    } else if let Some(c) = floor_rat_i64(&root) {
        *hi = Some(hi.map_or(c, |prev| prev.min(c)));
    }
}
