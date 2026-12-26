//! 2-variable linear/quadratic/abs elimination bounding for integer inequality systems.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::eval::rat_to_expr;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::parse::{
    DiophProblem, IntKind, assignment_satisfies, ceil_rat_i64, const_rat, diff_expr,
    eval_exact_rat, floor_rat_i64, rat_map_to_expr_map,
};
use super::ceil_sqrt_rat;

/// Solves 2-variable integer inequality systems where one variable is linear across all relations.
pub(super) fn try_2d_elimination_box(prob: &DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if prob.vars.len() != 2 || !prob.all_integer() {
        return None;
    }
    solve_2d_elim_oriented(prob, &prob.vars[0], &prob.vars[1])
        .or_else(|| solve_2d_elim_oriented(prob, &prob.vars[1], &prob.vars[0]))
}

fn solve_2d_elim_oriented(
    prob: &DiophProblem,
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let (mut lowers, mut uppers) = (Vec::new(), Vec::new());
    if let Some(m) = prob.var_kind(y_var).min_int() {
        lowers.push((Expr::int(m), false));
    }
    for rel in &prob.rels {
        let (is_upper, bound) = isolate_y_bound(rel, x_var, y_var)?;
        if is_upper {
            uppers.push(bound);
        } else {
            lowers.push(bound);
        }
    }
    if lowers.is_empty() || uppers.is_empty() {
        return None;
    }
    let (x_lo, x_hi) = bound_x_from_y_strip(&lowers, &uppers, prob.var_kind(x_var))?;
    if x_lo > x_hi {
        return Some(Vec::new());
    }
    if x_hi - x_lo > 2000 {
        return None;
    }
    enumerate_y_strip(prob, x_var, y_var, x_lo, x_hi, &lowers, &uppers)
}

fn enumerate_y_strip(
    prob: &DiophProblem,
    x_var: &SymbolId,
    y_var: &SymbolId,
    x_lo: i64,
    x_hi: i64,
    lowers: &[(Expr, bool)],
    uppers: &[(Expr, bool)],
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let mut out = Vec::new();
    for xv in x_lo..=x_hi {
        let rx = Rat::from_i64(xv);
        let (yl, yh) = y_interval_at(lowers, uppers, x_var, &rx, prob.var_kind(y_var))?;
        if yl > yh {
            continue;
        }
        if yh - yl > 2000 {
            return None;
        }
        for yv in yl..=yh {
            let mut m = BTreeMap::new();
            m.insert(x_var.clone(), rx.clone());
            m.insert(y_var.clone(), Rat::from_i64(yv));
            if assignment_satisfies(prob, &m) {
                out.push(rat_map_to_expr_map(&m));
            }
        }
    }
    Some(out)
}

fn y_interval_at(
    lowers: &[(Expr, bool)],
    uppers: &[(Expr, bool)],
    x_var: &SymbolId,
    rx: &Rat,
    y_kind: IntKind,
) -> Option<(i64, i64)> {
    let mut y_lo = y_kind.min_int();
    let mut y_hi: Option<i64> = None;
    for (expr, strict) in lowers {
        let v = eval_x_bound_at(expr, x_var, rx)?;
        let c = if *strict {
            floor_rat_i64(&v)?.checked_add(1)?
        } else {
            ceil_rat_i64(&v)?
        };
        y_lo = Some(y_lo.map_or(c, |p| p.max(c)));
    }
    for (expr, strict) in uppers {
        let v = eval_x_bound_at(expr, x_var, rx)?;
        let c = if *strict {
            ceil_rat_i64(&v)?.checked_sub(1)?
        } else {
            floor_rat_i64(&v)?
        };
        y_hi = Some(y_hi.map_or(c, |p| p.min(c)));
    }
    Some((y_lo?, y_hi?))
}

fn isolate_y_bound(rel: &Expr, x_var: &SymbolId, y_var: &SymbolId) -> Option<(bool, (Expr, bool))> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let (norm, strict) = match op {
        RelOp::Le => (diff_expr(lhs, rhs), false),
        RelOp::Lt => (diff_expr(lhs, rhs), true),
        RelOp::Ge => (diff_expr(rhs, lhs), false),
        RelOp::Gt => (diff_expr(rhs, lhs), true),
        _ => return None,
    };
    let (mut y_c, mut rest) = (Rat::zero(), Vec::new());
    split_y_linear(&norm, y_var, &Rat::one(), &mut y_c, &mut rest)?;
    if y_c.is_zero() {
        return None;
    }
    let rest_e = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    if !rest_e.free_symbols().iter().all(|s| s == x_var) {
        return None;
    }
    let inv = y_c.neg_val().checked_recip().ok()?;
    let bound = Expr::mul(vec![rat_to_expr(&inv), rest_e]);
    Some((y_c.is_positive(), (bound, strict)))
}

fn split_y_linear(
    expr: &Expr,
    y_var: &SymbolId,
    scale: &Rat,
    y_c: &mut Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    if !expr.free_symbols().contains(y_var) {
        rest.push(Expr::mul(vec![rat_to_expr(scale), expr.clone()]));
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == y_var => {
            *y_c = y_c.checked_add(scale).ok()?;
            Some(())
        }
        Expr::Add(items) => {
            for it in items {
                split_y_linear(it, y_var, scale, y_c, rest)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let (mut f, mut v) = (scale.clone(), None);
            for it in items {
                if let Some(r) = const_rat(it) {
                    f = f.checked_mul(&r).ok()?;
                } else if v.is_none() {
                    v = Some(it);
                } else {
                    return None;
                }
            }
            split_y_linear(v?, y_var, &f, y_c, rest)
        }
        _ => None,
    }
}

fn bound_x_from_y_strip(
    lowers: &[(Expr, bool)],
    uppers: &[(Expr, bool)],
    x_kind: IntKind,
) -> Option<(i64, i64)> {
    let mut x_lo = x_kind.min_int();
    let mut x_hi: Option<i64> = None;
    for (lo_e, lo_s) in lowers {
        for (hi_e, hi_s) in uppers {
            let diff = diff_expr(hi_e, lo_e);
            tighten_x_from_ge_zero(&diff, *lo_s || *hi_s, &mut x_lo, &mut x_hi);
        }
    }
    Some((x_lo?, x_hi?))
}

fn tighten_x_from_ge_zero(
    expr: &Expr,
    strict: bool,
    x_lo: &mut Option<i64>,
    x_hi: &mut Option<i64>,
) {
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return;
    }
    let Some(x_var) = syms.into_iter().next() else {
        return;
    };
    if let Ok(Some(p)) = UniPoly::from_expr(expr, &x_var) {
        tighten_poly_nonneg(&p, strict, x_lo, x_hi);
        return;
    }
    relax_neg_abs_bounds(expr, &x_var, strict, x_lo, x_hi);
}

fn tighten_poly_nonneg(p: &UniPoly, strict: bool, x_lo: &mut Option<i64>, x_hi: &mut Option<i64>) {
    match p.degree() {
        Some(1) => tighten_linear_nonneg(p, strict, x_lo, x_hi),
        Some(2) if p.coeff(2).is_negative() => tighten_concave_quad(p, x_lo, x_hi),
        _ => {}
    }
}

fn tighten_linear_nonneg(
    p: &UniPoly,
    strict: bool,
    x_lo: &mut Option<i64>,
    x_hi: &mut Option<i64>,
) {
    let Ok(r) = p.coeff(0).neg_val().checked_div(&p.coeff(1)) else {
        return;
    };
    if p.coeff(1).is_positive() {
        let c = if strict {
            floor_rat_i64(&r).and_then(|v| v.checked_add(1))
        } else {
            ceil_rat_i64(&r)
        };
        if let Some(v) = c {
            *x_lo = Some(x_lo.map_or(v, |prev| prev.max(v)));
        }
    } else {
        let c = if strict {
            ceil_rat_i64(&r).and_then(|v| v.checked_sub(1))
        } else {
            floor_rat_i64(&r)
        };
        if let Some(v) = c {
            *x_hi = Some(x_hi.map_or(v, |prev| prev.min(v)));
        }
    }
}

fn tighten_concave_quad(p: &UniPoly, x_lo: &mut Option<i64>, x_hi: &mut Option<i64>) {
    let (a, b, c) = (
        p.coeff(2).neg_val(),
        p.coeff(1).neg_val(),
        p.coeff(0).neg_val(),
    );
    let Ok(bb) = b.checked_mul(&b) else { return };
    let Ok(fac) = Rat::from_i64(4)
        .checked_mul(&a)
        .and_then(|fa| fa.checked_mul(&c))
    else {
        return;
    };
    let Ok(disc) = bb.checked_sub(&fac) else {
        return;
    };
    if disc.is_negative() {
        *x_lo = Some(1);
        *x_hi = Some(0);
        return;
    }
    let Ok(two_a) = a.checked_mul(&Rat::from_i64(2)) else {
        return;
    };
    let Ok(two_a_sq) = two_a.checked_mul(&two_a) else {
        return;
    };
    let Ok(center) = b.neg_val().checked_div(&two_a) else {
        return;
    };
    let Ok(rad2) = disc.checked_div(&two_a_sq) else {
        return;
    };
    if let (Some(rad), Some(cf), Some(cc)) = (
        ceil_sqrt_rat(&rad2),
        floor_rat_i64(&center),
        ceil_rat_i64(&center),
    ) {
        if let Some(lo) = cf.checked_sub(rad) {
            *x_lo = Some(x_lo.map_or(lo, |prev| prev.max(lo)));
        }
        if let Some(hi) = cc.checked_add(rad) {
            *x_hi = Some(x_hi.map_or(hi, |prev| prev.min(hi)));
        }
    }
}

fn relax_neg_abs_bounds(
    expr: &Expr,
    x_var: &SymbolId,
    strict: bool,
    x_lo: &mut Option<i64>,
    x_hi: &mut Option<i64>,
) {
    let mut const_sum = Rat::zero();
    let mut neg_abs = Vec::new();
    if !collect_const_and_neg_abs(expr, &Rat::one(), x_var, &mut const_sum, &mut neg_abs) {
        return;
    }
    if const_sum.is_negative() || (strict && const_sum.is_zero()) {
        *x_lo = Some(1);
        *x_hi = Some(0);
        return;
    }
    for (pos_c, inner) in neg_abs {
        let Ok(lim) = const_sum.checked_div(&pos_c) else {
            continue;
        };
        if let Ok(p1) = UniPoly::constant(lim.clone()).checked_sub(&inner) {
            tighten_poly_nonneg(&p1, strict, x_lo, x_hi);
        }
        if let Ok(p2) = UniPoly::constant(lim).checked_add(&inner) {
            tighten_poly_nonneg(&p2, strict, x_lo, x_hi);
        }
    }
}

fn collect_const_and_neg_abs(
    expr: &Expr,
    scale: &Rat,
    x_var: &SymbolId,
    const_sum: &mut Rat,
    neg_abs: &mut Vec<(Rat, UniPoly)>,
) -> bool {
    if let Some(r) = const_rat(expr) {
        return scale
            .checked_mul(&r)
            .and_then(|t| const_sum.checked_add(&t))
            .map(|s| *const_sum = s)
            .is_ok();
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .all(|x| collect_const_and_neg_abs(x, scale, x_var, const_sum, neg_abs)),
        Expr::Mul(xs) => collect_mul_const_or_abs(xs, scale, x_var, const_sum, neg_abs),
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 && scale.is_negative() => {
            let Ok(Some(p)) = UniPoly::from_expr(&args[0], x_var) else {
                return false;
            };
            neg_abs.push((scale.neg_val(), p));
            true
        }
        _ => false,
    }
}

fn collect_mul_const_or_abs(
    xs: &[Expr],
    scale: &Rat,
    x_var: &SymbolId,
    const_sum: &mut Rat,
    neg_abs: &mut Vec<(Rat, UniPoly)>,
) -> bool {
    let (mut f, mut atom) = (scale.clone(), None);
    for x in xs {
        if let Some(r) = const_rat(x) {
            let Ok(nf) = f.checked_mul(&r) else {
                return false;
            };
            f = nf;
        } else if atom.is_none() {
            atom = Some(x);
        } else {
            return false;
        }
    }
    match atom {
        None => const_sum.checked_add(&f).map(|s| *const_sum = s).is_ok(),
        Some(a) => collect_const_and_neg_abs(a, &f, x_var, const_sum, neg_abs),
    }
}

fn eval_x_bound_at(expr: &Expr, x_var: &SymbolId, x_val: &Rat) -> Option<Rat> {
    let mut env = BTreeMap::new();
    env.insert(x_var.clone(), x_val.clone());
    eval_exact_rat(expr, &env)
}
