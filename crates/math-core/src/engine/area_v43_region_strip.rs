//! Piecewise-linear, absolute-value, and radical vertical-strip planar region parser & solver.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

#[path = "area_v43_region_strip_eval.rs"]
mod eval;

pub(super) use eval::linear_surd_integral;

use super::surd::{const_rat, diff_expr};

#[derive(Clone)]
pub(super) struct SemiRad {
    pub(super) coeff: Rat,
    pub(super) cx: Rat,
    pub(super) r2: Rat,
}

#[derive(Clone)]
pub(super) struct LinRad {
    pub(super) coeff: Rat,
    pub(super) a: Rat,
    pub(super) b: Rat,
}

#[derive(Clone)]
pub(super) struct BoundFn {
    pub(super) poly: UniPoly,
    pub(super) abs_terms: Vec<(Rat, UniPoly)>,
    pub(super) semi: Option<SemiRad>,
    pub(super) lin_rad: Option<LinRad>,
}

#[derive(Clone)]
pub(super) struct XConstraint {
    pub(super) raw: Expr,
    pub(super) poly: UniPoly,
    pub(super) lin_rad: Option<LinRad>,
    pub(super) strict: bool,
}

#[derive(Clone)]
pub(super) struct StripProblem {
    pub(super) x_var: SymbolId,
    pub(super) lowers: Vec<BoundFn>,
    pub(super) uppers: Vec<BoundFn>,
    pub(super) x_conds: Vec<XConstraint>,
    pub(super) x_min: Option<QuadSurd>,
    pub(super) x_max: Option<QuadSurd>,
}

/// Solves a vertical-strip planar region `{y_low(x) <= y <= y_high(x), x_conds}` analytically.
pub(super) fn try_solve_strip_region(
    rels: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    if let Some(res) = solve_for_orientation(rels, x_var, y_var)? {
        return Ok(Some(res));
    }
    solve_for_orientation(rels, y_var, x_var)
}

fn solve_for_orientation(
    rels: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let Some(prob) = parse_strip_problem(rels, x_var, y_var) else {
        return Ok(None);
    };
    let Some(points) = eval::collect_breakpoints(&prob) else {
        return Ok(None);
    };
    if points.len() < 2 || !eval::check_bounded_tails(&prob, &points) {
        return Ok(None);
    }
    let mut pieces = Vec::new();
    for pair in points.windows(2) {
        if let Some(piece) = eval::integrate_strip_cell(&prob, &pair[0], &pair[1])? {
            pieces.push(piece);
        }
    }
    if pieces.is_empty() {
        return Ok(None);
    }
    let sum = if pieces.len() == 1 {
        pieces[0].clone()
    } else {
        Expr::add(pieces.clone())
    };
    Ok(Some((canon(&sum)?, pieces)))
}

fn parse_strip_problem(rels: &[Expr], x_var: &SymbolId, y_var: &SymbolId) -> Option<StripProblem> {
    let (mut lowers, mut uppers, mut x_conds) = (Vec::new(), Vec::new(), Vec::new());
    let (mut x_min, mut x_max) = (None, None);
    for rel in rels {
        let Expr::Rel(op, lhs, rhs) = rel else {
            return None;
        };
        if matches!(op, RelOp::Eq | RelOp::Neq) {
            return None;
        }
        let has_y = lhs.free_symbols().contains(y_var) || rhs.free_symbols().contains(y_var);
        if !has_y {
            parse_x_relation(*op, lhs, rhs, x_var, &mut x_conds, &mut x_min, &mut x_max)?;
            continue;
        }
        let (is_upper, bound_expr) = isolate_linear_y(*op, lhs, rhs, y_var)?;
        let bound = parse_bound_fn(&bound_expr, x_var)?;
        tighten_bound_domain(&bound, &mut x_min, &mut x_max)?;
        if is_upper {
            uppers.push(bound);
        } else {
            lowers.push(bound);
        }
    }
    if lowers.is_empty() || uppers.is_empty() {
        return None;
    }
    Some(StripProblem {
        x_var: x_var.clone(),
        lowers,
        uppers,
        x_conds,
        x_min,
        x_max,
    })
}

fn isolate_linear_y(op: RelOp, lhs: &Expr, rhs: &Expr, y_var: &SymbolId) -> Option<(bool, Expr)> {
    let norm = match op {
        RelOp::Le | RelOp::Lt => diff_expr(lhs, rhs),
        RelOp::Ge | RelOp::Gt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let mut y_coeff = Rat::zero();
    let mut rest = Vec::new();
    split_linear_y(&norm, y_var, &Rat::one(), &mut y_coeff, &mut rest)?;
    if y_coeff.is_zero() {
        return None;
    }
    let rest_expr = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let inv = y_coeff.neg_val().checked_recip().ok()?;
    Some((
        y_coeff.is_positive(),
        Expr::mul(vec![rat_to_expr(&inv), rest_expr]),
    ))
}

fn split_linear_y(
    expr: &Expr,
    y_var: &SymbolId,
    scale: &Rat,
    y_coeff: &mut Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    if !expr.free_symbols().contains(y_var) {
        rest.push(if scale.is_one() {
            expr.clone()
        } else {
            Expr::mul(vec![rat_to_expr(scale), expr.clone()])
        });
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == y_var => {
            *y_coeff = y_coeff.checked_add(scale).ok()?;
            Some(())
        }
        Expr::Add(items) => {
            for item in items {
                split_linear_y(item, y_var, scale, y_coeff, rest)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let (mut factor, mut var_item) = (scale.clone(), None);
            for item in items {
                if let Some(r) = const_rat(item) {
                    factor = factor.checked_mul(&r).ok()?;
                } else if var_item.is_none() {
                    var_item = Some(item);
                } else {
                    return None;
                }
            }
            split_linear_y(var_item?, y_var, &factor, y_coeff, rest)
        }
        _ => None,
    }
}

fn parse_bound_fn(expr: &Expr, x_var: &SymbolId) -> Option<BoundFn> {
    let mut terms = Vec::new();
    flatten_scaled_add(expr, &Rat::one(), &mut terms)?;
    let mut poly = UniPoly::zero();
    let mut abs_terms = Vec::new();
    let (mut semi, mut lin_rad) = (None, None);
    for (c, atom_opt) in terms {
        if c.is_zero() {
            continue;
        }
        let Some(atom) = atom_opt else {
            poly = poly.checked_add(&UniPoly::constant(c)).ok()?;
            continue;
        };
        if let Expr::Func(FuncKind::Abs, args) = atom
            && args.len() == 1
        {
            let p = UniPoly::from_expr(&args[0], x_var).ok().flatten()?;
            if p.degree().is_none_or(|d| d == 0 || d > 4) {
                return None;
            }
            abs_terms.push((c, p));
        } else if let Expr::Func(FuncKind::Sqrt, args) = atom
            && args.len() == 1
        {
            let p = UniPoly::from_expr(&args[0], x_var).ok().flatten()?;
            classify_sqrt_poly(&c, &p, &mut semi, &mut lin_rad)?;
        } else {
            let p = UniPoly::from_expr(atom, x_var).ok().flatten()?;
            poly = poly.checked_add(&p.checked_scale(&c).ok()?).ok()?;
        }
    }
    Some(BoundFn {
        poly,
        abs_terms,
        semi,
        lin_rad,
    })
}

fn classify_sqrt_poly(
    coeff: &Rat,
    p: &UniPoly,
    semi: &mut Option<SemiRad>,
    lin_rad: &mut Option<LinRad>,
) -> Option<()> {
    match p.degree()? {
        1 => {
            if lin_rad.is_some() {
                return None;
            }
            *lin_rad = Some(LinRad {
                coeff: coeff.clone(),
                a: p.coeff(1),
                b: p.coeff(0),
            });
            Some(())
        }
        2 => {
            let a2 = p.coeff(2);
            if semi.is_some() || !a2.is_negative() {
                return None;
            }
            let scale_sq = a2.neg_val();
            let scale = scale_sq.checked_exact_sqrt().ok().flatten()?;
            let a1 = p.coeff(1).checked_div(&scale_sq).ok()?;
            let a0 = p.coeff(0).checked_div(&scale_sq).ok()?;
            let cx = a1.checked_div(&Rat::from_i64(2)).ok()?;
            let r2 = a0.checked_add(&cx.checked_mul(&cx).ok()?).ok()?;
            if !r2.is_positive() {
                return None;
            }
            *semi = Some(SemiRad {
                coeff: coeff.checked_mul(&scale).ok()?,
                cx,
                r2,
            });
            Some(())
        }
        _ => None,
    }
}

fn flatten_scaled_add<'a>(
    expr: &'a Expr,
    scale: &Rat,
    out: &mut Vec<(Rat, Option<&'a Expr>)>,
) -> Option<()> {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_scaled_add(item, scale, out)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let mut factor = scale.clone();
            let mut non_const = Vec::new();
            for item in items {
                if let Some(r) = const_rat(item) {
                    factor = factor.checked_mul(&r).ok()?;
                } else {
                    non_const.push(item);
                }
            }
            match non_const.as_slice() {
                [] => out.push((factor, None)),
                [single] => return flatten_scaled_add(single, &factor, out),
                _ => out.push((scale.clone(), Some(expr))),
            }
            Some(())
        }
        other => {
            if let Some(r) = const_rat(other) {
                out.push((scale.checked_mul(&r).ok()?, None));
            } else {
                out.push((scale.clone(), Some(other)));
            }
            Some(())
        }
    }
}

fn parse_x_relation(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x_var: &SymbolId,
    x_conds: &mut Vec<XConstraint>,
    x_min: &mut Option<QuadSurd>,
    x_max: &mut Option<QuadSurd>,
) -> Option<()> {
    let (ge_expr, strict) = match op {
        RelOp::Ge => (diff_expr(lhs, rhs), false),
        RelOp::Gt => (diff_expr(lhs, rhs), true),
        RelOp::Le => (diff_expr(rhs, lhs), false),
        RelOp::Lt => (diff_expr(rhs, lhs), true),
        _ => return None,
    };
    let parsed = parse_bound_fn(&ge_expr, x_var)?;
    if !parsed.abs_terms.is_empty() || parsed.semi.is_some() {
        return None;
    }
    tighten_bound_domain(&parsed, x_min, x_max)?;
    if parsed.lin_rad.is_none() && parsed.poly.degree() == Some(1) {
        let root = parsed
            .poly
            .coeff(0)
            .neg_val()
            .checked_div(&parsed.poly.coeff(1))
            .ok()?;
        let pt = QuadSurd::from_rat(&root);
        if parsed.poly.coeff(1).is_positive() {
            tighten_min(x_min, pt)?;
        } else {
            tighten_max(x_max, pt)?;
        }
        return Some(());
    }
    x_conds.push(XConstraint {
        raw: ge_expr,
        poly: parsed.poly,
        lin_rad: parsed.lin_rad,
        strict,
    });
    Some(())
}

fn tighten_bound_domain(
    bound: &BoundFn,
    x_min: &mut Option<QuadSurd>,
    x_max: &mut Option<QuadSurd>,
) -> Option<()> {
    if let Some(s) = &bound.semi {
        let r = QuadSurd::from_sqrt_rat(&s.r2).ok()?;
        let c = QuadSurd::from_rat(&s.cx);
        tighten_min(x_min, c.checked_sub(&r).ok()?)?;
        tighten_max(x_max, c.checked_add(&r).ok()?)?;
    }
    if let Some(lr) = &bound.lin_rad {
        let root = lr.b.neg_val().checked_div(&lr.a).ok()?;
        let pt = QuadSurd::from_rat(&root);
        if lr.a.is_positive() {
            tighten_min(x_min, pt)?;
        } else {
            tighten_max(x_max, pt)?;
        }
    }
    Some(())
}

fn tighten_min(slot: &mut Option<QuadSurd>, cand: QuadSurd) -> Option<()> {
    match slot {
        None => *slot = Some(cand),
        Some(prev) if cand.cmp_real(prev).ok()? == Ordering::Greater => *prev = cand,
        _ => {}
    }
    Some(())
}

fn tighten_max(slot: &mut Option<QuadSurd>, cand: QuadSurd) -> Option<()> {
    match slot {
        None => *slot = Some(cand),
        Some(prev) if cand.cmp_real(prev).ok()? == Ordering::Less => *prev = cand,
        _ => {}
    }
    Some(())
}
