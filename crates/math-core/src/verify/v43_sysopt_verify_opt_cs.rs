//! Independent TCB verifier for O6 (two-circle Cauchy-Schwarz optimization).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::common::{
    v_const_eq, v_diff, v_func_args, v_poly_c1, v_poly_c2, v_poly_const, v_rat_expr, v_sub_many,
};
use super::opt_v::VOptKind;

pub(super) fn check_two_circle_cs(problem: &Expr, claimed: &Expr) -> bool {
    if let (Some([p1, p2]), Some([c1, c2])) = (
        v_func_args(problem, "tuple_expr", 2),
        v_func_args(claimed, "tuple_expr", 2),
    ) {
        return check_cs_single(p1, c1) && check_cs_single(p2, c2);
    }
    check_cs_single(problem, claimed)
}

#[derive(Clone)]
struct VCircle {
    vx: SymbolId,
    vy: SymbolId,
    cx: Rat,
    cy: Rat,
    r: Rat,
}

fn parse_cs_query_v(expr: &Expr) -> Option<(VOptKind, Vec<SymbolId>, Expr, Vec<Expr>)> {
    if let Some([target, Expr::System(items)]) = v_func_args(expr, "eval_where", 2)
        && let Some((kind, obj)) = peel_mul_tag_v(target)
    {
        return Some((kind, cs_vars_v(items), obj, items.clone()));
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = VOptKind::from_name(name.as_str())?;
    let (dom_opt, sb) = match args.as_slice() {
        [sb] => (None, sb),
        [dom, sb] => (Some(dom), sb),
        _ => return None,
    };
    let [obj, Expr::System(items)] = v_func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let vars = match dom_opt {
        None => cs_vars_v(items),
        Some(Expr::FuncCall {
            name: tn,
            order: 0,
            args: targs,
        }) if tn.as_str() == "tuple_expr" => targs
            .iter()
            .map(|a| match a {
                Expr::Symbol(s) => Some(s.clone()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?,
        _ => return None,
    };
    Some((kind, vars, obj.clone(), items.clone()))
}

fn cs_vars_v(items: &[Expr]) -> Vec<SymbolId> {
    items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

pub(super) fn peel_mul_tag_v(expr: &Expr) -> Option<(VOptKind, Expr)> {
    let Expr::Mul(xs) = expr else {
        return None;
    };
    let [Expr::Symbol(tag), rest] = xs.as_slice() else {
        return None;
    };
    match tag.as_str() {
        "max" => Some((VOptKind::Max, rest.clone())),
        "min" => Some((VOptKind::Min, rest.clone())),
        _ => None,
    }
}

fn check_cs_single(expr: &Expr, claimed: &Expr) -> bool {
    let Some((kind, vars, obj, items)) = parse_cs_query_v(expr) else {
        return false;
    };
    if vars.len() != 4 || items.len() != 3 {
        return false;
    }
    let Some((c1, c2, ineq)) = parse_two_circles_v(&items) else {
        return false;
    };
    let Some((swapped, sign)) = match_cs_ineq_v(ineq, &c1, &c2) else {
        return false;
    };
    let Ok(ratio) =
        c2.r.checked_div(&c1.r)
            .and_then(|v| v.checked_mul(&Rat::from_i64(sign)))
    else {
        return false;
    };
    let (lx, ly) = (SymbolId::new("__vcx"), SymbolId::new("__vcy"));
    let sub_map = build_cs_sub_v(&c1, &c2, swapped, &ratio, &lx, &ly);
    let Ok(Some(red_mp)) = MultiPoly::from_expr(&v_sub_many(&obj, &sub_map)) else {
        return false;
    };
    let Some((c0, px, py)) = reduce_on_circle_v(&red_mp, &lx, &ly, &c1.r) else {
        return false;
    };
    verify_cs_extremum(
        kind,
        &vars,
        &sub_map,
        &lx,
        &ly,
        &c1.r,
        (&c0, &px, &py),
        claimed,
    )
}

fn parse_two_circles_v(items: &[Expr]) -> Option<(VCircle, VCircle, &Expr)> {
    let (mut circles, mut ineq) = (Vec::new(), None);
    for it in items {
        if let Some(c) = parse_circle_v(it) {
            circles.push(c);
        } else if matches!(it, Expr::Rel(RelOp::Ge | RelOp::Le, _, _)) && ineq.is_none() {
            ineq = Some(it);
        } else {
            return None;
        }
    }
    let [c1, c2] = <[VCircle; 2]>::try_from(circles).ok()?;
    Some((c1, c2, ineq?))
}

fn build_cs_sub_v(
    c1: &VCircle,
    c2: &VCircle,
    swapped: bool,
    ratio: &Rat,
    lx: &SymbolId,
    ly: &SymbolId,
) -> BTreeMap<SymbolId, Expr> {
    let x_s = Expr::add(vec![v_rat_expr(&c1.cx), Expr::Symbol(lx.clone())]);
    let y_s = Expr::add(vec![v_rat_expr(&c1.cy), Expr::Symbol(ly.clone())]);
    let (sx, sy) = if swapped { (ly, lx) } else { (lx, ly) };
    let z_s = Expr::add(vec![
        v_rat_expr(&c2.cx),
        Expr::mul(vec![v_rat_expr(ratio), Expr::Symbol(sx.clone())]),
    ]);
    let w_s = Expr::add(vec![
        v_rat_expr(&c2.cy),
        Expr::mul(vec![v_rat_expr(ratio), Expr::Symbol(sy.clone())]),
    ]);
    BTreeMap::from([
        (c1.vx.clone(), x_s),
        (c1.vy.clone(), y_s),
        (c2.vx.clone(), z_s),
        (c2.vy.clone(), w_s),
    ])
}

#[allow(clippy::too_many_arguments)]
fn verify_cs_extremum(
    kind: VOptKind,
    vars: &[SymbolId],
    sub_map: &BTreeMap<SymbolId, Expr>,
    lx: &SymbolId,
    ly: &SymbolId,
    r: &Rat,
    lin: (&Rat, &Rat, &Rat),
    claimed: &Expr,
) -> bool {
    let (c0, px, py) = lin;
    let Some((norm, r_s, exp_val)) = v_cs_norm_and_val(kind, r, c0, px, py) else {
        return false;
    };
    if !kind.is_arg() {
        return v_const_eq(claimed, &exp_val.to_expr());
    }
    let (Ok(sx), Ok(sy)) = (
        r_s.checked_mul(&QuadSurd::from_rat(px))
            .and_then(|v| v.checked_div(&norm)),
        r_s.checked_mul(&QuadSurd::from_rat(py))
            .and_then(|v| v.checked_div(&norm)),
    ) else {
        return false;
    };
    let env_xy = BTreeMap::from([(lx.clone(), sx.to_expr()), (ly.clone(), sy.to_expr())]);
    let Some(c_args) = v_func_args(claimed, "tuple_expr", 4) else {
        return false;
    };
    vars.iter().zip(c_args).all(|(v, ce)| {
        sub_map
            .get(v)
            .is_some_and(|ve| v_const_eq(ce, &v_sub_many(ve, &env_xy)))
    })
}

fn v_cs_norm_and_val(
    kind: VOptKind,
    r: &Rat,
    c0: &Rat,
    px: &Rat,
    py: &Rat,
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let n2 = px
        .checked_mul(px)
        .ok()?
        .checked_add(&py.checked_mul(py).ok()?)
        .ok()?;
    if !n2.is_positive() {
        return None;
    }
    let norm = QuadSurd::from_sqrt_rat(&n2).ok()?;
    let s = if kind.is_min() { -1i64 } else { 1i64 };
    let r_s = QuadSurd::from_rat(&r.checked_mul(&Rat::from_i64(s)).ok()?);
    let exp_val = QuadSurd::from_rat(c0)
        .checked_add(&r_s.checked_mul(&norm).ok()?)
        .ok()?;
    Some((norm, r_s, exp_val))
}

fn parse_circle_v(rel: &Expr) -> Option<VCircle> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
    let syms: Vec<SymbolId> = rel.free_symbols().into_iter().collect();
    if syms.len() != 2 || !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return None;
    }
    let (vx, vy) = (syms[0].clone(), syms[1].clone());
    let (a, c) = (v_poly_c1(&mp, &vx, 2), v_poly_c1(&mp, &vy, 2));
    if a.is_zero() || a != c || !v_poly_c2(&mp, &vx, &vy).is_zero() {
        return None;
    }
    let two_a = Rat::from_i64(2).checked_mul(&a).ok()?;
    let cx = v_poly_c1(&mp, &vx, 1).neg_val().checked_div(&two_a).ok()?;
    let cy = v_poly_c1(&mp, &vy, 1).neg_val().checked_div(&two_a).ok()?;
    let r2 = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&cy.checked_mul(&cy).ok()?)
        .ok()?
        .checked_sub(&v_poly_const(&mp).checked_div(&a).ok()?)
        .ok()?;
    let r = r2.checked_exact_sqrt().ok()??;
    r.is_positive().then_some(VCircle { vx, vy, cx, cy, r })
}

fn match_cs_ineq_v(rel: &Expr, c1: &VCircle, c2: &VCircle) -> Option<(bool, i64)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let lhs_ge = match op {
        RelOp::Ge => v_diff(l, r),
        RelOp::Le => v_diff(r, l),
        _ => return None,
    };
    let mp = MultiPoly::from_expr(&lhs_ge).ok()??;
    let prod = c1.r.checked_mul(&c2.r).ok()?;
    let px = MultiPoly::var(c1.vx.clone())
        .checked_sub(&MultiPoly::constant(c1.cx.clone()))
        .ok()?;
    let py = MultiPoly::var(c1.vy.clone())
        .checked_sub(&MultiPoly::constant(c1.cy.clone()))
        .ok()?;
    let pz = MultiPoly::var(c2.vx.clone())
        .checked_sub(&MultiPoly::constant(c2.cx.clone()))
        .ok()?;
    let pw = MultiPoly::var(c2.vy.clone())
        .checked_sub(&MultiPoly::constant(c2.cy.clone()))
        .ok()?;
    let d1 = px
        .checked_mul(&pz)
        .ok()?
        .checked_add(&py.checked_mul(&pw).ok()?)
        .ok()?;
    let d2 = px
        .checked_mul(&pw)
        .ok()?
        .checked_add(&py.checked_mul(&pz).ok()?)
        .ok()?;
    for (swapped, dot) in [(false, d1), (true, d2)] {
        for s in [1i64, -1i64] {
            let cand = dot
                .checked_scale(&Rat::from_i64(s))
                .ok()?
                .checked_sub(&MultiPoly::constant(prod.clone()))
                .ok()?;
            if cand == mp {
                return Some((swapped, s));
            }
        }
    }
    None
}

fn reduce_on_circle_v(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    r: &Rat,
) -> Option<(Rat, Rat, Rat)> {
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return None;
    }
    let (a, c) = (v_poly_c1(mp, x, 2), v_poly_c1(mp, y, 2));
    if a != c || !v_poly_c2(mp, x, y).is_zero() {
        return None;
    }
    let c0 = v_poly_const(mp)
        .checked_add(&a.checked_mul(&r.checked_mul(r).ok()?).ok()?)
        .ok()?;
    Some((c0, v_poly_c1(mp, x, 1), v_poly_c1(mp, y, 1)))
}
