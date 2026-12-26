//! Two-circle Cauchy-Schwarz optimization solver (O6).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, MethodId, RelOp, Report, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::eval_point::substitute_many;
use super::build_expr_sol;
use super::common::{
    Tuple, clean, diff_expr, func_args, poly_coeff_1, poly_coeff_2, poly_const, rat_expr,
};
use super::opt::OptKind;

/// O6: Two-circle Cauchy-Schwarz equality optimization (`[57]`, `[124]`, `[191]`).
pub(super) fn try_solve_two_circle_cs(input: &Expr) -> Option<(Solution, Report)> {
    if let Some([o1, o2]) = func_args(input, "tuple_expr", 2) {
        let (v1, w1) = solve_cs_single(o1)?;
        let (v2, w2) = solve_cs_single(o2)?;
        let tup = Expr::func_call(SymbolId::new("tuple_expr"), 0, vec![v1, v2]);
        let mut args = w1;
        args.extend(w2);
        return build_expr_sol(
            input,
            tup,
            args,
            "param_v43_sys_deriv_expr",
            MethodId::FunctionAnalyze,
        );
    }
    let (val, args) = solve_cs_single(input)?;
    build_expr_sol(
        input,
        val,
        args,
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

#[derive(Clone)]
struct CircleSpec {
    vx: SymbolId,
    vy: SymbolId,
    cx: Rat,
    cy: Rat,
    r: Rat,
}

fn parse_cs_query(expr: &Expr) -> Option<(OptKind, Vec<SymbolId>, Expr, Vec<Expr>)> {
    if let Some([target, Expr::System(items)]) = func_args(expr, "eval_where", 2)
        && let Some((kind, obj)) = peel_mul_opt_tag(target)
    {
        return Some((kind, cs_free_vars(items), obj, items.clone()));
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let (dom_opt, sb) = match args.as_slice() {
        [sb] => (None, sb),
        [dom, sb] => (Some(dom), sb),
        _ => return None,
    };
    let [obj, Expr::System(items)] = func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let vars = match dom_opt {
        None => cs_free_vars(items),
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

fn cs_free_vars(items: &[Expr]) -> Vec<SymbolId> {
    items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

pub(super) fn peel_mul_opt_tag(expr: &Expr) -> Option<(OptKind, Expr)> {
    let Expr::Mul(xs) = expr else {
        return None;
    };
    let [Expr::Symbol(tag), rest] = xs.as_slice() else {
        return None;
    };
    match tag.as_str() {
        "max" => Some((OptKind::Max, rest.clone())),
        "min" => Some((OptKind::Min, rest.clone())),
        _ => None,
    }
}

fn solve_cs_single(expr: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let (kind, vars, obj, items) = parse_cs_query(expr)?;
    if vars.len() != 4 || items.len() != 3 {
        return None;
    }
    let (c1, c2, ineq) = parse_two_circles_and_ineq(&items)?;
    let (swapped, sign) = match_cs_ineq(ineq, &c1, &c2)?;
    let ratio =
        c2.r.checked_div(&c1.r)
            .ok()?
            .checked_mul(&Rat::from_i64(sign))
            .ok()?;
    let (lx, ly) = (SymbolId::new("__cx"), SymbolId::new("__cy"));
    let sub_map = build_cs_sub_map(&c1, &c2, swapped, &ratio, &lx, &ly);
    let red_mp = MultiPoly::from_expr(&substitute_many(&obj, &sub_map)).ok()??;
    let (c0, px, py) = reduce_on_circle(&red_mp, &lx, &ly, &c1.r)?;
    eval_cs_extremum(kind, &vars, &sub_map, &lx, &ly, &c1.r, (&c0, &px, &py))
}

fn parse_two_circles_and_ineq(items: &[Expr]) -> Option<(CircleSpec, CircleSpec, &Expr)> {
    let (mut circles, mut ineq) = (Vec::new(), None);
    for item in items {
        if let Some(c) = parse_circle_eq(item) {
            circles.push(c);
        } else if matches!(item, Expr::Rel(RelOp::Ge | RelOp::Le, _, _)) && ineq.is_none() {
            ineq = Some(item);
        } else {
            return None;
        }
    }
    let [c1, c2] = <[CircleSpec; 2]>::try_from(circles).ok()?;
    Some((c1, c2, ineq?))
}

fn build_cs_sub_map(
    c1: &CircleSpec,
    c2: &CircleSpec,
    swapped: bool,
    ratio: &Rat,
    lx: &SymbolId,
    ly: &SymbolId,
) -> BTreeMap<SymbolId, Expr> {
    let x_sub = Expr::add(vec![rat_expr(&c1.cx), Expr::Symbol(lx.clone())]);
    let y_sub = Expr::add(vec![rat_expr(&c1.cy), Expr::Symbol(ly.clone())]);
    let (sx, sy) = if swapped { (ly, lx) } else { (lx, ly) };
    let z_sub = Expr::add(vec![
        rat_expr(&c2.cx),
        Expr::mul(vec![rat_expr(ratio), Expr::Symbol(sx.clone())]),
    ]);
    let w_sub = Expr::add(vec![
        rat_expr(&c2.cy),
        Expr::mul(vec![rat_expr(ratio), Expr::Symbol(sy.clone())]),
    ]);
    BTreeMap::from([
        (c1.vx.clone(), x_sub),
        (c1.vy.clone(), y_sub),
        (c2.vx.clone(), z_sub),
        (c2.vy.clone(), w_sub),
    ])
}

#[allow(clippy::too_many_arguments)]
fn eval_cs_extremum(
    kind: OptKind,
    vars: &[SymbolId],
    sub_map: &BTreeMap<SymbolId, Expr>,
    lx: &SymbolId,
    ly: &SymbolId,
    r: &Rat,
    lin: (&Rat, &Rat, &Rat),
) -> Option<(Expr, Vec<Expr>)> {
    let (c0, px, py) = lin;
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
    let val = QuadSurd::from_rat(c0)
        .checked_add(&r_s.checked_mul(&norm).ok()?)
        .ok()?;
    let env_xy = BTreeMap::from([
        (lx.clone(), surd_dir_coord(&r_s, px, &norm)?),
        (ly.clone(), surd_dir_coord(&r_s, py, &norm)?),
    ]);
    let mut env = Tuple::new();
    for (k, v_expr) in sub_map {
        env.insert(k.clone(), clean(&substitute_many(v_expr, &env_xy)));
    }
    let val_e = clean(&val.to_expr());
    let coords = vars
        .iter()
        .map(|v| env.get(v).cloned())
        .collect::<Option<Vec<_>>>()?;
    if kind.is_arg() {
        Some((
            Expr::func_call(SymbolId::new("tuple_expr"), 0, coords),
            vec![val_e],
        ))
    } else {
        Some((val_e, coords))
    }
}

fn surd_dir_coord(r_s: &QuadSurd, coeff: &Rat, norm: &QuadSurd) -> Option<Expr> {
    let q = r_s
        .checked_mul(&QuadSurd::from_rat(coeff))
        .ok()?
        .checked_div(norm)
        .ok()?;
    Some(clean(&q.to_expr()))
}

fn parse_circle_eq(rel: &Expr) -> Option<CircleSpec> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let syms: Vec<SymbolId> = rel.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return None;
    }
    let (vx, vy) = (syms[0].clone(), syms[1].clone());
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return None;
    }
    let a = poly_coeff_1(&mp, &vx, 2);
    let c = poly_coeff_1(&mp, &vy, 2);
    if a.is_zero() || a != c || !poly_coeff_2(&mp, &vx, &vy).is_zero() {
        return None;
    }
    let two_a = Rat::from_i64(2).checked_mul(&a).ok()?;
    let cx = poly_coeff_1(&mp, &vx, 1)
        .neg_val()
        .checked_div(&two_a)
        .ok()?;
    let cy = poly_coeff_1(&mp, &vy, 1)
        .neg_val()
        .checked_div(&two_a)
        .ok()?;
    let r2 = cx
        .checked_mul(&cx)
        .ok()?
        .checked_add(&cy.checked_mul(&cy).ok()?)
        .ok()?
        .checked_sub(&poly_const(&mp).checked_div(&a).ok()?)
        .ok()?;
    let r = r2.checked_exact_sqrt().ok()??;
    r.is_positive().then_some(CircleSpec { vx, vy, cx, cy, r })
}

fn match_cs_ineq(rel: &Expr, c1: &CircleSpec, c2: &CircleSpec) -> Option<(bool, i64)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let lhs_ge = match op {
        RelOp::Ge => diff_expr(l, r),
        RelOp::Le => diff_expr(r, l),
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
    let dot_direct = px
        .checked_mul(&pz)
        .ok()?
        .checked_add(&py.checked_mul(&pw).ok()?)
        .ok()?;
    let dot_swap = px
        .checked_mul(&pw)
        .ok()?
        .checked_add(&py.checked_mul(&pz).ok()?)
        .ok()?;
    for (swapped, dot) in [(false, dot_direct), (true, dot_swap)] {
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

fn reduce_on_circle(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    r: &Rat,
) -> Option<(Rat, Rat, Rat)> {
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return None;
    }
    let a = poly_coeff_1(mp, x, 2);
    let c = poly_coeff_1(mp, y, 2);
    if a != c || !poly_coeff_2(mp, x, y).is_zero() {
        return None;
    }
    let c0 = poly_const(mp)
        .checked_add(&a.checked_mul(&r.checked_mul(r).ok()?).ok()?)
        .ok()?;
    Some((c0, poly_coeff_1(mp, x, 1), poly_coeff_1(mp, y, 1)))
}
