//! Independent TCB verifier for `[121]` (homog abs-log) and `[225]` (pow div log).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_poly_c1, v_poly_c2, v_poly_const,
    v_quad_roots_rat, v_rat_expr, v_tuple_satisfies, v_tuples_match,
};
use super::logexp_comp_v::{v_push, v_rep_exact};

/// LE2c (`[121]`): `{|u| - v^2 + c = 0, a*u^2 + b*u*v + d*v^2 = 0}` with `u = x - y, v = log_B(|x|+y+1)`.
pub(super) fn check_homog_abs_log_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    let (vx, vy) = (&vars[0], &vars[1]);
    let Some((log_node, base, log_arg)) = items.iter().find_map(v_find_log_node) else {
        return false;
    };
    let Some(u_expr) = items.iter().find_map(|e| v_find_outer_abs(e, &log_node)) else {
        return false;
    };
    for (ai, hi) in [(0, 1), (1, 0)] {
        let Some((ratios, cu, cv2, c0)) =
            v_parse_homog_abs_pair(&items[ai], &items[hi], &log_node, &u_expr)
        else {
            continue;
        };
        let mut expected = Vec::new();
        for r in ratios {
            let Some(kr) = v_const_rat(&r) else {
                return false;
            };
            let Some(v_abs) = v_quad_roots_rat(
                &cv2,
                &cu.checked_mul(&kr.abs()).unwrap_or_else(|_| Rat::zero()),
                &c0,
            ) else {
                return false;
            };
            for va in v_abs {
                if v_cmp(&va, &Expr::int(0)) == Some(Ordering::Less) {
                    continue;
                }
                for sgn in [1i64, -1] {
                    let vv = Expr::mul(vec![Expr::int(sgn), va.clone()]);
                    let uv = Expr::mul(vec![v_rat_expr(&kr), vv.clone()]);
                    let bv = Expr::pow(v_rat_expr(&base), vv);
                    v_solve_abs_lin_2var(items, vx, vy, &u_expr, &uv, &log_arg, &bv, &mut expected);
                }
            }
        }
        return v_tuples_match(vars, tuples, &expected);
    }
    false
}

fn v_parse_homog_abs_pair(
    eq_abs: &Expr,
    eq_hom: &Expr,
    log_node: &Expr,
    u_expr: &Expr,
) -> Option<(Vec<Expr>, Rat, Rat, Rat)> {
    let (Expr::Rel(RelOp::Eq, al, ar), Expr::Rel(RelOp::Eq, hl, hr)) = (eq_abs, eq_hom) else {
        return None;
    };
    let (u_s, v_s) = (SymbolId::new("__vu"), SymbolId::new("__vv"));
    let h_rw = v_rep_exact(
        &v_rep_exact(&v_diff(hl, hr), log_node, &Expr::Symbol(v_s.clone())),
        u_expr,
        &Expr::Symbol(u_s.clone()),
    );
    let hmp = MultiPoly::from_expr(&h_rw).ok()??;
    if hmp.is_zero()
        || !hmp
            .terms()
            .keys()
            .all(|m| m.values().copied().sum::<u32>() == 2)
    {
        return None;
    }
    let ratios = v_quad_roots_rat(
        &v_poly_c1(&hmp, &u_s, 2),
        &v_poly_c2(&hmp, &u_s, &v_s),
        &v_poly_c1(&hmp, &v_s, 2),
    )?;
    let a_rw = v_rep_exact(
        &v_rep_exact(&v_diff(al, ar), log_node, &Expr::Symbol(v_s.clone())),
        &Expr::func(FuncKind::Abs, vec![u_expr.clone()]),
        &Expr::Symbol(u_s.clone()),
    );
    let amp = MultiPoly::from_expr(&a_rw).ok()??;
    let (cu, cv2, c0) = (
        v_poly_c1(&amp, &u_s, 1),
        v_poly_c1(&amp, &v_s, 2),
        v_poly_const(&amp),
    );
    (!cu.is_zero() && !cv2.is_zero()).then_some((ratios, cu, cv2, c0))
}

#[allow(clippy::too_many_arguments)]
fn v_solve_abs_lin_2var(
    items: &[Expr],
    vx: &SymbolId,
    vy: &SymbolId,
    u_expr: &Expr,
    uv: &Expr,
    log_arg: &Expr,
    bv: &Expr,
    out: &mut Vec<VTuple>,
) {
    for sgn in [1i64, -1] {
        let rep = v_rep_exact(
            log_arg,
            &Expr::func(FuncKind::Abs, vec![Expr::Symbol(vx.clone())]),
            &Expr::mul(vec![Expr::int(sgn), Expr::Symbol(vx.clone())]),
        );
        let (Ok(Some(m1)), Ok(Some(m2))) =
            (MultiPoly::from_expr(u_expr), MultiPoly::from_expr(&rep))
        else {
            continue;
        };
        if let Some((xv, yv)) = v_inv_2x2_lin(&m1, &m2, vx, vy, uv, bv) {
            let env = BTreeMap::from([(vx.clone(), xv), (vy.clone(), yv)]);
            if v_tuple_satisfies(items, &env) {
                v_push(out, env);
            }
        }
    }
}

fn v_inv_2x2_lin(
    m1: &MultiPoly,
    m2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
    uv: &Expr,
    bv: &Expr,
) -> Option<(Expr, Expr)> {
    let (a1, b1, c1) = (v_poly_c1(m1, vx, 1), v_poly_c1(m1, vy, 1), v_poly_const(m1));
    let (a2, b2, c2) = (v_poly_c1(m2, vx, 1), v_poly_c1(m2, vy, 1), v_poly_const(m2));
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let (r1, r2) = (v_diff(uv, &v_rat_expr(&c1)), v_diff(bv, &v_rat_expr(&c2)));
    let inv = v_rat_expr(&det.checked_recip().ok()?);
    let xv = Expr::mul(vec![
        inv.clone(),
        v_diff(
            &Expr::mul(vec![v_rat_expr(&b2), r1.clone()]),
            &Expr::mul(vec![v_rat_expr(&b1), r2.clone()]),
        ),
    ]);
    let yv = Expr::mul(vec![
        inv,
        v_diff(
            &Expr::mul(vec![v_rat_expr(&a1), r2]),
            &Expr::mul(vec![v_rat_expr(&a2), r1]),
        ),
    ]);
    Some((xv, yv))
}

fn v_find_log_node(e: &Expr) -> Option<(Expr, Rat, Expr)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            Some((e.clone(), v_const_rat(&a[1])?, a[0].clone()))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(v_find_log_node),
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            v_find_log_node(b).or_else(|| v_find_log_node(ex))
        }
        _ => None,
    }
}

fn v_find_outer_abs(e: &Expr, skip: &Expr) -> Option<Expr> {
    if e == skip {
        return None;
    }
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0].free_symbols().len() == 2 => {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|c| v_find_outer_abs(c, skip))
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            v_find_outer_abs(b, skip).or_else(|| v_find_outer_abs(ex, skip))
        }
        _ => None,
    }
}

/// `[225]`: `{c*x^y = (b^2)^x + d, y = (x + m) / log_b(x)}` => `t = b^x`, quadratic in `t`.
pub(super) fn check_pow_div_log_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&vars[xi], &vars[yi]);
        for (di, pi) in [(0, 1), (1, 0)] {
            let (Expr::Rel(RelOp::Eq, dl, dr), Expr::Rel(RelOp::Eq, pl, pr)) =
                (&items[di], &items[pi])
            else {
                continue;
            };
            let Some((base, shift)) = v_match_y_div_log(dl, dr, x, y) else {
                continue;
            };
            let Some(up) = v_build_pow_div_quad(pl, pr, x, y, &base, shift) else {
                continue;
            };
            let expected = v_lift_pow_div_tuples(items, x, y, &base, shift, &up);
            return v_tuples_match(vars, tuples, &expected);
        }
    }
    false
}

fn v_build_pow_div_quad(
    pl: &Expr,
    pr: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
    shift: i32,
) -> Option<UniPoly> {
    let t_s = SymbolId::new("__vt");
    let b_shift = base.checked_pow(shift).ok()?;
    let b2 = base.checked_mul(base).ok()?;
    let r1 = v_rep_exact(
        &v_diff(pl, pr),
        &Expr::pow(Expr::Symbol(x.clone()), Expr::Symbol(y.clone())),
        &Expr::mul(vec![v_rat_expr(&b_shift), Expr::Symbol(t_s.clone())]),
    );
    let r2 = v_rep_exact(
        &r1,
        &Expr::pow(v_rat_expr(&b2), Expr::Symbol(x.clone())),
        &Expr::pow(Expr::Symbol(t_s.clone()), Expr::int(2)),
    );
    let up = UniPoly::from_expr(&r2, &t_s).ok()??;
    (!up.is_zero() && up.degree()? <= 2).then_some(up)
}

fn v_lift_pow_div_tuples(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
    shift: i32,
    up: &UniPoly,
) -> Vec<VTuple> {
    let mut expected = Vec::new();
    for tv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0)).unwrap_or_default() {
        if v_cmp(&tv, &Expr::int(0)) != Some(Ordering::Greater) {
            continue;
        }
        let xv = Expr::func(FuncKind::Log, vec![tv, v_rat_expr(base)]);
        if v_const_eq(&xv, &Expr::int(1)) {
            continue;
        }
        let yv = Expr::mul(vec![
            Expr::add(vec![xv.clone(), Expr::int(i64::from(shift))]),
            Expr::pow(
                Expr::func(FuncKind::Log, vec![xv.clone(), v_rat_expr(base)]),
                Expr::int(-1),
            ),
        ]);
        let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
        if v_tuple_satisfies(items, &env) {
            v_push(&mut expected, env);
        }
    }
    expected
}

fn v_match_y_div_log(l: &Expr, r: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, i32)> {
    for (ye, fe) in [(l, r), (r, l)] {
        if !matches!(ye, Expr::Symbol(s) if s == y) {
            continue;
        }
        let Expr::Mul(fs) = fe else { continue };
        if fs.len() != 2 {
            continue;
        }
        for (i, j) in [(0, 1), (1, 0)] {
            let Expr::Pow(den, ex) = &fs[j] else { continue };
            if v_const_rat(ex) != Some(Rat::from_i64(-1)) {
                continue;
            }
            let Expr::Func(FuncKind::Log, la) = den.as_ref() else {
                continue;
            };
            if la.len() != 2 || !matches!(&la[0], Expr::Symbol(s) if s == x) {
                continue;
            }
            let base = v_const_rat(&la[1])?;
            let num = UniPoly::from_expr(&fs[i], x).ok()??;
            if num.degree() == Some(1) && num.coeff(1) == Rat::one() && num.coeff(0).is_integer() {
                let sh = i32::try_from(num.coeff(0).numer().to_i64()?).ok()?;
                return Some((base, sh));
            }
        }
    }
    None
}
