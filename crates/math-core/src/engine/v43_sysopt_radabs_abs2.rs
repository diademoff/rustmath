//! 2-var `abs`/radical squeeze and piecewise-linear `abs` systems (RA5b–e).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, exact_cmp, flatten_items, flip_rel, neg_expr,
    poly_coeff_1, poly_const, poly_total_degree, rat_expr, solve_quad_rat, sub_one, tuple_ok,
};
use super::radabs::RadSysAns;
use super::radabs_abs::abs_linear_1var;

/// RA5b–e: 2-var systems with `abs`/radical squeezes or piecewise-linear `abs`.
pub(super) fn try_solve_abs_2var(input: &Expr) -> Option<RadSysAns> {
    let Expr::System(raw) = input else {
        return None;
    };
    let items = flatten_items(raw);
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return None;
    }
    super::radabs_abs::try_abs_circle_squeeze(&items, &syms)
        .or_else(|| try_abs_lin_and_sqrt(&items, &syms))
        .or_else(|| try_abs_diamond_squeeze(&items, &syms))
        .or_else(|| try_decoupled_abs_sqrt(&items, &syms))
}

/// RA5c: `{L_1(x,y) + c*|L_2(x,y)| = 0, L_3(x,y) + d*sqrt(L_4(x,y)) = 0}`.
fn try_abs_lin_and_sqrt(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    if items.len() != 2 {
        return None;
    }
    let (x, y) = (&syms[0], &syms[1]);
    for (ai, si) in [(0, 1), (1, 0)] {
        let (Expr::Rel(RelOp::Eq, al, ar), Expr::Rel(RelOp::Eq, sl, sr)) = (&items[ai], &items[si])
        else {
            continue;
        };
        let (l1, c, l2) = parse_lin_plus_abs(&diff_expr(al, ar))?;
        let (l3, d, l4) = parse_lin_plus_sqrt(&diff_expr(sl, sr))?;
        let mut tuples = Vec::new();
        for sgn in [1i64, -1] {
            solve_abs_lin_branch(
                items,
                x,
                y,
                (&l1, &c, &l2),
                (&l3, &d, &l4),
                sgn,
                &mut tuples,
            )?;
        }
        return Some(RadSysAns {
            vars: syms.to_vec(),
            tuples: dedup_tuples(syms, tuples),
            rule: RuleId::new("sys_v43_rad_iso"),
        });
    }
    None
}

fn solve_abs_lin_branch(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    abs_eq: (&Expr, &Rat, &Expr),
    sqrt_eq: (&Expr, &Rat, &Expr),
    sgn: i64,
    tuples: &mut Vec<BTreeMap<SymbolId, Expr>>,
) -> Option<()> {
    let ((l1, c, l2), (l3, d, l4)) = (abs_eq, sqrt_eq);
    let lin = Expr::add(vec![
        l1.clone(),
        Expr::mul(vec![rat_expr(c), Expr::int(sgn), l2.clone()]),
    ]);
    let mp = MultiPoly::from_expr(&lin).ok()??;
    if poly_total_degree(&mp) != 1 {
        return Some(());
    }
    let (piv, oth, piv_e) = elim_linear_pivot(&mp, x, y)?;
    let sq = diff_expr(
        &Expr::mul(vec![
            rat_expr(&d.checked_mul(d).ok()?),
            sub_one(l4, &piv, &piv_e),
        ]),
        &Expr::pow(sub_one(l3, &piv, &piv_e), Expr::int(2)),
    );
    let Ok(Some(up)) = UniPoly::from_expr(&sq, &oth) else {
        return Some(());
    };
    if up.is_zero() || up.degree().unwrap_or(9) > 2 {
        return Some(());
    }
    for ov in solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
        let env = BTreeMap::from([
            (piv.clone(), clean(&sub_one(&piv_e, &oth, &ov))),
            (oth.clone(), ov),
        ]);
        if tuple_ok(items, &env) {
            tuples.push(env);
        }
    }
    Some(())
}

fn elim_linear_pivot(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(SymbolId, SymbolId, Expr)> {
    let (cx, cy, c0) = (
        poly_coeff_1(mp, x, 1),
        poly_coeff_1(mp, y, 1),
        poly_const(mp),
    );
    let (piv, oth, cp, co) = if !cx.is_zero() {
        (x, y, cx, cy)
    } else {
        (y, x, cy, cx)
    };
    let piv_e = Expr::add(vec![
        Expr::mul(vec![
            rat_expr(&co.neg_val().checked_div(&cp).ok()?),
            Expr::Symbol(oth.clone()),
        ]),
        rat_expr(&c0.neg_val().checked_div(&cp).ok()?),
    ]);
    Some((piv.clone(), oth.clone(), piv_e))
}

fn parse_lin_plus_abs(e: &Expr) -> Option<(Expr, Rat, Expr)> {
    parse_lin_plus_func(e, FuncKind::Abs)
}

fn parse_lin_plus_sqrt(e: &Expr) -> Option<(Expr, Rat, Expr)> {
    parse_lin_plus_func(e, FuncKind::Sqrt)
}

fn parse_lin_plus_func(e: &Expr, kind: FuncKind) -> Option<(Expr, Rat, Expr)> {
    let terms = match e {
        Expr::Add(xs) => xs.as_slice(),
        _ => std::slice::from_ref(e),
    };
    let (mut found, mut rest) = (None, Vec::new());
    for t in terms {
        if let Some((c, arg)) = match_func_term(t, kind) {
            if found.is_some() {
                return None;
            }
            found = Some((c, arg));
        } else {
            rest.push(t.clone());
        }
    }
    let (c, arg) = found?;
    let l_rest = Expr::add(rest);
    let m1 = MultiPoly::from_expr(&l_rest).ok()??;
    let m2 = MultiPoly::from_expr(&arg).ok()??;
    (poly_total_degree(&m1) <= 1 && poly_total_degree(&m2) == 1).then_some((l_rest, c, arg))
}

fn match_func_term(e: &Expr, kind: FuncKind) -> Option<(Rat, Expr)> {
    match e {
        Expr::Func(k, a) if *k == kind && a.len() == 1 => Some((Rat::one(), a[0].clone())),
        Expr::Mul(xs) => {
            let (mut c, mut arg) = (Rat::one(), None);
            for item in xs {
                if let Some(r) = const_rat(item) {
                    c = c.checked_mul(&r).ok()?;
                } else if arg.is_none()
                    && let Expr::Func(k, a) = item
                    && *k == kind
                    && a.len() == 1
                {
                    arg = Some(a[0].clone());
                } else {
                    return None;
                }
            }
            Some((c, arg?))
        }
        _ => None,
    }
}

/// RA5d: `{|L_y(y)| + |a*x + b1| <= R, |L_y(y)| + |a*x + b2| <= R}` with `|b1-b2| >= 2R`.
fn try_abs_diamond_squeeze(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    if items.len() != 2 {
        return None;
    }
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        let (ly1, (a1, b1), r1) = parse_abs_diamond_ineq(&items[0], x, y)?;
        let (ly2, (a2, b2), r2) = parse_abs_diamond_ineq(&items[1], x, y)?;
        if ly1 != ly2 || a1.abs() != a2.abs() || a1.is_zero() || r1 != r2 || !r1.is_positive() {
            continue;
        }
        let x1 = b1.neg_val().checked_div(&a1).ok()?;
        let x2 = b2.neg_val().checked_div(&a2).ok()?;
        let gap = a1
            .abs()
            .checked_mul(&x1.checked_sub(&x2).ok()?.abs())
            .ok()?;
        let two_r = r1.checked_mul(&Rat::from_i64(2)).ok()?;
        if gap < two_r {
            continue;
        }
        if gap > two_r {
            return Some(RadSysAns {
                vars: syms.to_vec(),
                tuples: Vec::new(),
                rule: RuleId::new("sys_v43_side_ineq"),
            });
        }
        let xv = rat_expr(
            &x1.checked_add(&x2)
                .ok()?
                .checked_div(&Rat::from_i64(2))
                .ok()?,
        );
        let yv = rat_expr(&ly1.1.neg_val().checked_div(&ly1.0).ok()?);
        let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
        if tuple_ok(items, &env) {
            return Some(RadSysAns {
                vars: syms.to_vec(),
                tuples: vec![env],
                rule: RuleId::new("sys_v43_side_ineq"),
            });
        }
    }
    None
}

type DiamondIneq = ((Rat, Rat), (Rat, Rat), Rat);

fn parse_abs_diamond_ineq(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<DiamondIneq> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let (lhs, rhs) = match op {
        RelOp::Le => (l.as_ref(), r.as_ref()),
        RelOp::Ge => (r.as_ref(), l.as_ref()),
        _ => return None,
    };
    let cap = const_rat(rhs)?;
    let Expr::Add(ts) = lhs else { return None };
    if ts.len() != 2 {
        return None;
    }
    for (i, j) in [(0, 1), (1, 0)] {
        if let (Some(lx), Some(ly)) = (abs_linear_1var(&ts[i], x), abs_linear_1var(&ts[j], y)) {
            return Some((ly, lx, cap));
        }
    }
    None
}

/// RA5e: `{P(|x|) = 0, c*sqrt(Q(y)) op L(x)}` where every surviving `x` forces unique `y`.
fn try_decoupled_abs_sqrt(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    if items.len() != 2 {
        return None;
    }
    for (ei, ii) in [(0, 1), (1, 0)] {
        for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
            let (x, y) = (&syms[xi], &syms[yi]);
            let Some(xs) = solve_abs_quad_1var(&items[ei], x) else {
                continue;
            };
            let Some((c, qy, lx, op)) = parse_sqrt_quad_ineq(&items[ii], x, y) else {
                continue;
            };
            if !qy.coeff(2).is_positive() {
                continue;
            }
            let y_vert = qy
                .coeff(1)
                .neg_val()
                .checked_div(&qy.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
                .ok()?;
            let q_min = qy.eval_rat(&y_vert).ok()?;
            if !q_min.is_positive() {
                continue;
            }
            let tuples = collect_decoupled_tuples(items, x, y, xs, &c, &lx, op, &y_vert, &q_min)?;
            return Some(RadSysAns {
                vars: syms.to_vec(),
                tuples: dedup_tuples(syms, tuples),
                rule: RuleId::new("sys_v43_side_ineq"),
            });
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn collect_decoupled_tuples(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    xs: Vec<Expr>,
    c: &Rat,
    lx: &Expr,
    op: RelOp,
    y_vert: &Rat,
    q_min: &Rat,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let eff_op = if c.is_negative() { flip_rel(op) } else { op };
    if eff_op != RelOp::Le {
        return None;
    }
    let mut tuples = Vec::new();
    for xv in xs {
        let rhs_r = const_rat(&clean(&sub_one(lx, x, &xv)))?;
        let bound = rhs_r.checked_div(c).ok()?;
        if bound.is_negative() {
            continue;
        }
        let b2 = bound.checked_mul(&bound).ok()?;
        match b2.cmp(q_min) {
            Ordering::Less => continue,
            Ordering::Equal => {
                let env = BTreeMap::from([(x.clone(), xv), (y.clone(), rat_expr(y_vert))]);
                if tuple_ok(items, &env) {
                    tuples.push(env);
                }
            }
            Ordering::Greater => return None,
        }
    }
    Some(tuples)
}

fn solve_abs_quad_1var(eq: &Expr, x: &SymbolId) -> Option<Vec<Expr>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let d = diff_expr(l, r);
    if !d.free_symbols().iter().all(|s| s == x) {
        return None;
    }
    let u = SymbolId::new("__ru");
    let rw = rw_abs_x(&d, x, &u)?;
    let up = UniPoly::from_expr(&rw, &u).ok()??;
    if up.is_zero() || up.degree()? > 2 {
        return None;
    }
    let mut out = Vec::new();
    for rv in solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
        match exact_cmp(&rv, &Expr::int(0))? {
            Ordering::Less => {}
            Ordering::Equal => out.push(Expr::int(0)),
            Ordering::Greater => {
                out.push(clean(&neg_expr(rv.clone())));
                out.push(rv);
            }
        }
    }
    Some(out)
}

fn rw_abs_x(e: &Expr, x: &SymbolId, u: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Abs, a)
            if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == x) =>
        {
            Some(Expr::Symbol(u.clone()))
        }
        Expr::Pow(b, ex)
            if matches!(b.as_ref(), Expr::Symbol(s) if s == x)
                && const_rat(ex) == Some(Rat::from_i64(2)) =>
        {
            Some(Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| rw_abs_x(c, x, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| rw_abs_x(c, x, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ if e.free_symbols().is_empty() => Some(e.clone()),
        _ => None,
    }
}

fn parse_sqrt_quad_ineq(
    rel: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Rat, UniPoly, Expr, RelOp)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if !matches!(op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    for (sq_e, lx_e, use_op) in [
        (l.as_ref(), r.as_ref(), *op),
        (r.as_ref(), l.as_ref(), flip_rel(*op)),
    ] {
        if !lx_e.free_symbols().iter().all(|s| s == x) {
            continue;
        }
        let Some((c, rad)) = match_func_term(sq_e, FuncKind::Sqrt) else {
            continue;
        };
        if c.is_zero() || !rad.free_symbols().iter().all(|s| s == y) {
            continue;
        }
        let qy = UniPoly::from_expr(&rad, y).ok()??;
        if qy.degree() == Some(2) {
            return Some((c, qy, lx_e.clone(), use_op));
        }
    }
    None
}
