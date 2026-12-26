//! Part C1 helper: Even-in-`x` symmetry uniqueness systems (conjugate-radical
//! linear systems and bounded trigonometric uniqueness via `x = 0` necessity + sufficiency).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::iff2d::eq_multipoly;
use super::num::{clean_expr, const_rat, int_to_rat, rat_to_expr};
use super::parse::VarDom;
use super::pred::{parse_rat_pred, replace_exact};
use super::roots::certified_roots;
use super::subst::{solve_linear_var, substitute_expr};
use super::sys2d::parse_2d_card_or_exists;
use super::sys2d_lp::detect_param_2d;

pub(super) fn try_even_x_trig_or_rad_uniq(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (tuple, sys, op, target, _) = parse_2d_card_or_exists(input)?;
    if tuple.len() != 2 || op != RelOp::Eq || target != 1 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let Expr::System(eqs) = sys else { return None };
    if eqs.len() != 2 {
        return None;
    }
    let param = detect_param_2d(sys, x, y, opt_target)?;
    try_conjugate_rad_linear_sys(eqs, x, y, &param)
        .or_else(|| try_even_trig_tan_sq_uniq(eqs, x, y, &param))
        .map(|ivs| (param, ivs))
}

fn try_conjugate_rad_linear_sys(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let r_sym = SymbolId::new("__r");
    let mps = rewrite_conjugate_rad_eqs(eqs, x, y, &r_sym)?;
    let (y_expr, _) = solve_linear_var(&mps[1], y)?;
    let r_eq = substitute_expr(&mps[0].to_expr(), y, &y_expr);
    let (r_num, _) = crate::poly::rational::extract_multivar_rational(&r_eq).ok()??;
    let (r_expr, r_den) = solve_linear_var(&r_num, &r_sym)?;
    let dx = SymbolId::new("__dr");
    let q = Query1D::ForAll {
        dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: Pred1D::And(vec![
            parse_rat_pred(RelOp::Eq, &r_expr, &Expr::int(1), &dx, param)?,
            parse_rat_pred(RelOp::Neq, &r_den.to_expr(), &Expr::int(0), &dx, param)?,
        ]),
    };
    solve_query_1d(&VarDom::all_reals(), &q)
}

fn rewrite_conjugate_rad_eqs(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    r_sym: &SymbolId,
) -> Option<[MultiPoly; 2]> {
    let rad_x = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::pow(Expr::Symbol(x.clone()), Expr::int(2)),
            Expr::int(1),
        ])],
    );
    let recip_conj = Expr::pow(
        Expr::add(vec![Expr::Symbol(x.clone()), rad_x.clone()]),
        Expr::int(-1),
    );
    let conj_val = Expr::add(vec![
        rad_x.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(x.clone())]),
    ]);
    let mut mps = Vec::with_capacity(2);
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let diff = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        let step = replace_exact(
            &replace_exact(&diff, &recip_conj, &conj_val),
            &rad_x,
            &Expr::Symbol(r_sym.clone()),
        );
        let mp = MultiPoly::from_expr(&step).ok()??;
        if mp.degree_in(x) != 0 || mp.degree_in(y) > 1 || mp.degree_in(r_sym) > 1 {
            return None;
        }
        mps.push(mp);
    }
    Some([mps.remove(0), mps.remove(0)])
}

fn try_even_trig_tan_sq_uniq(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let (tan_eq, other) = if contains_tan_sq(&eqs[1], x) {
        (&eqs[1], &eqs[0])
    } else if contains_tan_sq(&eqs[0], x) {
        (&eqs[0], &eqs[1])
    } else {
        return None;
    };
    let tan_mp = eq_multipoly(&clean_trig_at_zero(&substitute_expr(
        tan_eq,
        x,
        &Expr::int(0),
    ))?)?;
    if tan_mp
        != MultiPoly::var(y.clone())
            .checked_pow(2)
            .ok()?
            .checked_sub(&MultiPoly::one())
            .ok()?
    {
        return None;
    }
    let other_mp0 = eq_multipoly(&clean_trig_at_zero(&substitute_expr(
        other,
        x,
        &Expr::int(0),
    ))?)?;
    let mut out = Vec::new();
    for y_val in [1i64, -1] {
        let poly_a = other_mp0
            .substitute_var(y, &MultiPoly::constant(int_to_rat(y_val)))
            .ok()?;
        let uni_a = UniPoly::from_expr(&poly_a.to_expr(), param).ok()??;
        for av in certified_roots(&uni_a)? {
            if av.b().is_zero()
                && y_val == 1
                && av.a().is_positive()
                && verify_even_pos_x2_bound(other, x, y, param, av.a())
            {
                out.push(Interval::point(clean_expr(av.to_expr())));
            }
        }
    }
    Some(out)
}

fn contains_tan_sq(expr: &Expr, x: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Pow(b, e)
            if matches!(b.as_ref(), Expr::Func(FuncKind::Tan, a) if a.len() == 1 && a[0] == Expr::Symbol(x.clone()))
            && const_rat(e) == Some(Rat::from_i64(2))
    ) || expr.any_child(|c| contains_tan_sq(c, x))
}

fn clean_trig_at_zero(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Tan, args)
            if args.len() == 1 && const_rat(&args[0]) == Some(Rat::zero()) =>
        {
            Some(Expr::int(0))
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = clean_trig_at_zero(&args[0])?;
            Some(if const_rat(&inner) == Some(Rat::zero()) {
                Expr::int(0)
            } else {
                Expr::func(FuncKind::Abs, vec![inner])
            })
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(clean_trig_at_zero)
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(clean_trig_at_zero)
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(clean_trig_at_zero(a)?, clean_trig_at_zero(b)?)),
        Expr::Rel(op, a, b) => Some(Expr::rel(
            *op,
            clean_trig_at_zero(a)?,
            clean_trig_at_zero(b)?,
        )),
        other => Some(other.clone()),
    }
}

fn verify_even_pos_x2_bound(
    other: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    a: &Rat,
) -> bool {
    let s_sym = SymbolId::new("__abssin");
    let target = Expr::func(
        FuncKind::Abs,
        vec![Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())])],
    );
    let swapped = replace_exact(
        &substitute_expr(other, param, &rat_to_expr(a)),
        &target,
        &Expr::Symbol(s_sym.clone()),
    );
    let Some(mp) = eq_multipoly(&swapped) else {
        return false;
    };
    let Some(cy) = mp
        .coeffs_in(y)
        .get(&1)
        .and_then(|m| m.as_constant().cloned())
    else {
        return false;
    };
    let Ok(inv) = cy.neg_val().checked_recip() else {
        return false;
    };
    let y0 = mp
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let Ok(ymp) = y0.checked_scale(&inv) else {
        return false;
    };
    let get_c = |v: &SymbolId, d: u32| {
        ymp.coeffs_in(v)
            .get(&d)
            .and_then(|m| m.as_constant().cloned())
            .unwrap_or_else(Rat::zero)
    };
    let c0 = ymp
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    c0 == Rat::one()
        && get_c(x, 2).is_positive()
        && !get_c(&s_sym, 1).is_negative()
        && ymp.terms().len() <= 3
}
