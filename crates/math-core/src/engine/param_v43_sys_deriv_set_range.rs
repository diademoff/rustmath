//! Part B helper: Range-inclusion queries (`interval subset_of {f(x,a) | x in R}`)
//! and integer-parameter exponential/trigonometric filters.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::deriv::pick_param;
use super::num::{BiPoly, const_rat, flip_op, int_to_rat};
use super::parse::{VarDom, func_call_args, parse_binder, parse_var_dom};
use super::pred::parse_rat_pred;
use super::subst::{log_base_int, rewrite_trig_poly};

/// Handles `interval_cc(l, r) subset_of set_builder(f(x, a), set_in(x, R))` for quadratics and
/// linear-fractional `sin(x)` / `cos(x)` functions.
pub(super) fn try_range_inclusion(
    lhs: &Expr,
    rhs: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    let [val_expr, binder] = func_call_args(rhs, "set_builder", 2)? else {
        return None;
    };
    let (x, x_dom) = parse_binder(binder, explicit_p)?;
    if x_dom.is_int || !x_dom.excl.is_empty() || x_dom.ivs.len() != 1 {
        return None;
    }
    let param = pick_param(val_expr, &x, explicit_p, opt_target)?;
    let target_dom = parse_var_dom(lhs, Some(&param))?;
    if let Some(q) = try_quad_range_query(val_expr, &x, &param, &target_dom) {
        return Some((param, q));
    }
    let y_sym = SymbolId::new("__ry");
    try_trig_fractional_range(val_expr, &x, &param, &y_sym, target_dom)
}

fn try_quad_range_query(
    val_expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    target_dom: &VarDom,
) -> Option<Query1D> {
    let mp = MultiPoly::from_expr(val_expr).ok()??;
    let bp = BiPoly::from_multi(&mp, x, param)?;
    if bp.deg_x() != Some(2) {
        return None;
    }
    let (a_u, b_u, c_u) = (bp.coeff(2), bp.coeff(1), bp.coeff(0));
    let a_bp = BiPoly::from_coeffs(vec![a_u.clone()]);
    let disc_y = BiPoly::from_coeffs(vec![
        b_u.checked_mul(&b_u)
            .ok()?
            .checked_sub(
                &a_u.checked_mul(&c_u)
                    .ok()?
                    .checked_scale(&Rat::from_i64(4))
                    .ok()?,
            )
            .ok()?,
        a_u.checked_scale(&Rat::from_i64(4)).ok()?,
    ]);
    let rr = |op, num| Pred1D::RatRel {
        op,
        num,
        den: BiPoly::one(),
    };
    let pred = Pred1D::Or(vec![
        Pred1D::And(vec![
            rr(RelOp::Eq, a_bp.clone()),
            rr(RelOp::Neq, BiPoly::from_coeffs(vec![b_u])),
        ]),
        Pred1D::And(vec![rr(RelOp::Neq, a_bp), rr(RelOp::Ge, disc_y)]),
    ]);
    Some(Query1D::ForAll {
        dom: target_dom.clone(),
        pred,
    })
}

fn try_trig_fractional_range(
    val_expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    y_sym: &SymbolId,
    target_dom: VarDom,
) -> Option<(SymbolId, Query1D)> {
    let t_sym = SymbolId::new("__rt");
    for use_cos in [false, true] {
        let Some(rw) = rewrite_trig_poly(val_expr, x, &t_sym, use_cos) else {
            continue;
        };
        let Ok(Some((num_mp, den_mp))) = extract_multivar_rational(&rw) else {
            continue;
        };
        let (nb, db) = (
            BiPoly::from_multi(&num_mp, &t_sym, param)?,
            BiPoly::from_multi(&den_mp, &t_sym, param)?,
        );
        if nb.deg_x().unwrap_or(0) > 1 || db.deg_x().unwrap_or(0) > 1 {
            continue;
        }
        let pred = build_mobius_range_pred(&nb, &db, y_sym, param)?;
        return Some((
            param.clone(),
            Query1D::ForAll {
                dom: target_dom,
                pred,
            },
        ));
    }
    None
}

fn build_mobius_range_pred(
    nb: &BiPoly,
    db: &BiPoly,
    y_sym: &SymbolId,
    param: &SymbolId,
) -> Option<Pred1D> {
    let (p1, p0, q1, q0) = (nb.coeff(1), nb.coeff(0), db.coeff(1), db.coeff(0));
    let det = p1
        .checked_mul(&q0)
        .ok()?
        .checked_sub(&p0.checked_mul(&q1).ok()?)
        .ok()?;
    let (p1e, p0e, q1e, q0e) = (
        p1.to_expr(param),
        p0.to_expr(param),
        q1.to_expr(param),
        q0.to_expr(param),
    );
    let y = Expr::Symbol(y_sym.clone());
    let e_lo = Expr::add(vec![
        Expr::mul(vec![Expr::int(-1), p1e.clone()]),
        p0e.clone(),
        Expr::mul(vec![y.clone(), q1e.clone()]),
        Expr::mul(vec![Expr::int(-1), y.clone(), q0e.clone()]),
    ]);
    let e_hi = Expr::add(vec![
        p1e,
        p0e,
        Expr::mul(vec![Expr::int(-1), y.clone(), q1e]),
        Expr::mul(vec![Expr::int(-1), y, q0e]),
    ]);
    Some(Pred1D::And(vec![
        Pred1D::RatRel {
            op: RelOp::Neq,
            num: BiPoly::from_coeffs(vec![det]),
            den: BiPoly::one(),
        },
        parse_rat_pred(
            RelOp::Le,
            &Expr::mul(vec![e_lo, e_hi]),
            &Expr::int(0),
            y_sym,
            param,
        )?,
    ]))
}

/// Handles integer-parameter queries with monotonic exponential or trig reductions.
pub(super) fn try_int_param_exp_or_trig(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (param_opt, inner) = extract_int_param_guard(input)?;
    if let Some([binder, body]) = func_call_args(inner, "forall_rel", 2) {
        let (x, dom) = parse_binder(binder, param_opt.as_ref())?;
        let param = pick_param(body, &x, param_opt.as_ref(), opt_target)?;
        let pred = parse_exp_base_rel(body, &x, &param)?;
        return Some((
            param,
            solve_query_1d(&VarDom::all_ints(), &Query1D::ForAll { dom, pred })?,
        ));
    }
    let [binder, body] = func_call_args(inner, "exists_rel", 2)? else {
        return None;
    };
    let (x, dom) = parse_binder(binder, param_opt.as_ref())?;
    let (inner_body, p2) = strip_inner_int_guard(body, param_opt.as_ref())?;
    let param = pick_param(inner_body, &x, p2.as_ref(), opt_target)?;
    if let Some(pred) = parse_exp_interval_in(inner_body, &x, &param) {
        return Some((
            param,
            solve_query_1d(&VarDom::all_ints(), &Query1D::Exists { dom, pred })?,
        ));
    }
    let (t_dom, pred) = parse_trig_eq_for_exists(inner_body, &x, &param)?;
    Some((
        param,
        solve_query_1d(&VarDom::all_ints(), &Query1D::Exists { dom: t_dom, pred })?,
    ))
}

fn extract_int_param_guard(expr: &Expr) -> Option<(Option<SymbolId>, &Expr)> {
    if let Some([l, r]) = func_call_args(expr, "and_rel", 2) {
        if let Some((p, d)) = parse_binder(r, None)
            && d.is_int
        {
            return Some((Some(p), l));
        }
        if let Some((p, d)) = parse_binder(l, None)
            && d.is_int
        {
            return Some((Some(p), r));
        }
    }
    if let Expr::System(items) = expr
        && items.len() == 2
    {
        if let Some((p, d)) = parse_binder(&items[0], None)
            && d.is_int
        {
            return Some((Some(p), &items[1]));
        }
        if let Some((p, d)) = parse_binder(&items[1], None)
            && d.is_int
        {
            return Some((Some(p), &items[0]));
        }
    }
    func_call_args(expr, "exists_rel", 2).map(|_| (None, expr))
}

fn strip_inner_int_guard<'a>(
    body: &'a Expr,
    outer_p: Option<&SymbolId>,
) -> Option<(&'a Expr, Option<SymbolId>)> {
    if let Some(p) = outer_p {
        return Some((body, Some(p.clone())));
    }
    let Expr::System(items) = body else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    if let Some((p, d)) = parse_binder(&items[1], None)
        && d.is_int
    {
        return Some((&items[0], Some(p)));
    }
    if let Some((p, d)) = parse_binder(&items[0], None)
        && d.is_int
    {
        return Some((&items[1], Some(p)));
    }
    None
}

fn parse_exp_base_rel(body: &Expr, x: &SymbolId, param: &SymbolId) -> Option<Pred1D> {
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    let Expr::Pow(base, exp) = l.as_ref() else {
        return None;
    };
    let (b, rhs) = (const_rat(base)?, const_rat(r)?);
    if !b.is_positive() || b.is_one() || !rhs.is_positive() {
        return None;
    }
    let eff_op = if b > Rat::one() { *op } else { flip_op(*op) };
    parse_rat_pred(eff_op, exp, &Expr::int(log_rat_base(&rhs, &b)?), x, param)
}

fn parse_exp_interval_in(body: &Expr, x: &SymbolId, param: &SymbolId) -> Option<Pred1D> {
    let [val, iv_expr] = func_call_args(body, "set_in", 2)? else {
        return None;
    };
    let Expr::Pow(base, exp) = val else {
        return None;
    };
    let b = const_rat(base)?;
    if !b.is_positive() || b.is_one() {
        return None;
    }
    let [lo_e, hi_e] = func_call_args(iv_expr, "interval_cc", 2)? else {
        return None;
    };
    let (lo_r, hi_r) = (const_rat(lo_e)?, const_rat(hi_e)?);
    if !hi_r.is_positive() {
        return None;
    }
    let mut preds = Vec::new();
    if lo_r.is_positive() {
        let op = if b > Rat::one() { RelOp::Ge } else { RelOp::Le };
        preds.push(parse_rat_pred(
            op,
            exp,
            &Expr::int(log_rat_base(&lo_r, &b)?),
            x,
            param,
        )?);
    }
    let op = if b > Rat::one() { RelOp::Le } else { RelOp::Ge };
    preds.push(parse_rat_pred(
        op,
        exp,
        &Expr::int(log_rat_base(&hi_r, &b)?),
        x,
        param,
    )?);
    Some(Pred1D::And(preds))
}

fn log_rat_base(val: &Rat, base: &Rat) -> Option<i64> {
    if val.is_one() {
        return Some(0);
    }
    if base.is_integer() {
        return log_base_int(val, base.numer().to_i64()?);
    }
    let inv = base.checked_recip().ok()?;
    inv.is_integer()
        .then(|| log_base_int(val, inv.numer().to_i64()?).map(|k| -k))
        .flatten()
}

fn parse_trig_eq_for_exists(
    body: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(VarDom, Pred1D)> {
    let Expr::Rel(RelOp::Eq, l, r) = body else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let t_sym = SymbolId::new("__tc");
    let rw_half = replace_cos_half_sq(&diff, x);
    for use_cos in [true, false] {
        if let Some(rw) = rewrite_trig_poly(&rw_half, x, &t_sym, use_cos)
            && let Some(pred) = parse_rat_pred(RelOp::Eq, &rw, &Expr::int(0), &t_sym, param)
        {
            return Some((
                VarDom::const_iv(Some((int_to_rat(-1), true)), Some((Rat::one(), true))),
                pred,
            ));
        }
    }
    None
}

fn replace_cos_half_sq(expr: &Expr, x: &SymbolId) -> Expr {
    match expr {
        Expr::Pow(b, e) if const_rat(e) == Some(Rat::from_i64(2)) => {
            if let Expr::Func(FuncKind::Cos, args) = b.as_ref()
                && args.len() == 1
                && let Ok(Some(u)) = UniPoly::from_expr(&args[0], x)
                && u.degree() == Some(1)
                && u.coeff(0).is_zero()
                && Rat::new(Int::one(), Int::from_i64(2)).ok() == Some(u.coeff(1))
            {
                return Expr::mul(vec![
                    Expr::rat(1, 2),
                    Expr::add(vec![
                        Expr::int(1),
                        Expr::func(FuncKind::Cos, vec![Expr::Symbol(x.clone())]),
                    ]),
                ]);
            }
            Expr::pow(replace_cos_half_sq(b, x), replace_cos_half_sq(e, x))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| replace_cos_half_sq(i, x)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| replace_cos_half_sq(i, x)).collect()),
        _ => expr.clone(),
    }
}
