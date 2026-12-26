//! Part C2 core: Parametric 1D optimization inequalities (`opt_min` / `opt_max`
//! over polynomials, rationals, piecewise-abs quadratics, exponentials, and
//! radical-coefficient quadratics).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Interval, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::deriv::pick_param;
use super::num::{const_rat, flip_op};
use super::parse::{EndSpec, VarDom, func_call_args, parse_binder};
use super::pred::{parse_rat_pred, replace_exact};
use super::subst::rewrite_exp_poly;
use super::{finalize_expr_ans, finalize_param_set};

pub(super) fn try_solve(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(val) = super::opt_schur::try_solve_expr(input) {
        return Ok(finalize_expr_ans(input, val, Vec::new()));
    }
    if let Some((param, ivs)) = try_param_opt_ineq(input, opt_target) {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    super::opt_ext::try_solve_ext(input, opt_target)
}

fn try_param_opt_ineq(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::Rel(op, l, r) = input else {
        return None;
    };
    let (is_min, binder, body, eff_op, bound_e) = extract_opt_rel(*op, l, r)?;
    let (x, dom) = parse_binder(binder, None)?;
    let param = pick_param(body, &x, None, opt_target)?;
    if !is_min
        && is_unbounded_reals(&dom)
        && let Some(ivs) = try_quad_rad_coeff_opt_max(body, eff_op, bound_e, &x, &param)
    {
        return Some((param, ivs));
    }
    let is_compact = compact_const_endpoints(&dom).is_some();
    if !is_compact && !(is_unbounded_reals(&dom) && is_coercive_on_reals(body, &x, is_min)) {
        return None;
    }
    let use_forall = match (is_min, eff_op) {
        (true, RelOp::Gt | RelOp::Ge) | (false, RelOp::Lt | RelOp::Le) => true,
        (true, RelOp::Lt | RelOp::Le) | (false, RelOp::Gt | RelOp::Ge) => false,
        _ => return None,
    };
    let (eff_dom, pred) = build_opt_pred(body, eff_op, bound_e, &x, &dom, &param)?;
    let q = if use_forall {
        Query1D::ForAll { dom: eff_dom, pred }
    } else {
        Query1D::Exists { dom: eff_dom, pred }
    };
    Some((param, solve_query_1d(&VarDom::all_reals(), &q)?))
}

fn extract_opt_rel<'a>(
    op: RelOp,
    l: &'a Expr,
    r: &'a Expr,
) -> Option<(bool, &'a Expr, &'a Expr, RelOp, &'a Expr)> {
    if let Some([b, f]) = func_call_args(l, "opt_min", 2) {
        return Some((true, b, f, op, r));
    }
    if let Some([b, f]) = func_call_args(l, "opt_max", 2) {
        return Some((false, b, f, op, r));
    }
    if let Some([b, f]) = func_call_args(r, "opt_min", 2) {
        return Some((true, b, f, flip_op(op), l));
    }
    if let Some([b, f]) = func_call_args(r, "opt_max", 2) {
        return Some((false, b, f, flip_op(op), l));
    }
    None
}

fn build_opt_pred(
    body: &Expr,
    op: RelOp,
    bound_e: &Expr,
    x: &SymbolId,
    dom: &VarDom,
    param: &SymbolId,
) -> Option<(VarDom, Pred1D)> {
    if let Some(p) = parse_rat_pred(op, body, bound_e, x, param) {
        return Some((dom.clone(), p));
    }
    let (lo_r, hi_r) = compact_const_endpoints(dom)?;
    if !lo_r.is_integer() || !hi_r.is_integer() {
        return None;
    }
    let (lo_i, hi_i) = (
        i32::try_from(lo_r.numer().to_i64()?).ok()?,
        i32::try_from(hi_r.numer().to_i64()?).ok()?,
    );
    let diff = Expr::add(vec![
        body.clone(),
        Expr::mul(vec![Expr::int(-1), bound_e.clone()]),
    ]);
    let t_sym = SymbolId::new("__et");
    for base in [2i64, 3, 5] {
        let Some(rw) = rewrite_exp_poly(&diff, x, &t_sym, Some(base), false) else {
            continue;
        };
        if let Some(p) = parse_rat_pred(op, &rw, &Expr::int(0), &t_sym, param) {
            let b_rat = Rat::from_i64(base);
            let t_dom = VarDom::const_iv(
                Some((b_rat.checked_pow(lo_i).ok()?, true)),
                Some((b_rat.checked_pow(hi_i).ok()?, true)),
            );
            return Some((t_dom, p));
        }
    }
    None
}

fn is_coercive_on_reals(expr: &Expr, x: &SymbolId, is_min: bool) -> bool {
    let want_sign = if is_min { 1 } else { -1 };
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut has_quad = false;
    for t in terms {
        let Some((deg, sign)) = term_asym_x(t, x) else {
            return false;
        };
        if deg == 2 {
            if sign != want_sign {
                return false;
            }
            has_quad = true;
        } else if deg > 2 {
            return false;
        }
    }
    has_quad
}

fn term_asym_x(term: &Expr, x: &SymbolId) -> Option<(u32, i8)> {
    if !term.free_symbols().contains(x) {
        return Some((0, 0));
    }
    if let Ok(Some(mp)) = MultiPoly::from_expr(term) {
        let d = mp.degree_in(x);
        if d <= 1 {
            return Some((d, 0));
        }
        return (d == 2).then(|| {
            let cs = mp.coeffs_in(x);
            let c2 = cs.get(&2)?.as_constant()?;
            Some((2, if c2.is_positive() { 1 } else { -1 }))
        })?;
    }
    let (scale, inner) = match term {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), &a[0]),
        Expr::Mul(xs) if xs.len() == 2 => {
            match (const_rat(&xs[0]), &xs[1], &xs[0], const_rat(&xs[1])) {
                (Some(c), Expr::Func(FuncKind::Abs, a), _, _) if a.len() == 1 => (c, &a[0]),
                (_, _, Expr::Func(FuncKind::Abs, a), Some(c)) if a.len() == 1 => (c, &a[0]),
                _ => return None,
            }
        }
        _ => return None,
    };
    let mp = MultiPoly::from_expr(inner).ok()??;
    let d = mp.degree_in(x);
    if d <= 1 {
        return Some((d, 0));
    }
    (d == 2
        && mp
            .coeffs_in(x)
            .get(&2)?
            .as_constant()
            .is_some_and(|c| !c.is_zero()))
    .then_some((2, if scale.is_positive() { 1 } else { -1 }))
}

fn try_quad_rad_coeff_opt_max(
    body: &Expr,
    op: RelOp,
    bound_e: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let (a_e, b_s_e, c_e, rad) = extract_rad_quad_coeffs(body, x)?;
    let max_expr = Expr::add(vec![
        c_e,
        Expr::mul(vec![
            Expr::rat(-1, 4),
            Expr::pow(b_s_e, Expr::int(2)),
            rad.clone(),
            Expr::pow(a_e.clone(), Expr::int(-1)),
        ]),
    ]);
    let dx = SymbolId::new("__dm");
    let q = Query1D::ForAll {
        dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: Pred1D::And(vec![
            parse_rat_pred(RelOp::Lt, &a_e, &Expr::int(0), &dx, param)?,
            parse_rat_pred(RelOp::Ge, &rad, &Expr::int(0), &dx, param)?,
            parse_rat_pred(op, &max_expr, bound_e, &dx, param)?,
        ]),
    };
    solve_query_1d(&VarDom::all_reals(), &q)
}

fn extract_rad_quad_coeffs(body: &Expr, x: &SymbolId) -> Option<(Expr, Expr, Expr, Expr)> {
    let rad = find_sqrt_in_param(body, x)?;
    let s_sym = SymbolId::new("__sr");
    let swapped = replace_exact(
        body,
        &Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
        &Expr::Symbol(s_sym.clone()),
    );
    let mp = MultiPoly::from_expr(&swapped).ok()??;
    if mp.degree_in(x) != 2 || mp.degree_in(&s_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let a_mp = cs.get(&2)?;
    let b_mp = cs.get(&1)?;
    let c_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if a_mp.degree_in(&s_sym) != 0 || c_mp.degree_in(&s_sym) != 0 || b_mp.degree_in(&s_sym) != 1 {
        return None;
    }
    if !b_mp
        .coeffs_in(&s_sym)
        .get(&0)
        .is_none_or(MultiPoly::is_zero)
    {
        return None;
    }
    Some((
        a_mp.to_expr(),
        b_mp.coeffs_in(&s_sym).get(&1)?.to_expr(),
        c_mp.to_expr(),
        rad,
    ))
}

fn find_sqrt_in_param(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().contains(x) => {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(|i| find_sqrt_in_param(i, x)),
        Expr::Pow(b, e) => find_sqrt_in_param(b, x).or_else(|| find_sqrt_in_param(e, x)),
        _ => None,
    }
}

fn is_unbounded_reals(dom: &VarDom) -> bool {
    !dom.is_int
        && dom.excl.is_empty()
        && dom.ivs.len() == 1
        && matches!(dom.ivs[0].lo, EndSpec::NegInf)
        && matches!(dom.ivs[0].hi, EndSpec::PosInf)
}

pub(super) fn compact_const_endpoints(dom: &VarDom) -> Option<(Rat, Rat)> {
    if dom.is_int || !dom.excl.is_empty() || dom.ivs.len() != 1 {
        return None;
    }
    let iv = &dom.ivs[0];
    if !iv.lo_incl || !iv.hi_incl {
        return None;
    }
    let (EndSpec::Poly(lo), EndSpec::Poly(hi)) = (&iv.lo, &iv.hi) else {
        return None;
    };
    if lo.degree().unwrap_or(0) > 0 || hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (l, r) = (lo.coeff(0), hi.coeff(0));
    (l <= r).then_some((l, r))
}
