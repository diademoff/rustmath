//! Part C2 helper: Ellipsoid Schur-complement projection, factorable cubic
//! root-set closed-form extrema, and Chebyshev minimax.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::binders::real_exists;
use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::interval::real_set::{Bound, Interval, RealSet};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::deriv::pick_param;
use super::iff2d::eq_multipoly;
use super::num::{clean_expr, const_rat, int_to_rat, rat_to_expr};
use super::opt::compact_const_endpoints;
use super::parse::{VarDom, func_call_args, parse_binder};
use super::pred::replace_exact;
use super::roots::certified_roots;
use super::subst::{expr_minmax_pair, solve_2x2_rat, substitute_expr};

pub(super) fn try_solve_expr(input: &Expr) -> Option<Expr> {
    try_ellipsoid_projection(input)
        .or_else(|| try_factorable_cubic_root_opt(input))
        .or_else(|| try_chebyshev_minimax(input))
}

/// Solves `opt_min` / `opt_max` of `set_builder(x, exists((y, z), Q(x, y, z) = c))` via
/// exact 2x2 Schur complement on the inner positive-definite quadratic form.
fn try_ellipsoid_projection(input: &Expr) -> Option<Expr> {
    let (is_min, sb) = match (
        func_call_args(input, "opt_min", 1),
        func_call_args(input, "opt_max", 1),
    ) {
        (Some([sb]), None) => (true, sb),
        (None, Some([sb])) => (false, sb),
        _ => return None,
    };
    let [x_binder, ex_expr] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, domain) = parse_binder(x_binder, None)?;
    let (yz, eq_expr) = real_exists(ex_expr)?;
    if yz.len() != 2 || yz.contains(&x) {
        return None;
    }
    let (q2, q1, q0) = schur_complement_3d(&eq_multipoly(eq_expr)?, &x, &yz[0], &yz[1])?;
    let roots = certified_roots(&UniPoly::from_coeffs(vec![q0, q1, q2]).ok()?)?;
    // The eliminated positive-definite form attains every value above its minimum.
    let closed = |val: &QuadSurd| Bound::Finite {
        val: val.clone(),
        incl: true,
    };
    let range = RealSet::from_raw(vec![Interval {
        lo: closed(roots.first()?),
        hi: closed(roots.last()?),
    }])?;
    let allowed = domain.eval_at(&QuadSurd::from_rat(&Rat::zero()), std::convert::identity)?;
    let feasible = range.intersect(&allowed)?;
    let chosen = projection_extreme(feasible, domain.is_int, is_min)?;
    Some(clean_expr(chosen.to_expr()))
}

fn projection_extreme(mut set: RealSet<QuadSurd>, integer: bool, is_min: bool) -> Option<QuadSurd> {
    if !is_min {
        set.ivs.reverse();
    }
    for iv in set.ivs {
        if integer {
            let span = iv.integer_span()??;
            if !span.is_empty() {
                let n = if is_min { span.start() } else { span.end() };
                return Some(QuadSurd::from_rat(&int_to_rat(*n)));
            }
        } else {
            let bound = if is_min { iv.lo } else { iv.hi };
            return match bound {
                Bound::Finite { val, incl: true } => Some(val),
                _ => None,
            };
        }
    }
    None
}

fn schur_complement_3d(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
) -> Option<(Rat, Rat, Rat)> {
    if !is_quad_in_3vars(mp, x, y, z) {
        return None;
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let sign = if coeff3(mp, x, y, z, 0, 2, 0).is_negative() {
        int_to_rat(-1)
    } else {
        Rat::one()
    };
    let s = |ex, ey, ez| coeff3(mp, x, y, z, ex, ey, ez).checked_mul(&sign).ok();
    let (a00, a11, a01) = (
        s(0, 2, 0)?,
        s(0, 0, 2)?,
        s(0, 1, 1)?.checked_mul(&half).ok()?,
    );
    let det_a = a00
        .checked_mul(&a11)
        .ok()?
        .checked_sub(&a01.checked_mul(&a01).ok()?)
        .ok()?;
    if !a00.is_positive() || !det_a.is_positive() {
        return None;
    }
    let m_a = [[a00, a01.clone()], [a01, a11]];
    let bx = [
        s(1, 1, 0)?.checked_mul(&half).ok()?,
        s(1, 0, 1)?.checked_mul(&half).ok()?,
    ];
    let b0 = [
        s(0, 1, 0)?.checked_mul(&half).ok()?,
        s(0, 0, 1)?.checked_mul(&half).ok()?,
    ];
    let (u_x, u_0) = (
        solve_2x2_rat(m_a.clone(), bx.clone())?,
        solve_2x2_rat(m_a, b0.clone())?,
    );
    let q2 = s(2, 0, 0)?.checked_sub(&dot2(&bx, &u_x)?).ok()?;
    let q1 = s(1, 0, 0)?
        .checked_sub(&dot2(&bx, &u_0)?.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let q0 = s(0, 0, 0)?.checked_sub(&dot2(&b0, &u_0)?).ok()?;
    q2.is_positive().then_some((q2, q1, q0))
}

fn coeff3(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    ex: u32,
    ey: u32,
    ez: u32,
) -> Rat {
    let mut mon = BTreeMap::new();
    if ex > 0 {
        mon.insert(x.clone(), ex);
    }
    if ey > 0 {
        mon.insert(y.clone(), ey);
    }
    if ez > 0 {
        mon.insert(z.clone(), ez);
    }
    mp.terms().get(&mon).cloned().unwrap_or_else(Rat::zero)
}

fn is_quad_in_3vars(mp: &MultiPoly, x: &SymbolId, y: &SymbolId, z: &SymbolId) -> bool {
    mp.terms().keys().all(|m| {
        m.get(x).copied().unwrap_or(0)
            + m.get(y).copied().unwrap_or(0)
            + m.get(z).copied().unwrap_or(0)
            <= 2
            && m.keys().all(|k| k == x || k == y || k == z)
    })
}

fn dot2(p: &[Rat; 2], q: &[Rat; 2]) -> Option<Rat> {
    p[0].checked_mul(&q[0])
        .ok()?
        .checked_add(&p[1].checked_mul(&q[1]).ok()?)
        .ok()
}

/// Solves `opt_max` / `opt_min` of `set_builder(x in R, factorable_cubic(x, a) = 0)`
/// as an exact closed-form `Abs`-composed expression of the 3 linear roots.
fn try_factorable_cubic_root_opt(input: &Expr) -> Option<Expr> {
    let (is_min, sb) = match (
        func_call_args(input, "opt_min", 1),
        func_call_args(input, "opt_max", 1),
    ) {
        (Some([sb]), None) => (true, sb),
        (None, Some([sb])) => (false, sb),
        _ => return None,
    };
    let [binder, eq_expr] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, domain) = parse_binder(binder, None)?;
    if domain != VarDom::all_reals() {
        return None;
    }
    let param = pick_param(eq_expr, &x, None, None)?;
    let mp = eq_multipoly(eq_expr)?;
    if mp.degree_in(&x) != 3 {
        return None;
    }
    let roots = factor_cubic_into_affine_roots(&mp, &x, &param)?;
    let pair = expr_minmax_pair(roots[0].clone(), roots[1].clone(), is_min);
    Some(clean_expr(expr_minmax_pair(pair, roots[2].clone(), is_min)))
}

fn factor_cubic_into_affine_roots(
    mp: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<[Expr; 3]> {
    let cs = mp.coeffs_in(x);
    let c3 = cs.get(&3)?.as_constant()?.clone();
    if c3.is_zero() {
        return None;
    }
    let c2 = cs.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
    let cand1 = MultiPoly::var(x.clone())
        .checked_scale(&c3)
        .ok()?
        .checked_add(&c2)
        .ok()?;
    let quot = mp.exact_div_by(&cand1).ok()??;
    if quot.degree_in(x) != 2 || !quot.coeffs_in(x).get(&1).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    let neg_q0 = quot.coeffs_in(x).get(&0)?.checked_neg().ok()?;
    let sqrt_poly = exact_poly_sqrt_deg1(&UniPoly::from_expr(&neg_q0.to_expr(), param).ok()??)?;
    let r1 = c2
        .checked_neg()
        .ok()?
        .checked_scale(&c3.checked_recip().ok()?)
        .ok()?
        .to_expr();
    Some([
        clean_expr(r1),
        clean_expr(sqrt_poly.to_expr(param)),
        clean_expr(sqrt_poly.checked_neg().ok()?.to_expr(param)),
    ])
}

fn exact_poly_sqrt_deg1(poly: &UniPoly) -> Option<UniPoly> {
    if poly.degree() != Some(2) {
        return None;
    }
    let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    let (sa, sc) = (a.checked_exact_sqrt().ok()??, c.checked_exact_sqrt().ok()??);
    let two_sac = sa
        .checked_mul(&sc)
        .ok()?
        .checked_mul(&Rat::from_i64(2))
        .ok()?;
    if b == two_sac {
        UniPoly::from_coeffs(vec![sc, sa]).ok()
    } else if b == two_sac.neg_val() {
        UniPoly::from_coeffs(vec![sc.neg_val(), sa]).ok()
    } else {
        None
    }
}

/// Solves Chebyshev minimax `opt_argmin(a, opt_max(x in [l, r], |g(x) +/- a|))`.
fn try_chebyshev_minimax(input: &Expr) -> Option<Expr> {
    let [a_binder, inner] = func_call_args(input, "opt_argmin", 2)? else {
        return None;
    };
    let (a_sym, _) = parse_binder(a_binder, None)?;
    let [x_binder, abs_expr] = func_call_args(inner, "opt_max", 2)? else {
        return None;
    };
    let (x_sym, x_dom) = parse_binder(x_binder, None)?;
    let (lo, hi) = compact_const_endpoints(&x_dom)?;
    let Expr::Func(FuncKind::Abs, args) = abs_expr else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let g_expr = substitute_expr(&args[0], &a_sym, &Expr::int(0));
    let diff_a = Expr::add(vec![
        substitute_expr(&args[0], &a_sym, &Expr::int(1)),
        Expr::mul(vec![Expr::int(-1), g_expr.clone()]),
    ]);
    let c_a = const_rat(&diff_a)?;
    if c_a.is_zero() {
        return None;
    }
    let check_g = Expr::add(vec![
        args[0].clone(),
        Expr::mul(vec![
            rat_to_expr(&c_a.neg_val()),
            Expr::Symbol(a_sym.clone()),
        ]),
    ]);
    if crate::canon::canon(&check_g)
        .ok()?
        .free_symbols()
        .contains(&a_sym)
    {
        return None;
    }
    let (mn, mx) = poly_or_cbrt_minmax_on(&g_expr, &x_sym, &lo, &hi)?;
    let avg = mn
        .checked_add(&mx)
        .ok()?
        .checked_div(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    let opt_a = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&avg)
        .ok()?
        .checked_div(&QuadSurd::from_rat(&c_a))
        .ok()?;
    Some(clean_expr(opt_a.to_expr()))
}

fn poly_or_cbrt_minmax_on(
    g: &Expr,
    x: &SymbolId,
    lo: &Rat,
    hi: &Rat,
) -> Option<(QuadSurd, QuadSurd)> {
    if let Ok(Some(poly)) = UniPoly::from_expr(g, x) {
        return unipoly_minmax_on(&poly, lo, hi);
    }
    let u_sym = SymbolId::new("__u3");
    let cbrt_x = Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::Symbol(x.clone())]);
    let sub = substitute_expr(
        &replace_exact(g, &cbrt_x, &Expr::Symbol(u_sym.clone())),
        x,
        &Expr::pow(Expr::Symbol(u_sym.clone()), Expr::int(3)),
    );
    let poly = UniPoly::from_expr(&sub, &u_sym).ok()??;
    unipoly_minmax_on(&poly, &exact_cbrt_rat(lo)?, &exact_cbrt_rat(hi)?)
}

fn exact_cbrt_rat(r: &Rat) -> Option<Rat> {
    let n = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
    (-20..=20i64).find(|&k| k * k * k == n).map(int_to_rat)
}

fn unipoly_minmax_on(poly: &UniPoly, lo: &Rat, hi: &Rat) -> Option<(QuadSurd, QuadSurd)> {
    let (lo_s, hi_s) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut pts = vec![lo_s.clone(), hi_s.clone()];
    for rt in certified_roots(&poly.derivative().ok()?)? {
        if rt.cmp_real(&lo_s).ok()? != core::cmp::Ordering::Less
            && rt.cmp_real(&hi_s).ok()? != core::cmp::Ordering::Greater
        {
            pts.push(rt);
        }
    }
    let mut mn = poly.eval_surd(&pts[0]).ok()?;
    let mut mx = mn.clone();
    for pt in pts.iter().skip(1) {
        let v = poly.eval_surd(pt).ok()?;
        if v.cmp_real(&mn).ok()? == core::cmp::Ordering::Less {
            mn = v.clone();
        }
        if v.cmp_real(&mx).ok()? == core::cmp::Ordering::Greater {
            mx = v;
        }
    }
    Some((mn, mx))
}
