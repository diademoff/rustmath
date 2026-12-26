//! 2D radical-curve isolation (`y = c*sqrt(p*x + q) + d`) and symmetric
//! diamond-circle elimination (`c1*|x| + c2*|y| = d(a)` with `x^2 + y^2 = r(a)`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::ir::{EndSpec, QueryKind, QueryTask, VarDom};
use super::parse_expr::{parse_pred, rat_to_expr};

/// Isolates `keep = c * sqrt(p * elim + q) + d` into `elim = (((keep - d)/c)^2 - q)/p`.
pub(super) fn isolate_sqrt_curve(
    lhs: &Expr,
    rhs: &Expr,
    elim: &SymbolId,
    keep: &SymbolId,
    _param: &SymbolId,
) -> Option<(Expr, VarDom)> {
    if lhs != &Expr::Symbol(keep.clone()) || rhs.free_symbols().contains(keep) {
        return None;
    }
    let (c, rad, d) = parse_scaled_sqrt_shift(rhs)?;
    if c.is_zero() || !rad.free_symbols().contains(elim) {
        return None;
    }
    let (p, q) = extract_linear_radicand(&rad, elim)?;
    let shifted = Expr::add(vec![Expr::Symbol(keep.clone()), rat_to_expr(&d.neg_val())]);
    let inv_c2 = c.checked_mul(&c).ok()?.checked_recip().ok()?;
    let sq = Expr::mul(vec![rat_to_expr(&inv_c2), Expr::pow(shifted, Expr::int(2))]);
    let inv_p = p.checked_recip().ok()?;
    let repl = Expr::mul(vec![
        rat_to_expr(&inv_p),
        Expr::add(vec![sq, rat_to_expr(&q.neg_val())]),
    ]);
    let d_poly = UniPoly::constant(d);
    let dom = if c.is_positive() {
        VarDom::single(EndSpec::Poly(d_poly), true, EndSpec::PosInf, false)
    } else {
        VarDom::single(EndSpec::NegInf, false, EndSpec::Poly(d_poly), true)
    };
    Some((repl, dom))
}

fn extract_linear_radicand(rad: &Expr, elim: &SymbolId) -> Option<(Rat, Rat)> {
    let mp = MultiPoly::from_expr(rad).ok()??;
    let coeffs = mp.coeffs_in(elim);
    if coeffs.keys().any(|&deg| deg > 1) {
        return None;
    }
    let p = coeffs.get(&1)?.as_constant()?.clone();
    if p.is_zero() {
        return None;
    }
    let q = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    Some((p, q))
}

fn parse_scaled_sqrt_shift(expr: &Expr) -> Option<(Rat, Expr, Rat)> {
    let mut c_out: Option<(Rat, Expr)> = None;
    let mut shift = Rat::zero();
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    for t in terms {
        if let Some(r) = as_const_rat(t) {
            shift = shift.checked_add(&r).ok()?;
        } else if let Some((c, rad)) = scaled_sqrt(t) {
            if c_out.is_some() {
                return None;
            }
            c_out = Some((c, rad));
        } else {
            return None;
        }
    }
    let (c, rad) = c_out?;
    Some((c, rad, shift))
}

fn scaled_sqrt(expr: &Expr) -> Option<(Rat, Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some((Rat::one(), a[0].clone())),
        Expr::Mul(xs) => {
            let (mut c, mut rad) = (Rat::one(), None);
            for x in xs {
                if let Some(r) = as_const_rat(x) {
                    c = c.checked_mul(&r).ok()?;
                } else if let Expr::Func(FuncKind::Sqrt, a) = x
                    && a.len() == 1
                    && rad.is_none()
                {
                    rad = Some(a[0].clone());
                } else {
                    return None;
                }
            }
            Some((c, rad?))
        }
        _ => None,
    }
}

/// Handles symmetric `{c1*|x| + c2*|y| = d(a), x^2 + y^2 = r(a)}` via `u = |x| >= 0`.
pub(super) fn try_diamond_circle(
    eq1: &Expr,
    eq2: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    param: &SymbolId,
    op: RelOp,
    target: usize,
) -> Option<QueryTask> {
    for (d_eq, c_eq) in [(eq1, eq2), (eq2, eq1)] {
        let Some((c1, c2, d_poly)) = parse_diamond_eq(d_eq, vx, vy, param) else {
            continue;
        };
        let Some(r_poly) = parse_circle_eq(c_eq, vx, vy, param) else {
            continue;
        };
        let inv_c2 = c2.checked_recip().ok()?;
        let v_expr = Expr::mul(vec![
            rat_to_expr(&inv_c2),
            Expr::add(vec![
                d_poly.to_expr(param),
                Expr::mul(vec![rat_to_expr(&c1.neg_val()), Expr::Symbol(vx.clone())]),
            ]),
        ]);
        let u_eq = Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(Expr::Symbol(vx.clone()), Expr::int(2)),
                Expr::pow(v_expr, Expr::int(2)),
            ]),
            r_poly.to_expr(param),
        );
        let pred = parse_pred(&u_eq, vx, param, 0)?;
        return Some(QueryTask {
            param: param.clone(),
            param_dom: VarDom::all_reals(),
            x_dom: VarDom::single(EndSpec::Poly(UniPoly::zero()), true, EndSpec::PosInf, false),
            body: pred,
            kind: QueryKind::WeightedSym2D {
                c1,
                c2,
                d_poly,
                op,
                target,
            },
        });
    }
    None
}

fn parse_diamond_eq(
    eq: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    param: &SymbolId,
) -> Option<(Rat, Rat, UniPoly)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        (**l).clone(),
        Expr::mul(vec![Expr::int(-1), (**r).clone()]),
    ]);
    let (mut c1, mut c2, mut rest) = (Rat::zero(), Rat::zero(), Vec::new());
    collect_abs_lin(&diff, vx, vy, &Rat::one(), &mut c1, &mut c2, &mut rest)?;
    if c1.is_zero() || c2.is_zero() {
        return None;
    }
    let rest_e = if rest.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(rest)
    };
    let d_poly = UniPoly::from_expr(&rest_e, param)
        .ok()??
        .checked_neg()
        .ok()?;
    if c1.is_negative() {
        Some((c1.neg_val(), c2.neg_val(), d_poly.checked_neg().ok()?))
    } else {
        Some((c1, c2, d_poly))
    }
}

fn collect_abs_lin(
    expr: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    scale: &Rat,
    c1: &mut Rat,
    c2: &mut Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    let syms = expr.free_symbols();
    if !syms.contains(vx) && !syms.contains(vy) {
        rest.push(Expr::mul(vec![rat_to_expr(scale), expr.clone()]));
        return Some(());
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|x| collect_abs_lin(x, vx, vy, scale, c1, c2, rest)),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if a[0] == Expr::Symbol(vx.clone()) {
                *c1 = c1.checked_add(scale).ok()?;
                Some(())
            } else if a[0] == Expr::Symbol(vy.clone()) {
                *c2 = c2.checked_add(scale).ok()?;
                Some(())
            } else {
                None
            }
        }
        Expr::Mul(xs) => collect_abs_lin_mul(xs, vx, vy, scale, c1, c2, rest),
        _ => None,
    }
}

fn collect_abs_lin_mul(
    xs: &[Expr],
    vx: &SymbolId,
    vy: &SymbolId,
    scale: &Rat,
    c1: &mut Rat,
    c2: &mut Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    let (mut k, mut inner) = (scale.clone(), None);
    for x in xs {
        if let Some(r) = as_const_rat(x) {
            k = k.checked_mul(&r).ok()?;
        } else if inner.is_none() {
            inner = Some(x);
        } else {
            return None;
        }
    }
    collect_abs_lin(inner?, vx, vy, &k, c1, c2, rest)
}

fn parse_circle_eq(eq: &Expr, vx: &SymbolId, vy: &SymbolId, param: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        (**l).clone(),
        Expr::mul(vec![Expr::int(-1), (**r).clone()]),
    ]);
    let mp = MultiPoly::from_expr(&diff).ok()??;
    let x_sq = MultiPoly::var(vx.clone()).checked_pow(2).ok()?;
    let y_sq = MultiPoly::var(vy.clone()).checked_pow(2).ok()?;
    let sum_sq = x_sq.checked_add(&y_sq).ok()?;
    let rem = mp.checked_sub(&sum_sq).ok()?;
    if rem.to_expr().free_symbols().contains(vx) || rem.to_expr().free_symbols().contains(vy) {
        let neg_rem = mp.checked_add(&sum_sq).ok()?;
        if neg_rem.to_expr().free_symbols().contains(vx)
            || neg_rem.to_expr().free_symbols().contains(vy)
        {
            return None;
        }
        return UniPoly::from_expr(&neg_rem.to_expr(), param).ok()?;
    }
    UniPoly::from_expr(&rem.to_expr(), param)
        .ok()?
        .and_then(|u| u.checked_neg().ok())
}

pub(super) fn as_const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        _ => None,
    }
}
