//! Composite-argument bounded 1-variable trigonometric equations:
//! `trig(c * pi * sqrt(Q(x))) = rhs` and `asin/acos/atan(c1 + trig(u)) = c2`.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::common::{
    diff_expr, flatten_mul, fold_trig_consts, is_circ, linear_angle, pi_expr, pi_multiple,
    prod_expr, rat_f64,
};
use super::eval::eval_f64_var;
use super::finite::{FiniteBox, enumerate_fams_in_box};
use super::ms_poly::{lift_trig_value, solve_ms_poly};
use super::poly::solve_periodic_eq;
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};

/// Solves `trig(c * pi * sqrt(Q(x))) = rhs` where `Q(x) >= 0` is bounded on `[lo, hi]`.
pub(super) fn try_trig_of_sqrt_poly(
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    fbox: &FiniteBox,
) -> Option<Vec<Expr>> {
    let (fk, arg, rhs) = match (fl, fr) {
        (Expr::Func(k, a), r) if is_circ(*k) && a.len() == 1 && !r.free_symbols().contains(var) => {
            (*k, &a[0], r)
        }
        (l, Expr::Func(k, a)) if is_circ(*k) && a.len() == 1 && !l.free_symbols().contains(var) => {
            (*k, &a[0], l)
        }
        _ => return None,
    };
    let (scale_pi, rad) = extract_pi_sqrt(arg, var)?;
    let max_rad = (0..=64)
        .filter_map(|i| eval_f64_var(&rad, var, fbox.lo + (fbox.hi - fbox.lo) * (i as f64 / 64.0)))
        .fold(0.0f64, f64::max);
    let max_theta = scale_pi.abs() * core::f64::consts::PI * max_rad.max(0.0).sqrt();
    if max_theta > 80.0 {
        return None;
    }
    let dummy = SymbolId::new("__th_fin");
    let th_fams = lift_trig_value(
        fk,
        rhs,
        &linear_angle(&Expr::Symbol(dummy.clone()), &dummy)?,
    )?;
    let th_box = FiniteBox {
        lo: 0.0,
        hi: max_theta + 1e-6,
        lo_expr: Expr::int(0),
        hi_expr: Expr::int(0),
        lo_closed: true,
        hi_closed: true,
    };
    lift_rad_thetas(
        &enumerate_fams_in_box(&th_fams, &th_box)?,
        &rad,
        scale_pi,
        var,
    )
}

fn lift_rad_thetas(
    thetas: &[Expr],
    rad: &Expr,
    scale_pi: f64,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    let scale_expr = pi_expr(&approx_rat(scale_pi)?);
    let mut out = Vec::new();
    for th in thetas {
        let sq_rhs = canon(&Expr::pow(
            Expr::mul(vec![
                th.clone(),
                Expr::pow(scale_expr.clone(), Expr::int(-1)),
            ]),
            Expr::int(2),
        ))
        .ok()?;
        let eq = clear_neg_pow_in(&diff_expr(rad, &sq_rhs), var)?;
        if let Some(rs) = extract_var_ms_poly(&eq, var).and_then(|p| solve_ms_poly(&p)) {
            out.extend(rs);
        }
    }
    Some(out)
}

fn extract_pi_sqrt(arg: &Expr, var: &SymbolId) -> Option<(f64, Expr)> {
    let mut facs = Vec::new();
    flatten_mul(arg, &mut facs);
    let (mut rad, mut consts) = (None, Vec::new());
    for f in facs {
        if !f.free_symbols().contains(var) {
            consts.push(f);
        } else if rad.is_none()
            && let Expr::Func(FuncKind::Sqrt, ref a) = f
            && a.len() == 1
        {
            rad = Some(a[0].clone());
        } else {
            return None;
        }
    }
    Some((rat_f64(&pi_multiple(&prod_expr(consts))?)?, rad?))
}

fn approx_rat(v: f64) -> Option<Rat> {
    for d in 1..=12i64 {
        let n = (v * d as f64).round() as i64;
        if (v - n as f64 / d as f64).abs() < 1e-9 {
            return Rat::new(Int::from_i64(n), Int::from_i64(d)).ok();
        }
    }
    None
}

/// Handles `acos(c1 + trig(u)) = c2` / `asin(c1 + trig(u)) = c2` on a finite box.
pub(super) fn try_inv_trig_of_trig(
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    fbox: &FiniteBox,
) -> Option<Vec<Expr>> {
    let (kind, inner, rhs) = match (fl, fr) {
        (Expr::Func(k @ (FuncKind::Asin | FuncKind::Acos | FuncKind::Atan), a), r)
            if a.len() == 1 && !r.free_symbols().contains(var) =>
        {
            (*k, &a[0], r)
        }
        (l, Expr::Func(k @ (FuncKind::Asin | FuncKind::Acos | FuncKind::Atan), a))
            if a.len() == 1 && !l.free_symbols().contains(var) =>
        {
            (*k, &a[0], l)
        }
        _ => return None,
    };
    let inv_k = match kind {
        FuncKind::Asin => FuncKind::Sin,
        FuncKind::Acos => FuncKind::Cos,
        _ => FuncKind::Tan,
    };
    let val = fold_trig_consts(&Expr::func(inv_k, vec![rhs.clone()]));
    let eq = Expr::rel(RelOp::Eq, inner.clone(), val);
    enumerate_fams_in_box(&solve_periodic_eq(&eq, var)?, fbox)
}
