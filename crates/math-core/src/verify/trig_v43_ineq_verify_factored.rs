//! Pure exact TCB verifier for Route 3C factored inv-trig/log/poly inequalities
//! (`Confidence::Proved`, zero floats).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{
    exact_eval, ineq_verify, interval_roots, interval_scan, obligations::VerificationContext, sturm,
};
use super::eval_util::{flatten_add, flatten_mul, flip_op, holds_ord, tcb_special_trig};
use super::sub_check::tcb_split_scaled_inv;

struct TcbFactor {
    sign_poly: Option<UniPoly>,
    lin_surd: Option<(UniPoly, QuadSurd, bool)>,
    dom_ge: Vec<UniPoly>,
    dom_gt: Vec<UniPoly>,
    in_denom: bool,
    is_inv: bool,
}

/// Pure TCB verifier for Route 3C factored inv-trig + log + poly inequalities.
pub(super) fn verify_inv_factored(
    _ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<Result<Confidence, VerifyFailure>> {
    let (final_op, factors) = parse_tcb_factored(op, left, right, var)?;
    let ok = check_factored_chart(final_op, &factors, Some(intervals));
    Some(
        ok.then_some(Confidence::Proved)
            .ok_or(VerifyFailure::IntervalSignMismatch),
    )
}

pub(super) fn verify_inv_factored_empty(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let Some((final_op, factors)) = parse_tcb_factored(op, left, right, var) else {
        return false;
    };
    check_factored_chart(final_op, &factors, None)
}

fn parse_tcb_factored(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, Vec<TcbFactor>)> {
    let (expr, eff) = if *right == Expr::int(0) {
        (left, op)
    } else if *left == Expr::int(0) {
        (right, flip_op(op))
    } else {
        return None;
    };
    let mut raw = Vec::new();
    flatten_mul(expr, &mut raw);
    let (mut factors, mut flip) = (Vec::new(), false);
    for f in raw {
        if let Some(r) = exact_eval::constant_rational(f) {
            if r.is_zero() {
                return None;
            }
            if r.is_negative() {
                flip = !flip;
            }
            continue;
        }
        let (base, denom) = match f {
            Expr::Pow(b, e) if **e == Expr::int(-1) => (b.as_ref(), true),
            other => (other, false),
        };
        factors.push(parse_one_tcb_factor(base, var, denom)?);
    }
    factors
        .iter()
        .any(|f| f.is_inv)
        .then_some((if flip { flip_op(eff) } else { eff }, factors))
}

fn parse_one_tcb_factor(expr: &Expr, var: &SymbolId, in_denom: bool) -> Option<TcbFactor> {
    if let Ok(Some(p)) = UniPoly::from_expr(expr, var) {
        return Some(TcbFactor {
            sign_poly: Some(p),
            lin_surd: None,
            dom_ge: Vec::new(),
            dom_gt: Vec::new(),
            in_denom,
            is_inv: false,
        });
    }
    tcb_inv_shift_factor(expr, var, in_denom).or_else(|| tcb_log_shift_factor(expr, var, in_denom))
}

fn tcb_inv_shift_factor(expr: &Expr, var: &SymbolId, in_denom: bool) -> Option<TcbFactor> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut inv_p, mut c_terms) = (None, Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_terms.push(t.clone());
            continue;
        }
        let (sc, k, u) = tcb_split_scaled_inv(t)?;
        if inv_p.is_some() || sc.is_zero() {
            return None;
        }
        inv_p = Some((k, u, sc));
    }
    let (k, arg, sc) = inv_p?;
    let neg_c = Expr::mul(vec![Expr::int(-1), Expr::add(c_terms)]);
    let c_expr = Expr::mul(vec![neg_c, Expr::Rat(Rat::one().checked_div(&sc).ok()?)]);
    let (trig_k, mut rev) = match k {
        FuncKind::Asin => (FuncKind::Sin, false),
        FuncKind::Acos => (FuncKind::Cos, true),
        FuncKind::Atan => (FuncKind::Tan, false),
        FuncKind::Acot => (FuncKind::Cot, true),
        _ => return None,
    };
    if sc.is_negative() {
        rev = !rev;
    }
    let val_e = tcb_special_trig(trig_k, &c_expr)?;
    let target = exact_eval::constant_expr_value(&val_e)?;
    let p = UniPoly::from_expr(&arg, var).ok()??;
    let mut dom_ge = Vec::new();
    if matches!(k, FuncKind::Asin | FuncKind::Acos) {
        dom_ge.push(UniPoly::one().checked_sub(&p.checked_mul(&p).ok()?).ok()?);
    }
    let (sign_poly, lin_surd) = if target.b().is_zero() {
        let d = p.checked_sub(&UniPoly::constant(target.a().clone())).ok()?;
        (Some(if rev { d.checked_neg().ok()? } else { d }), None)
    } else if p.degree() == Some(1) {
        (None, Some((p, target, rev)))
    } else {
        return None;
    };
    Some(TcbFactor {
        sign_poly,
        lin_surd,
        dom_ge,
        dom_gt: Vec::new(),
        in_denom,
        is_inv: true,
    })
}

fn tcb_log_shift_factor(expr: &Expr, var: &SymbolId, in_denom: bool) -> Option<TcbFactor> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut log_p, mut c_val) = (None, Rat::zero());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_val = c_val.checked_add(&exact_eval::constant_rational(t)?).ok()?;
            continue;
        }
        let (arg, base) = match t {
            Expr::Func(FuncKind::Log10, a) if a.len() == 1 => (&a[0], Rat::from_i64(10)),
            Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
                (&a[0], exact_eval::constant_rational(&a[1])?)
            }
            _ => return None,
        };
        if log_p.is_some() || !base.is_positive() || base.is_one() {
            return None;
        }
        log_p = Some((arg, base));
    }
    let (arg, base) = log_p?;
    let p = UniPoly::from_expr(arg, var).ok()??;
    let n = c_val.neg_val();
    let exp = i32::try_from(n.is_integer().then(|| n.numer().to_i64()).flatten()?).ok()?;
    let thresh = base.checked_pow(exp).ok()?;
    let mut diff = p.checked_sub(&UniPoly::constant(thresh)).ok()?;
    if base < Rat::one() {
        diff = diff.checked_neg().ok()?;
    }
    Some(TcbFactor {
        sign_poly: Some(diff),
        lin_surd: None,
        dom_ge: Vec::new(),
        dom_gt: vec![p],
        in_denom,
        is_inv: false,
    })
}

fn check_factored_chart(op: RelOp, factors: &[TcbFactor], intervals: Option<&[Interval]>) -> bool {
    if let Some(ivs) = intervals
        && ineq_verify::validate_intervals(ivs).is_none()
    {
        return false;
    }
    let Some(crit) = collect_factored_crits(factors, intervals) else {
        return false;
    };
    let Some(points) = interval_roots::sorted_critical(crit) else {
        return false;
    };
    let Some(samples) = interval_scan::cell_samples(&points) else {
        return false;
    };
    points.iter().chain(&samples).all(|pt| {
        let Some(ok) = eval_factors_at(op, factors, pt) else {
            return false;
        };
        let claimed = intervals.is_some_and(|ivs| interval_scan::point_in_intervals(ivs, pt));
        ok == claimed
    })
}

fn collect_factored_crits(
    factors: &[TcbFactor],
    intervals: Option<&[Interval]>,
) -> Option<Vec<QuadSurd>> {
    let mut crit = Vec::new();
    for f in factors {
        for p in f.sign_poly.iter().chain(&f.dom_ge).chain(&f.dom_gt) {
            if !p.is_zero() {
                let rs = interval_roots::roots_of(p)?;
                if sturm::real_root_count(p) != Ok(rs.len()) {
                    return None;
                }
                crit.extend(rs);
            }
        }
        if let Some((lin, val, _)) = &f.lin_surd {
            let (a, b) = (lin.coeff(1), lin.coeff(0));
            let r = val
                .checked_sub(&QuadSurd::from_rat(&b))
                .and_then(|d| d.checked_div(&QuadSurd::from_rat(&a)))
                .ok()?;
            crit.push(r);
        }
    }
    if let Some(ivs) = intervals {
        for iv in ivs {
            for ep in [iv.lower().endpoint(), iv.upper().endpoint()] {
                if let Endpoint::Finite(e) = ep {
                    crit.push(exact_eval::constant_expr_value(e)?);
                }
            }
        }
    }
    Some(crit)
}

fn eval_factors_at(op: RelOp, factors: &[TcbFactor], pt: &QuadSurd) -> Option<bool> {
    let mut total = Ordering::Greater;
    for f in factors {
        for p in &f.dom_ge {
            if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Less {
                return Some(false);
            }
        }
        for p in &f.dom_gt {
            if p.eval_surd(pt).ok()?.sign_real().ok()? != Ordering::Greater {
                return Some(false);
            }
        }
        let s = if let Some(p) = &f.sign_poly {
            p.eval_surd(pt).ok()?.sign_real().ok()?
        } else if let Some((lin, val, rev)) = &f.lin_surd {
            let o = lin.eval_surd(pt).ok()?.cmp_real(val).ok()?;
            if *rev { o.reverse() } else { o }
        } else {
            Ordering::Greater
        };
        if s == Ordering::Equal {
            if f.in_denom {
                return Some(false);
            }
            total = Ordering::Equal;
        } else if s == Ordering::Less && total != Ordering::Equal {
            total = total.reverse();
        }
    }
    Some(holds_ord(op, total))
}
