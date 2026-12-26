//! Independent TCB verifier for structured multivariable radical sums:
//! Minkowski log-trig radical sums and zero-product 3-radical sums.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{domain_check, eval, exact_eval};
use super::multivar_cert::poly_lin_coeff;
use super::parse::{MultivarOpt, flip_rel};
use super::parse_mv::{eval_closed_matches, rat_to_expr};
use super::sturm_cert::rational_bound_surd_on;

/// Dispatches Minkowski log-trig and zero-product 3-radical certificates.
pub(super) fn verify_multivar_rad(mv: &MultivarOpt, val: &Expr) -> bool {
    verify_minkowski_log_trig(mv, val) || verify_zero_prod_radicals(mv, val)
}

/// Proves 3-term log-trig Minkowski radical sum `sqrt((u+a1)^2+b1^2) + sqrt((v+a2)^2+b2^2) + sqrt((v-u+a3)^2+b3^2)`.
fn verify_minkowski_log_trig(mv: &MultivarOpt, val: &Expr) -> bool {
    if !mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() || !mv.ineqs.is_empty() {
        return false;
    }
    let Expr::Add(xs) = &mv.obj else {
        return false;
    };
    let [
        Expr::Func(FuncKind::Sqrt, r1),
        Expr::Func(FuncKind::Sqrt, r2),
        Expr::Func(FuncKind::Sqrt, r3),
    ] = xs.as_slice()
    else {
        return false;
    };
    let ([e1], [e2], [e3]) = (r1.as_slice(), r2.as_slice(), r3.as_slice()) else {
        return false;
    };
    let (Some((a1, b1)), Some((a2, b2)), Some((a3, b3))) = (
        extract_log_trig_square(e1, FuncKind::Cos),
        extract_log_trig_square(e2, FuncKind::Sin),
        extract_log_trig_square(e3, FuncKind::Tan),
    ) else {
        return false;
    };
    let Ok(sx) = a1.checked_sub(&a2).and_then(|t| t.checked_add(&a3)) else {
        return false;
    };
    let Ok(sy) = b1.checked_add(&b2).and_then(|t| t.checked_add(&b3)) else {
        return false;
    };
    let Ok(sq) = sx
        .checked_mul(&sx)
        .and_then(|t| t.checked_add(&sy.checked_mul(&sy)?))
    else {
        return false;
    };
    eval_closed_matches(val, &Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&sq)]))
}

fn extract_log_trig_square(expr: &Expr, kind: FuncKind) -> Option<(Rat, Rat)> {
    let mut terms = Vec::new();
    collect_add_refs(expr, &mut terms);
    let (mut c0, mut c1, mut c2) = (Rat::zero(), Rat::zero(), Rat::zero());
    for t in terms {
        if let Some(r) = exact_eval::constant_rational(t) {
            c0 = c0.checked_add(&r).ok()?;
        } else if let Some(k) = is_log_of_trig_pow(t, kind, 1) {
            c1 = c1.checked_add(&k).ok()?;
        } else if is_sq_log_of_trig(t, kind) {
            c2 = c2.checked_add(&Rat::one()).ok()?;
        } else {
            return None;
        }
    }
    if c2 != Rat::one() {
        return None;
    }
    let a = c1.checked_div(&Rat::from_i64(2)).ok()?;
    let b_sq = c0.checked_sub(&a.checked_mul(&a).ok()?).ok()?;
    let b = b_sq.checked_exact_sqrt().ok()??;
    b.is_positive().then_some((a, b))
}

fn is_sq_log_of_trig(expr: &Expr, kind: FuncKind) -> bool {
    let Expr::Pow(base, exp) = expr else {
        return false;
    };
    exact_eval::as_int(exp).and_then(|i| i.to_i64()) == Some(2)
        && matches!(base.as_ref(), Expr::Func(FuncKind::Log, args) if args.len() == 2
            && matches!(&args[0], Expr::Func(k, u) if *k == kind && u.len() == 1))
}

fn is_log_of_trig_pow(expr: &Expr, kind: FuncKind, mult: i64) -> Option<Rat> {
    if let Expr::Mul(xs) = expr
        && xs.len() == 2
        && let Some(r) = exact_eval::constant_rational(&xs[0])
    {
        return r.checked_mul(&is_log_of_trig_pow(&xs[1], kind, mult)?).ok();
    }
    let Expr::Func(FuncKind::Log, args) = expr else {
        return None;
    };
    let [arg, _base] = args.as_slice() else {
        return None;
    };
    match arg {
        Expr::Pow(inner, exp) if matches!(inner.as_ref(), Expr::Func(k, u) if *k == kind && u.len() == 1) => {
            exact_eval::constant_rational(exp)?
                .checked_mul(&Rat::from_i64(mult))
                .ok()
        }
        Expr::Func(k, u) if *k == kind && u.len() == 1 => Some(Rat::from_i64(mult)),
        _ => None,
    }
}

/// Proves 3-radical sum `sqrt(R1) + sqrt(R2) + sqrt(R3)` whose product `R1*R2*R3 == -(A*B*C)^2 <= 0`.
fn verify_zero_prod_radicals(mv: &MultivarOpt, val: &Expr) -> bool {
    if mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() {
        return false;
    }
    let Expr::Add(xs) = &mv.obj else {
        return false;
    };
    let [
        Expr::Func(FuncKind::Sqrt, a1),
        Expr::Func(FuncKind::Sqrt, a2),
        Expr::Func(FuncKind::Sqrt, a3),
    ] = xs.as_slice()
    else {
        return false;
    };
    let ([r1], [r2], [r3]) = (a1.as_slice(), a2.as_slice(), a3.as_slice()) else {
        return false;
    };
    let Some(box_b) = extract_box_bounds(mv) else {
        return false;
    };
    let Some(v_sq) = exact_eval::constant_expr_value(&Expr::pow(val.clone(), Expr::int(2))) else {
        return false;
    };
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let prod = Expr::mul(vec![r1.clone(), r2.clone(), r3.clone()]);
    let Some(lines) = zero_prod_lines(&prod, [r1, r2, r3], x, y, box_b) else {
        return false;
    };
    lines.iter().all(|(elim, repl, free_v, f_lo, f_hi)| {
        let reduced = domain_check::substitute_expr(&mv.obj, elim, repl);
        let Some(rad) = single_remaining_sqrt(&reduced) else {
            return false;
        };
        let Ok(Some(q)) = UniPoly::from_expr(&rad, free_v) else {
            return false;
        };
        rational_bound_surd_on(&q, &UniPoly::one(), &v_sq, false, Some(f_lo), Some(f_hi))
    })
}

type BoxLineBranch = (SymbolId, Expr, SymbolId, Rat, Rat);

fn zero_prod_lines(
    prod: &Expr,
    rads: [&Expr; 3],
    x: &SymbolId,
    y: &SymbolId,
    box_b: (Rat, Rat, Rat, Rat),
) -> Option<Vec<BoxLineBranch>> {
    let fs = extract_three_neg_sq_factors(prod, rads)?;
    let mut out = Vec::new();
    for f in fs {
        if let Some(branch) = linear_factor_box_branch(&f, x, y, &box_b)? {
            out.push(branch);
        }
    }
    (!out.is_empty()).then_some(out)
}

fn extract_three_neg_sq_factors(prod: &Expr, rads: [&Expr; 3]) -> Option<Vec<Expr>> {
    let mut fs = Vec::new();
    for r in rads {
        let Expr::Mul(ms) = r else {
            return None;
        };
        for m in ms {
            let neg_m = Expr::mul(vec![Expr::int(-1), m.clone()]);
            if !fs
                .iter()
                .any(|p: &Expr| eval::eval_diff_is_zero(p, m) || eval::eval_diff_is_zero(p, &neg_m))
            {
                fs.push(m.clone());
            }
        }
    }
    if fs.len() != 3 {
        return None;
    }
    let neg_sq = Expr::mul(vec![
        Expr::int(-1),
        Expr::pow(Expr::mul(fs.clone()), Expr::int(2)),
    ]);
    eval::eval_diff_is_zero(prod, &neg_sq).then_some(fs)
}

type LineBranch = (SymbolId, Expr, SymbolId, Rat, Rat);

fn linear_factor_box_branch(
    f: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    (x_lo, x_hi, y_lo, y_hi): &(Rat, Rat, Rat, Rat),
) -> Option<Option<LineBranch>> {
    let p = MultiPoly::from_expr(f).ok()??;
    if !p.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
        return None;
    }
    let (a, b) = (poly_lin_coeff(&p, x), poly_lin_coeff(&p, y));
    let c = p
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    if b.is_zero() && !a.is_zero() {
        let x0 = c.neg_val().checked_div(&a).ok()?;
        return Some((x0 >= *x_lo && x0 <= *x_hi).then(|| {
            (
                x.clone(),
                rat_to_expr(&x0),
                y.clone(),
                y_lo.clone(),
                y_hi.clone(),
            )
        }));
    }
    if a.is_zero() && !b.is_zero() {
        let y0 = c.neg_val().checked_div(&b).ok()?;
        return Some((y0 >= *y_lo && y0 <= *y_hi).then(|| {
            (
                y.clone(),
                rat_to_expr(&y0),
                x.clone(),
                x_lo.clone(),
                x_hi.clone(),
            )
        }));
    }
    if a.is_zero() || b.is_zero() {
        return None;
    }
    oblique_box_branch(&a, &b, &c, x, y, (x_lo, x_hi, y_lo, y_hi))
}

fn oblique_box_branch(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    x: &SymbolId,
    y: &SymbolId,
    (x_lo, x_hi, y_lo, y_hi): (&Rat, &Rat, &Rat, &Rat),
) -> Option<Option<LineBranch>> {
    let (slope, icpt) = (
        a.neg_val().checked_div(b).ok()?,
        c.neg_val().checked_div(b).ok()?,
    );
    let repl = Expr::add(vec![
        Expr::mul(vec![rat_to_expr(&slope), Expr::Symbol(x.clone())]),
        rat_to_expr(&icpt),
    ]);
    let t1 = y_lo.checked_sub(&icpt).ok()?.checked_div(&slope).ok()?;
    let t2 = y_hi.checked_sub(&icpt).ok()?.checked_div(&slope).ok()?;
    let lo_x = x_lo.clone().max(t1.clone().min(t2.clone()));
    let hi_x = x_hi.clone().min(t1.max(t2));
    Some((lo_x < hi_x).then(|| (y.clone(), repl, x.clone(), lo_x, hi_x)))
}

fn single_remaining_sqrt(expr: &Expr) -> Option<Expr> {
    let Expr::Add(xs) = expr else {
        return None;
    };
    let mut found = None;
    for x in xs {
        let Expr::Func(FuncKind::Sqrt, a) = x else {
            return None;
        };
        let [rad] = a.as_slice() else {
            return None;
        };
        if eval::eval_diff_is_zero(rad, &Expr::int(0)) {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some(rad.clone());
    }
    found
}

fn extract_box_bounds(mv: &MultivarOpt) -> Option<(Rat, Rat, Rat, Rat)> {
    if mv.vars.len() != 2 {
        return None;
    }
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let (mut xl, mut xh, mut yl, mut yh) = (None, None, None, None);
    for r in &mv.ineqs {
        let Expr::Rel(op, l, rhs) = r else {
            return None;
        };
        let (v, val, eff) = match (l.as_ref(), rhs.as_ref()) {
            (Expr::Symbol(s), c) => (s, exact_eval::constant_rational(c)?, *op),
            (c, Expr::Symbol(s)) => (s, exact_eval::constant_rational(c)?, flip_rel(*op)),
            _ => return None,
        };
        let (lo, hi) = if v == x {
            (&mut xl, &mut xh)
        } else if v == y {
            (&mut yl, &mut yh)
        } else {
            return None;
        };
        match eff {
            RelOp::Ge => *lo = Some(val),
            RelOp::Le => *hi = Some(val),
            _ => return None,
        }
    }
    let (xl, xh, yl, yh) = (xl?, xh?, yl?, yh?);
    (xl < xh && yl < yh).then_some((xl, xh, yl, yh))
}

fn collect_add_refs<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                collect_add_refs(x, out);
            }
        }
        other => out.push(other),
    }
}
