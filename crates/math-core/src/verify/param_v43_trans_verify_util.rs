//! Independent TCB algebraic, rational, square-root, and equivalence helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::{eval, exact_eval, interval_roots, sturm, trig_equiv};

pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(super) fn rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

pub(super) fn as_rat_tcb(expr: &Expr) -> Option<Rat> {
    exact_eval::constant_rational(expr)
}

pub(super) fn as_i64_tcb(expr: &Expr) -> Option<i64> {
    let r = as_rat_tcb(expr)?;
    r.is_integer().then(|| r.numer().to_i64())?
}

pub(super) fn rat_expr_tcb(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn diff_expr_tcb(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])])
}

pub(super) fn neg_expr_tcb(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

pub(super) fn pi_expr_tcb(q: &Rat) -> Expr {
    if q.is_zero() {
        return Expr::int(0);
    }
    if q.is_one() {
        return Expr::constant(MathConst::Pi);
    }
    Expr::mul(vec![rat_expr_tcb(q), Expr::constant(MathConst::Pi)])
}

pub(super) fn pi_multiple_rat_tcb(expr: &Expr) -> Option<Rat> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    if let Some(r) = as_rat_tcb(expr) {
        return r.is_zero().then(Rat::zero);
    }
    let sym = SymbolId::new("__v_pi");
    let rw = replace_pi_tcb(expr, &sym);
    let u = UniPoly::from_expr(&rw, &sym).ok()??;
    (u.degree() == Some(1) && u.coeff(0).is_zero()).then(|| u.coeff(1))
}

fn replace_pi_tcb(expr: &Expr, sym: &SymbolId) -> Expr {
    match expr {
        Expr::Const(MathConst::Pi) => Expr::Symbol(sym.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| replace_pi_tcb(c, sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| replace_pi_tcb(c, sym)).collect()),
        Expr::Pow(a, b) => Expr::pow(replace_pi_tcb(a, sym), replace_pi_tcb(b, sym)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|c| replace_pi_tcb(c, sym)).collect()),
        _ => expr.clone(),
    }
}

pub(super) fn trig_pi_rat_tcb(kind: FuncKind, q: &Rat) -> Option<QuadSurd> {
    let shift = match kind {
        FuncKind::Sin => q.clone(),
        FuncKind::Cos => Rat::new(Int::one(), Int::from_i64(2))
            .ok()?
            .checked_sub(q)
            .ok()?,
        _ => return None,
    };
    let scaled = shift.checked_mul(&Rat::from_i64(12)).ok()?;
    if !scaled.is_integer() {
        return None;
    }
    let m = scaled.numer().to_i64()?.rem_euclid(24);
    let (neg, t) = if m > 12 { (true, 24 - m) } else { (false, m) };
    let r = if t > 6 { 12 - t } else { t };
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let val = match r {
        0 => QuadSurd::from_rat(&Rat::zero()),
        2 => QuadSurd::from_rat(&half),
        3 => QuadSurd::new(Rat::zero(), half, Int::from_i64(2)).ok()?,
        4 => QuadSurd::new(Rat::zero(), half, Int::from_i64(3)).ok()?,
        6 => QuadSurd::from_rat(&Rat::one()),
        _ => return None,
    };
    if neg {
        val.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()
    } else {
        Some(val)
    }
}

pub(super) fn tan_cot_pi_rat_tcb(is_tan: bool, q: &Rat) -> Option<QuadSurd> {
    let s = trig_pi_rat_tcb(FuncKind::Sin, q)?;
    let c = trig_pi_rat_tcb(FuncKind::Cos, q)?;
    if is_tan {
        (!c.is_zero()).then(|| s.checked_div(&c).ok()).flatten()
    } else {
        (!s.is_zero()).then(|| c.checked_div(&s).ok()).flatten()
    }
}

/// Independently extracts all real roots of `poly` and certifies completeness with Sturm.
pub(super) fn certified_roots_tcb(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let deg = poly.degree()?;
    if deg == 0 {
        return Some(Vec::new());
    }
    let expected = sturm::real_root_count(poly).ok()?;
    let roots = interval_roots::roots_of(poly)?;
    let sorted = interval_roots::sorted_critical(roots)?;
    (sorted.len() == expected).then_some(sorted)
}

pub(super) fn exact_rat_log_tcb(arg: &Rat, base: &Rat) -> Option<Rat> {
    if !arg.is_positive() || !base.is_positive() || base.is_one() {
        return None;
    }
    if arg.is_one() {
        return Some(Rat::zero());
    }
    for k in -8_i32..=8 {
        if base.checked_pow(k).ok().as_ref() == Some(arg) {
            return Some(Rat::from_i64(i64::from(k)));
        }
    }
    if let Ok(sq) = arg.checked_mul(arg) {
        for k in [-7_i32, -5, -3, -1, 1, 3, 5, 7] {
            if base.checked_pow(k).ok().as_ref() == Some(&sq) {
                return Rat::new(Int::from_i64(i64::from(k)), Int::from_i64(2)).ok();
            }
        }
    }
    None
}

pub(super) fn mp_to_uni_tcb(mp: &MultiPoly, param: &SymbolId) -> Option<UniPoly> {
    UniPoly::from_expr(&mp.to_expr(), param).ok()?
}

pub(super) fn mp_const_rat_tcb(mp: &MultiPoly) -> Option<Rat> {
    if mp.is_zero() {
        Some(Rat::zero())
    } else {
        mp.as_constant().cloned()
    }
}

pub(super) fn mp_to_const_uni_tcb(mp: &MultiPoly) -> Option<UniPoly> {
    if mp.is_zero() {
        Some(UniPoly::zero())
    } else {
        Some(UniPoly::constant(mp.as_constant()?.clone()))
    }
}

/// Reduces `num / den` by `gcd(num, den)` and constant denominators using pure `UniPoly` algebra.
pub(super) fn poly_ratio_tcb(num: &UniPoly, den: &UniPoly, param: &SymbolId) -> Option<Expr> {
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some(Expr::int(0));
    }
    let g = num.checked_gcd(den).ok()?;
    let (n2, _) = num.checked_div_rem(&g).ok()?;
    let (d2, _) = den.checked_div_rem(&g).ok()?;
    let (nf, df) = if d2.leading_coeff().is_some_and(Rat::is_negative) {
        (n2.checked_neg().ok()?, d2.checked_neg().ok()?)
    } else {
        (n2, d2)
    };
    if df.degree() == Some(0) {
        let inv = df.coeff(0).checked_recip().ok()?;
        return Some(nf.checked_scale(&inv).ok()?.to_expr(param));
    }
    Some(Expr::mul(vec![
        nf.to_expr(param),
        Expr::pow(df.to_expr(param), Expr::int(-1)),
    ]))
}

/// Checks if `poly` is a perfect square `q^2` in `Q[param]`, returning exact `q`.
pub(super) fn exact_sqrt_poly_tcb(poly: &UniPoly) -> Option<UniPoly> {
    if poly.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = poly.degree()?;
    if deg % 2 != 0 {
        return None;
    }
    let lr = poly.leading_coeff()?.checked_exact_sqrt().ok()??;
    if deg == 0 {
        return Some(UniPoly::constant(lr));
    }
    let half = deg / 2;
    let two_l = lr.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lr;
    for k in (0..half).rev() {
        let mut s = Rat::zero();
        for j in (k + 1)..=half {
            let o = k + half - j;
            if o < half && o > k {
                s = s.checked_add(&q[j].checked_mul(&q[o]).ok()?).ok()?;
            }
        }
        q[k] = poly
            .coeff(k + half)
            .checked_sub(&s)
            .ok()?
            .checked_div(&two_l)
            .ok()?;
    }
    let cand = UniPoly::from_coeffs(q).ok()?;
    (cand.checked_mul(&cand).ok()? == *poly).then_some(cand)
}

/// Independently checks symbolic equivalence between two expressions (algebraic, rational,
/// trigonometric, logarithmic, or exponential).
pub(super) fn expr_equiv_tcb(a: &Expr, b: &Expr) -> bool {
    expr_equiv_depth(a, b, 0)
}

fn expr_equiv_depth(a: &Expr, b: &Expr, depth: usize) -> bool {
    if depth > 24 {
        return a == b;
    }
    if a == b
        || eval::equivalent(a, b)
        || trig_equiv::equivalent(a, b)
        || super::super::trans_const_eq_holds(a, b)
        || rational_equiv_tcb(a, b)
    {
        return true;
    }
    let next = depth + 1;
    match (a, b) {
        (Expr::Func(k1, x1), Expr::Func(k2, x2)) if k1 == k2 && x1.len() == x2.len() => {
            x1.iter().zip(x2).all(|(u, v)| expr_equiv_depth(u, v, next))
        }
        (Expr::Pow(b1, e1), Expr::Pow(b2, e2)) => {
            expr_equiv_depth(b1, b2, next) && expr_equiv_depth(e1, e2, next)
        }
        (Expr::Add(xs), Expr::Add(ys)) if xs.len() == 2 && ys.len() == 2 => {
            (expr_equiv_depth(&xs[0], &ys[0], next) && expr_equiv_depth(&xs[1], &ys[1], next))
                || (expr_equiv_depth(&xs[0], &ys[1], next)
                    && expr_equiv_depth(&xs[1], &ys[0], next))
        }
        (Expr::Mul(xs), Expr::Mul(ys)) if xs.len() == 2 && ys.len() == 2 => {
            (expr_equiv_depth(&xs[0], &ys[0], next) && expr_equiv_depth(&xs[1], &ys[1], next))
                || (expr_equiv_depth(&xs[0], &ys[1], next)
                    && expr_equiv_depth(&xs[1], &ys[0], next))
        }
        _ => false,
    }
}

fn rational_equiv_tcb(a: &Expr, b: &Expr) -> bool {
    let Ok(Some((n1, d1))) = extract_multivar_rational(a) else {
        return false;
    };
    let Ok(Some((n2, d2))) = extract_multivar_rational(b) else {
        return false;
    };
    if d1.is_zero() || d2.is_zero() {
        return false;
    }
    let Ok(lhs) = n1.checked_mul(&d2) else {
        return false;
    };
    let Ok(rhs) = n2.checked_mul(&d1) else {
        return false;
    };
    lhs == rhs
}
