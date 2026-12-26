//! TCB exact quadratic-surd, certified root, and differentiated antiderivative helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::numeric_eval::rat_expr;
use super::super::{diff, domain_check, eval, interval_roots, sturm, trig_equiv};

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Add(items) => {
            let mut acc = Rat::zero();
            for item in items {
                acc = acc.checked_add(&const_rat(item)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = Rat::one();
            for item in items {
                acc = acc.checked_mul(&const_rat(item)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let b = const_rat(base)?;
            let e = const_rat(exp)?;
            if !e.is_integer() {
                return None;
            }
            let n = e.numer().to_i64()?;
            if n == 0 {
                return (!b.is_zero()).then_some(Rat::one());
            }
            let p = i32::try_from(n).ok()?;
            b.checked_pow(p).ok()
        }
        _ => None,
    }
}

pub(super) fn neg_expr(e: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e.clone()])
}

pub(super) fn diff_expr(a: &Expr, b: &Expr) -> Expr {
    Expr::add(vec![a.clone(), neg_expr(b)])
}

/// Returns complete real roots of `poly`, independently certified via Sturm count.
pub(super) fn certified_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let roots = interval_roots::sorted_critical(interval_roots::roots_of(poly)?)?;
    let expected = sturm::real_root_count(poly).ok()?;
    if roots.len() != expected {
        return None;
    }
    for r in &roots {
        if !eval_poly_surd(poly, r)?.is_zero() {
            return None;
        }
    }
    Some(roots)
}

pub(super) fn eval_poly_surd(poly: &UniPoly, x: &QuadSurd) -> Option<QuadSurd> {
    let Some(deg) = poly.degree() else {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    };
    let mut acc = QuadSurd::from_rat(&poly.coeff(deg));
    for k in (0..deg).rev() {
        let c = QuadSurd::from_rat(&poly.coeff(k));
        acc = acc.checked_mul(x).ok()?.checked_add(&c).ok()?;
    }
    Some(acc)
}

pub(super) fn rational_between(lo: &QuadSurd, hi: &QuadSurd) -> Option<Rat> {
    if lo.cmp_real(hi).ok()? != Ordering::Less {
        return None;
    }
    let mid = interval_roots::between(lo, hi)?;
    if mid.b().is_zero() {
        return Some(mid.a().clone());
    }
    let mut a = Rat::from_int(floor_surd(lo)?);
    let mut b = Rat::from_int(floor_surd(hi)?.checked_add(&Int::one()).ok()?);
    let two = Rat::from_i64(2);
    for _ in 0..80 {
        let m = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let ms = QuadSurd::from_rat(&m);
        match (ms.cmp_real(lo).ok()?, ms.cmp_real(hi).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(m),
            (Ordering::Less | Ordering::Equal, _) => a = m,
            (_, Ordering::Greater | Ordering::Equal) => b = m,
        }
    }
    None
}

pub(super) fn floor_surd(v: &QuadSurd) -> Option<Int> {
    let q = v.a().numer().checked_div_euclid(&v.a().denom()).ok()?;
    let b_ceil = v
        .b()
        .numer()
        .abs()
        .checked_div_euclid(&v.b().denom())
        .ok()?
        .checked_add(&Int::one())
        .ok()?;
    let d_ceil = isqrt_floor(v.d())?.checked_add(&Int::one()).ok()?;
    let rad = b_ceil
        .checked_mul(&d_ceil)
        .ok()?
        .checked_add(&Int::from_i64(2))
        .ok()?;
    let mut lo = q.checked_sub(&rad).ok()?;
    let mut hi = q.checked_add(&rad).ok()?;
    let one = Int::one();
    let two = Int::from_i64(2);
    while lo.checked_add(&one).ok()? <= hi {
        let mid = lo
            .checked_add(&hi)
            .ok()?
            .checked_add(&one)
            .ok()?
            .checked_div_euclid(&two)
            .ok()?;
        let ms = QuadSurd::from_rat(&Rat::from_int(mid.clone()));
        if v.cmp_real(&ms).ok()? != Ordering::Less {
            lo = mid;
        } else {
            hi = mid.checked_sub(&one).ok()?;
        }
    }
    Some(lo)
}

fn isqrt_floor(n: &Int) -> Option<Int> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() {
        return Some(Int::zero());
    }
    let mut hi = Int::one();
    let two = Int::from_i64(2);
    for _ in 0..(n.bit_len() / 2 + 1) {
        hi = hi.checked_mul(&two).ok()?;
    }
    let mut lo = Int::zero();
    let one = Int::one();
    while lo.checked_add(&one).ok()? < hi {
        let mid = lo.checked_add(&hi).ok()?.checked_div_euclid(&two).ok()?;
        if mid.checked_mul(&mid).ok()? <= *n {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

/// Evaluates `int_lo^hi poly(x) dx` and independently verifies `dP/dx == poly(x)`.
pub(super) fn poly_integral_verified(poly: &UniPoly, lo: &QuadSurd, hi: &QuadSurd) -> Option<Expr> {
    let Some(deg) = poly.degree() else {
        return Some(Expr::int(0));
    };
    let mut coeffs = vec![Rat::zero(); deg + 2];
    for k in 0..=deg {
        let denom = Rat::from_i64(i64::try_from(k + 1).ok()?);
        coeffs[k + 1] = poly.coeff(k).checked_div(&denom).ok()?;
    }
    let prim = UniPoly::from_coeffs(coeffs).ok()?;
    let x = SymbolId::new("x");
    let deriv = diff::differentiate(&prim.to_expr(&x), &x).ok()?;
    if !eval::eval_diff_is_zero(&deriv, &poly.to_expr(&x)) {
        return None;
    }
    let val = eval_poly_surd(&prim, hi)?
        .checked_sub(&eval_poly_surd(&prim, lo)?)
        .ok()?;
    Some(val.to_expr())
}

/// Evaluates `int_lo^hi sqrt(a*x + b) dx` after verifying its antiderivative via `verify::diff`.
pub(super) fn sqrt_linear_integral_verified(
    a: &Rat,
    b: &Rat,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    if a.is_zero() {
        return None;
    }
    let factor = Rat::new(Int::from_i64(2), Int::from_i64(3))
        .ok()?
        .checked_div(a)
        .ok()?;
    verify_sqrt_linear_primitive(a, b, &factor)?;
    let eval_at = |pt: &QuadSurd| -> Option<QuadSurd> {
        let u = QuadSurd::from_rat(a)
            .checked_mul(pt)
            .ok()?
            .checked_add(&QuadSurd::from_rat(b))
            .ok()?;
        if !u.b().is_zero() || u.a().is_negative() {
            return None;
        }
        let su = QuadSurd::from_sqrt_rat(u.a()).ok()?;
        u.checked_mul(&su)
            .ok()?
            .checked_mul(&QuadSurd::from_rat(&factor))
            .ok()
    };
    Some(eval_at(hi)?.checked_sub(&eval_at(lo)?).ok()?.to_expr())
}

fn verify_sqrt_linear_primitive(a: &Rat, b: &Rat, factor: &Rat) -> Option<()> {
    let x = SymbolId::new("x");
    let inner = Expr::add(vec![
        Expr::mul(vec![rat_expr(a), Expr::Symbol(x.clone())]),
        rat_expr(b),
    ]);
    let prim = Expr::mul(vec![
        rat_expr(factor),
        Expr::pow(
            inner.clone(),
            rat_expr(&Rat::new(Int::from_i64(3), Int::from_i64(2)).ok()?),
        ),
    ]);
    let deriv = diff::differentiate(&prim, &x).ok()?;
    let integrand = Expr::func(FuncKind::Sqrt, vec![inner]);
    let t = SymbolId::new("t");
    let param = Expr::mul(vec![
        rat_expr(&a.checked_recip().ok()?),
        Expr::add(vec![
            Expr::pow(Expr::Symbol(t), Expr::int(2)),
            Expr::int(1),
            rat_expr(&b.neg_val()),
        ]),
    ]);
    let d_sub = domain_check::substitute_expr(&deriv, &x, &param);
    let f_sub = domain_check::substitute_expr(&integrand, &x, &param);
    (trig_equiv::equivalent(&deriv, &integrand) || eval::eval_diff_is_zero(&d_sub, &f_sub))
        .then_some(())
}

/// Evaluates `int_lo^hi sqrt(r2 - (x - cx)^2) dx` after verifying its antiderivative via `verify::diff`.
pub(super) fn semicircle_integral_verified(
    r2: &Rat,
    cx: &Rat,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    if !r2.is_positive() {
        return None;
    }
    verify_semicircle_primitive(r2, cx)?;
    let r = QuadSurd::from_sqrt_rat(r2).ok()?;
    let c = QuadSurd::from_rat(cx);
    let hi_val = semicircle_antideriv(r2, &r, &hi.checked_sub(&c).ok()?)?;
    let lo_val = semicircle_antideriv(r2, &r, &lo.checked_sub(&c).ok()?)?;
    Some(diff_expr(&hi_val, &lo_val))
}

fn verify_semicircle_primitive(r2: &Rat, cx: &Rat) -> Option<()> {
    let x = SymbolId::new("x");
    let shifted = diff_expr(&Expr::Symbol(x.clone()), &rat_expr(cx));
    let rad = diff_expr(&rat_expr(r2), &Expr::pow(shifted.clone(), Expr::int(2)));
    let half = rat_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let r_expr = Expr::func(FuncKind::Sqrt, vec![rat_expr(r2)]);
    let prim = Expr::add(vec![
        Expr::mul(vec![
            half.clone(),
            shifted.clone(),
            Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
        ]),
        Expr::mul(vec![
            half,
            rat_expr(r2),
            Expr::func(
                FuncKind::Asin,
                vec![Expr::mul(vec![
                    shifted,
                    Expr::pow(r_expr.clone(), Expr::int(-1)),
                ])],
            ),
        ]),
    ]);
    let deriv = diff::differentiate(&prim, &x).ok()?;
    let integrand = Expr::func(FuncKind::Sqrt, vec![rad]);
    let t = SymbolId::new("t");
    let param = Expr::add(vec![
        rat_expr(cx),
        Expr::mul(vec![
            r_expr,
            Expr::Symbol(t.clone()),
            Expr::pow(
                Expr::add(vec![Expr::pow(Expr::Symbol(t), Expr::int(2)), Expr::int(2)]),
                Expr::int(-1),
            ),
        ]),
    ]);
    let d_sub = domain_check::substitute_expr(&deriv, &x, &param);
    let f_sub = domain_check::substitute_expr(&integrand, &x, &param);
    (trig_equiv::equivalent(&deriv, &integrand) || eval::eval_diff_is_zero(&d_sub, &f_sub))
        .then_some(())
}

fn semicircle_antideriv(r2: &Rat, r: &QuadSurd, t: &QuadSurd) -> Option<Expr> {
    let rem = QuadSurd::from_rat(r2)
        .checked_sub(&t.checked_mul(t).ok()?)
        .ok()?;
    if !rem.b().is_zero() || rem.a().is_negative() {
        return None;
    }
    let root = QuadSurd::from_sqrt_rat(rem.a()).ok()?;
    let half = QuadSurd::from_rat(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let alg = t.checked_mul(&root).ok()?.checked_mul(&half).ok()?;
    let ratio = t.checked_div(r).ok()?;
    let angle = asin_exact(&ratio)?;
    let r2_half = r2.checked_div(&Rat::from_i64(2)).ok()?;
    Some(Expr::add(vec![
        alg.to_expr(),
        Expr::mul(vec![rat_expr(&r2_half), angle]),
    ]))
}

pub(super) fn asin_exact(ratio: &QuadSurd) -> Option<Expr> {
    let neg = ratio.sign_real().ok()? == Ordering::Less;
    let abs_r = if neg {
        QuadSurd::from_rat(&Rat::zero()).checked_sub(ratio).ok()?
    } else {
        ratio.clone()
    };
    let sq = abs_r.checked_mul(&abs_r).ok()?;
    if !sq.b().is_zero() {
        return None;
    }
    let pi = Expr::Const(MathConst::Pi);
    let val = if sq.a().is_zero() {
        Expr::int(0)
    } else if *sq.a() == Rat::new(Int::one(), Int::from_i64(4)).ok()? {
        Expr::mul(vec![
            rat_expr(&Rat::new(Int::one(), Int::from_i64(6)).ok()?),
            pi,
        ])
    } else if *sq.a() == Rat::new(Int::one(), Int::from_i64(2)).ok()? {
        Expr::mul(vec![
            rat_expr(&Rat::new(Int::one(), Int::from_i64(4)).ok()?),
            pi,
        ])
    } else if *sq.a() == Rat::new(Int::from_i64(3), Int::from_i64(4)).ok()? {
        Expr::mul(vec![
            rat_expr(&Rat::new(Int::one(), Int::from_i64(3)).ok()?),
            pi,
        ])
    } else if *sq.a() == Rat::one() {
        Expr::mul(vec![
            rat_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?),
            pi,
        ])
    } else {
        return None;
    };
    Some(if neg { neg_expr(&val) } else { val })
}

pub(super) fn circular_segment_area_verified(r2: &Rat, d: &QuadSurd) -> Option<Expr> {
    let r = QuadSurd::from_sqrt_rat(r2).ok()?;
    if d.cmp_real(&r).ok()? == Ordering::Greater {
        return None;
    }
    let neg_r = QuadSurd::from_rat(&Rat::zero()).checked_sub(&r).ok()?;
    if d.cmp_real(&neg_r).ok()? == Ordering::Less {
        return None;
    }
    let half_seg = semicircle_integral_verified(r2, &Rat::zero(), d, &r)?;
    Some(Expr::mul(vec![Expr::int(2), half_seg]))
}
