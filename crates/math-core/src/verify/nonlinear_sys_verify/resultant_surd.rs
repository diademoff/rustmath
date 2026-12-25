//! `QuadSurd` univariate polynomial arithmetic and exact real root solver for
//! `verify::nonlinear_sys_verify::resultant`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::exact_eval;

pub(super) fn surd_coeffs(e: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let mp = MultiPoly::from_expr(e).ok()?;
    if let Some(poly) = mp {
        let d = usize::try_from(poly.degree_in(var)).ok()?;
        let map = poly.coeffs_in(var);
        let mut out = Vec::with_capacity(d + 1);
        for i in 0..=d {
            let c = map
                .get(&(i as u32))
                .and_then(MultiPoly::as_constant)
                .cloned()
                .unwrap_or_else(Rat::zero);
            out.push(QuadSurd::from_rat(&c));
        }
        return Some(trim_surd(out));
    }
    eval_surd_poly(e, var).map(trim_surd)
}

fn eval_surd_poly(e: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    if !e.free_symbols().contains(var) {
        return Some(vec![exact_eval::constant_expr_value(e)?]);
    }
    match e {
        Expr::Symbol(s) if s == var => Some(vec![
            QuadSurd::from_rat(&Rat::zero()),
            QuadSurd::from_rat(&Rat::one()),
        ]),
        Expr::Add(xs) => {
            let mut acc = Vec::new();
            for x in xs {
                acc = surd_add(&acc, &eval_surd_poly(x, var)?)?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = vec![QuadSurd::from_rat(&Rat::one())];
            for x in xs {
                acc = surd_mul(&acc, &eval_surd_poly(x, var)?)?;
            }
            Some(acc)
        }
        Expr::Pow(b, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let ki = usize::try_from(k.to_i64()?).ok()?;
            if ki > 6 {
                return None;
            }
            let base = eval_surd_poly(b, var)?;
            let mut acc = vec![QuadSurd::from_rat(&Rat::one())];
            for _ in 0..ki {
                acc = surd_mul(&acc, &base)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn trim_surd(mut v: Vec<QuadSurd>) -> Vec<QuadSurd> {
    while v.last().is_some_and(QuadSurd::is_zero) {
        v.pop();
    }
    v
}

fn surd_add(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_add(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(trim_surd(out))
}

fn surd_mul(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = vec![z; a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        for (j, bj) in b.iter().enumerate() {
            let p = ai.checked_mul(bj).ok()?;
            out[i + j] = out[i + j].checked_add(&p).ok()?;
        }
    }
    Some(trim_surd(out))
}

fn surd_rem(mut a: Vec<QuadSurd>, b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let b = trim_surd(b.to_vec());
    let bd = b.len().checked_sub(1)?;
    let blc = b.last()?;
    for _ in 0..16 {
        if a.len() < b.len() {
            return Some(a);
        }
        let shift = a.len() - b.len();
        let factor = a.last()?.checked_div(blc).ok()?;
        for i in 0..=bd {
            let sub = factor.checked_mul(&b[i]).ok()?;
            a[shift + i] = a[shift + i].checked_sub(&sub).ok()?;
        }
        a = trim_surd(a);
    }
    None
}

pub(super) fn surd_poly_gcd(mut a: Vec<QuadSurd>, mut b: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for _ in 0..16 {
        if b.is_empty() {
            return (!a.is_empty()).then_some(a);
        }
        let r = surd_rem(a, &b)?;
        a = b;
        b = r;
    }
    None
}

pub(super) fn surd_poly_real_roots(p: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let deg = p.len().checked_sub(1)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    match deg {
        0 => Some(Vec::new()),
        1 => Some(vec![zero.checked_sub(&p[0]).ok()?.checked_div(&p[1]).ok()?]),
        2 => quad_surd_roots(&p[2], &p[1], &p[0]),
        3 | 4 => rat_deflate_real_roots(p),
        _ => None,
    }
}

fn rat_deflate_real_roots(p: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if p.iter().any(|c| !c.b().is_zero()) {
        return None;
    }
    let coeffs: Vec<Rat> = p.iter().map(|c| c.a().clone()).collect();
    let up = UniPoly::from_coeffs(coeffs).ok()?;
    let mut rem = up.clone();
    let mut out = Vec::new();
    for (r, _) in super::trans_combo::small_rational_roots(&up)? {
        while rem.degree().is_some_and(|d| d > 0) && rem.eval_rat(&r).ok()?.is_zero() {
            let lin = UniPoly::from_coeffs(vec![r.neg_val(), Rat::one()]).ok()?;
            rem = rem.checked_div_rem(&lin).ok()?.0;
        }
        out.push(QuadSurd::from_rat(&r));
    }
    match rem.degree() {
        None | Some(0) => Some(out),
        Some(1) => {
            let r = rem.coeff(0).neg_val().checked_div(&rem.coeff(1)).ok()?;
            out.push(QuadSurd::from_rat(&r));
            Some(out)
        }
        Some(2) => {
            let (a, b, c) = (
                QuadSurd::from_rat(&rem.coeff(2)),
                QuadSurd::from_rat(&rem.coeff(1)),
                QuadSurd::from_rat(&rem.coeff(0)),
            );
            out.extend(quad_surd_roots(&a, &b, &c)?);
            Some(out)
        }
        _ => None,
    }
}

fn quad_surd_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let ord = disc.sign_real().ok()?;
    if ord.is_lt() {
        return Some(Vec::new());
    }
    let denom = two.checked_mul(a).ok()?;
    let neg_b = zero.checked_sub(b).ok()?;
    if ord.is_eq() {
        return Some(vec![neg_b.checked_div(&denom).ok()?]);
    }
    if !disc.b().is_zero() {
        return None;
    }
    let sqrt_d = QuadSurd::from_sqrt_rat(disc.a()).ok()?;
    let r1 = neg_b.checked_sub(&sqrt_d).ok()?.checked_div(&denom).ok()?;
    let r2 = neg_b.checked_add(&sqrt_d).ok()?.checked_div(&denom).ok()?;
    Some(vec![r1, r2])
}
