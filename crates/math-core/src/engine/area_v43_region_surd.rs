//! Exact quadratic-surd geometry and antiderivative primitives for planar region area.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::sturm_real_root_count;

pub(super) fn diff_expr(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}

pub(super) fn neg_expr(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    let s = const_surd(expr)?;
    s.b().is_zero().then(|| s.a().clone())
}

pub(super) fn const_surd(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(expr).ok().flatten()
}

pub(super) fn neg_surd(value: &QuadSurd) -> Option<QuadSurd> {
    QuadSurd::from_rat(&Rat::zero()).checked_sub(value).ok()
}

pub(super) fn sqrt_surd_nonneg(value: &QuadSurd) -> Option<QuadSurd> {
    if value.sign_real().ok()? == Ordering::Less {
        return None;
    }
    value
        .b()
        .is_zero()
        .then(|| QuadSurd::from_sqrt_rat(value.a()).ok())
        .flatten()
}

pub(super) fn sort_dedup_surds(mut pts: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for i in 1..pts.len() {
        let mut j = i;
        while j > 0 && pts[j - 1].cmp_real(&pts[j]).ok()? == Ordering::Greater {
            pts.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut out: Vec<QuadSurd> = Vec::with_capacity(pts.len());
    for pt in pts {
        let dup = match out.last() {
            Some(prev) => prev.cmp_real(&pt).ok()? == Ordering::Equal,
            None => false,
        };
        if !dup {
            out.push(pt);
        }
    }
    Some(out)
}

pub(super) fn complete_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let factorization = factor_unipoly(poly).ok()?;
    let mut raw = Vec::new();
    for factor in &factorization.factors {
        match factor.poly.degree()? {
            1 => {
                let root = factor
                    .poly
                    .coeff(0)
                    .neg_val()
                    .checked_div(&factor.poly.coeff(1))
                    .ok()?;
                raw.push(QuadSurd::from_rat(&root));
            }
            2 => {
                let a = QuadSurd::from_rat(&factor.poly.coeff(2));
                let b = QuadSurd::from_rat(&factor.poly.coeff(1));
                let c = QuadSurd::from_rat(&factor.poly.coeff(0));
                raw.extend(quad_roots_surd(&a, &b, &c)?);
            }
            _ => return None,
        }
    }
    let roots = sort_dedup_surds(raw)?;
    (sturm_real_root_count(poly).ok()? == roots.len()).then_some(roots)
}

pub(super) fn rational_between(lo: &QuadSurd, hi: &QuadSurd) -> Option<Rat> {
    if lo.cmp_real(hi).ok()? != Ordering::Less {
        return None;
    }
    let two = Rat::from_i64(2);
    if lo.b().is_zero() && hi.b().is_zero() {
        return lo.a().checked_add(hi.a()).ok()?.checked_div(&two).ok();
    }
    let mut a = Rat::from_int(floor_surd(lo)?);
    let mut b = Rat::from_int(floor_surd(hi)?.checked_add(&Int::one()).ok()?);
    for _ in 0..64 {
        let mid = a.checked_add(&b).ok()?.checked_div(&two).ok()?;
        let s = QuadSurd::from_rat(&mid);
        match (s.cmp_real(lo).ok()?, s.cmp_real(hi).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(mid),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

pub(super) fn floor_surd(value: &QuadSurd) -> Option<Int> {
    let base = value
        .a()
        .numer()
        .checked_div_euclid(&value.a().denom())
        .ok()?;
    if value.b().is_zero() {
        return Some(base);
    }
    let sqrt_hi = floor_sqrt_int(value.d())?.checked_add(&Int::one()).ok()?;
    let rad = value
        .b()
        .numer()
        .abs()
        .checked_mul(&sqrt_hi)
        .ok()?
        .checked_div_euclid(&value.b().denom())
        .ok()?
        .checked_add(&Int::from_i64(2))
        .ok()?;
    let (one, two) = (Int::one(), Int::from_i64(2));
    let mut lo = base.checked_sub(&rad).ok()?;
    let mut hi = base.checked_add(&rad).ok()?;
    while lo.checked_add(&one).ok()? <= hi {
        let mid = lo
            .checked_add(&hi)
            .ok()?
            .checked_add(&one)
            .ok()?
            .checked_div_euclid(&two)
            .ok()?;
        let cand = QuadSurd::from_rat(&Rat::from_int(mid.clone()));
        if cand.cmp_real(value).ok()? != Ordering::Greater {
            lo = mid;
        } else {
            hi = mid.checked_sub(&one).ok()?;
        }
    }
    Some(lo)
}

fn floor_sqrt_int(n: &Int) -> Option<Int> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() {
        return Some(Int::zero());
    }
    let (one, two) = (Int::one(), Int::from_i64(2));
    let mut hi = Int::one();
    for _ in 0..(n.bit_len() / 2 + 1) {
        hi = hi.checked_mul(&two).ok()?;
    }
    let mut lo = Int::zero();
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

pub(super) fn pi_frac(num: i64, den: i64) -> Expr {
    if num == 0 {
        Expr::int(0)
    } else if num == den {
        Expr::constant(MathConst::Pi)
    } else if num == -den {
        Expr::mul(vec![Expr::int(-1), Expr::constant(MathConst::Pi)])
    } else {
        Expr::mul(vec![Expr::rat(num, den), Expr::constant(MathConst::Pi)])
    }
}

fn special_asin_frac(ratio: &QuadSurd) -> Option<(i64, i64)> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let neg_half = half.neg_val();
    if ratio.is_zero() {
        Some((0, 1))
    } else if ratio.b().is_zero() && *ratio.a() == Rat::one() {
        Some((1, 2))
    } else if ratio.b().is_zero() && *ratio.a() == Rat::from_i64(-1) {
        Some((-1, 2))
    } else if ratio.b().is_zero() && *ratio.a() == half {
        Some((1, 6))
    } else if ratio.b().is_zero() && *ratio.a() == neg_half {
        Some((-1, 6))
    } else if ratio.a().is_zero() && *ratio.d() == Int::from_i64(2) && *ratio.b() == half {
        Some((1, 4))
    } else if ratio.a().is_zero() && *ratio.d() == Int::from_i64(2) && *ratio.b() == neg_half {
        Some((-1, 4))
    } else if ratio.a().is_zero() && *ratio.d() == Int::from_i64(3) && *ratio.b() == half {
        Some((1, 3))
    } else if ratio.a().is_zero() && *ratio.d() == Int::from_i64(3) && *ratio.b() == neg_half {
        Some((-1, 3))
    } else {
        None
    }
}

pub(super) fn asin_exact(ratio: &QuadSurd) -> Option<Expr> {
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    if ratio.cmp_real(&neg_one).ok()? == Ordering::Less
        || ratio.cmp_real(&one).ok()? == Ordering::Greater
    {
        return None;
    }
    Some(match special_asin_frac(ratio) {
        Some((n, d)) => pi_frac(n, d),
        None => Expr::func(FuncKind::Asin, vec![ratio.to_expr()]),
    })
}

pub(super) fn acos_exact(ratio: &QuadSurd) -> Option<Expr> {
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    if ratio.cmp_real(&neg_one).ok()? == Ordering::Less
        || ratio.cmp_real(&one).ok()? == Ordering::Greater
    {
        return None;
    }
    if let Some((n, d)) = special_asin_frac(ratio) {
        // acos(u) = pi/2 - asin(u) = (d - 2*n) / (2*d) * pi.
        let r = Rat::new(Int::from_i64(d - 2 * n), Int::from_i64(2 * d)).ok()?;
        let num = r.numer().to_i64()?;
        let den = r.denom().to_i64()?;
        return Some(pi_frac(num, den));
    }
    Some(Expr::func(FuncKind::Acos, vec![ratio.to_expr()]))
}

/// Evaluates `int_lo^hi sqrt(r2 - (x - cx)^2) dx` analytically.
pub(super) fn semicircle_integral(
    r2: &Rat,
    cx: &Rat,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let f_hi = semicircle_antideriv_at(r2, cx, hi)?;
    let f_lo = semicircle_antideriv_at(r2, cx, lo)?;
    Some(diff_expr(&f_hi, &f_lo))
}

fn semicircle_antideriv_at(r2: &Rat, cx: &Rat, x: &QuadSurd) -> Option<Expr> {
    let t = x.checked_sub(&QuadSurd::from_rat(cx)).ok()?;
    let rad = QuadSurd::from_rat(r2)
        .checked_sub(&t.checked_mul(&t).ok()?)
        .ok()?;
    let sqrt_rad = sqrt_surd_nonneg(&rad)?;
    let half = QuadSurd::from_rat(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let alg = t
        .checked_mul(&sqrt_rad)
        .ok()?
        .checked_mul(&half)
        .ok()?
        .to_expr();
    let r = QuadSurd::from_sqrt_rat(r2).ok()?;
    let angle = asin_exact(&t.checked_div(&r).ok()?)?;
    let half_r2 = r2.checked_div(&Rat::from_i64(2)).ok()?;
    Some(Expr::add(vec![
        alg,
        Expr::mul(vec![rat_to_expr(&half_r2), angle]),
    ]))
}

/// Evaluates `int_lo^hi sqrt(a*x + b) dx` analytically for `a != 0`.
pub(super) fn sqrt_linear_integral(a: &Rat, b: &Rat, lo: &QuadSurd, hi: &QuadSurd) -> Option<Expr> {
    if a.is_zero() {
        return None;
    }
    let scale = Rat::from_i64(2)
        .checked_div(&a.checked_mul(&Rat::from_i64(3)).ok()?)
        .ok()?;
    let eval_at = |x: &QuadSurd| -> Option<QuadSurd> {
        let u = QuadSurd::from_rat(a)
            .checked_mul(x)
            .ok()?
            .checked_add(&QuadSurd::from_rat(b))
            .ok()?;
        let su = sqrt_surd_nonneg(&u)?;
        u.checked_mul(&su)
            .ok()?
            .checked_mul(&QuadSurd::from_rat(&scale))
            .ok()
    };
    Some(eval_at(hi)?.checked_sub(&eval_at(lo)?).ok()?.to_expr())
}

/// Exact area of circular segment `r2 * acos(d/R) - d * sqrt(r2 - d^2)`.
pub(super) fn circular_segment_area(r2: &Rat, d_signed: &QuadSurd) -> Option<Expr> {
    let r = QuadSurd::from_sqrt_rat(r2).ok()?;
    let theta = acos_exact(&d_signed.checked_div(&r).ok()?)?;
    let h2 = QuadSurd::from_rat(r2)
        .checked_sub(&d_signed.checked_mul(d_signed).ok()?)
        .ok()?;
    let h = sqrt_surd_nonneg(&h2)?;
    let tri = d_signed.checked_mul(&h).ok()?.to_expr();
    let sector = Expr::mul(vec![rat_to_expr(r2), theta]);
    Some(diff_expr(&sector, &tri))
}

/// Solves `a*x^2 + b*x + c = 0` over `QuadSurd` when discriminant is a non-negative rational.
pub(super) fn quad_roots_surd(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<QuadSurd>> {
    if a.is_zero() {
        return if b.is_zero() {
            Some(Vec::new())
        } else {
            Some(vec![neg_surd(c)?.checked_div(b).ok()?])
        };
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    match disc.sign_real().ok()? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => {
            let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
            Some(vec![neg_surd(b)?.checked_div(&two_a).ok()?])
        }
        Ordering::Greater => {
            let root = sqrt_surd_nonneg(&disc)?;
            let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
            let nb = neg_surd(b)?;
            let r1 = nb.checked_sub(&root).ok()?.checked_div(&two_a).ok()?;
            let r2 = nb.checked_add(&root).ok()?.checked_div(&two_a).ok()?;
            sort_dedup_surds(vec![r1, r2])
        }
    }
}

pub(super) fn poly_antiderivative(poly: &UniPoly) -> Option<UniPoly> {
    let Some(deg) = poly.degree() else {
        return Some(UniPoly::zero());
    };
    let mut coeffs = vec![Rat::zero(); deg + 2];
    for (k, slot) in coeffs.iter_mut().enumerate().skip(1) {
        let c = poly.coeff(k - 1);
        if !c.is_zero() {
            *slot = c.checked_div(&Rat::from_i64(i64::try_from(k).ok()?)).ok()?;
        }
    }
    UniPoly::from_coeffs(coeffs).ok()
}

pub(super) fn eval_poly_integral(poly: &UniPoly, lo: &QuadSurd, hi: &QuadSurd) -> Option<Expr> {
    let prim = poly_antiderivative(poly)?;
    let hi_v = prim.eval_surd(hi).ok()?;
    let lo_v = prim.eval_surd(lo).ok()?;
    if let Ok(d) = hi_v.checked_sub(&lo_v) {
        return Some(d.to_expr());
    }
    Some(diff_expr(&hi_v.to_expr(), &lo_v.to_expr()))
}

pub(super) fn extract_var_pair(rels: &[Expr]) -> Option<(SymbolId, SymbolId)> {
    let syms: Vec<SymbolId> = rels
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    (syms.len() == 2).then(|| (syms[0].clone(), syms[1].clone()))
}
