//! Independent special-angle table for `verify::trig_equiv` and `domain_check_m3`.
//!
//! Strictly separates circular angles (`sin`, `cos` on rational multiples of
//! `pi`) from hyperbolic functions (`sinh(0) = 0`, `cosh(0) = 1` ONLY). Never
//! calls the canonicalizer.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::eval;

/// Evaluates exact `sin`/`cos` on the `pi/12` grid (mod `2*pi`) and `sinh(0)`/`cosh(0)`.
pub(super) fn special_value(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    if is_zero(argument) {
        return match kind {
            FuncKind::Sin | FuncKind::Sinh => Some(Expr::int(0)),
            FuncKind::Cos | FuncKind::Cosh => Some(Expr::int(1)),
            _ => None,
        };
    }
    if matches!(kind, FuncKind::Ln | FuncKind::Log10) && is_one(argument) {
        return Some(Expr::int(0));
    }
    if matches!(
        kind,
        FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot
    ) {
        return inverse_trig_value(kind, argument);
    }
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return None;
    }
    let multiple = pi_multiple(argument)?;
    let reduced = reduce_mod_two(&multiple)?;
    let (quad_angle, sign) = fold_to_first_quadrant(kind, &reduced)?;
    let value = first_quadrant_value(kind, &quad_angle)?;
    Some(if sign < 0 { negate(value) } else { value })
}

/// Returns true when a closed trig/hyperbolic call hits an exact pole.
pub(crate) fn is_closed_pole(kind: FuncKind, argument: &Expr) -> bool {
    match kind {
        FuncKind::Tan | FuncKind::Sec => {
            special_value(FuncKind::Cos, argument).is_some_and(|v| is_zero(&v))
        }
        FuncKind::Cot | FuncKind::Csc => {
            special_value(FuncKind::Sin, argument).is_some_and(|v| is_zero(&v))
        }
        FuncKind::Coth | FuncKind::Csch => is_zero(argument),
        _ => false,
    }
}

fn reduce_mod_two(value: &Rat) -> Option<Rat> {
    let period = value.denom().checked_mul(&Int::from_u64(2)).ok()?;
    let remainder = value.numer().checked_rem_euclid(&period).ok()?;
    Rat::new(remainder, value.denom()).ok()
}

fn fold_to_first_quadrant(kind: FuncKind, r: &Rat) -> Option<(Rat, i8)> {
    let one = Rat::one();
    let half = ratio(1, 2)?;
    let (in_pi, sign_half) = if *r >= one {
        (r.checked_sub(&one).ok()?, -1i8)
    } else {
        (r.clone(), 1i8)
    };
    if in_pi <= half {
        return Some((in_pi, sign_half));
    }
    let reflected = one.checked_sub(&in_pi).ok()?;
    let sign_quad = if kind == FuncKind::Cos { -1 } else { 1 };
    Some((reflected, sign_half * sign_quad))
}

fn first_quadrant_value(kind: FuncKind, angle: &Rat) -> Option<Expr> {
    let eq = |num, den| ratio(num, den).is_some_and(|v| v == *angle);
    let sine = kind == FuncKind::Sin;
    if angle.is_zero() {
        return Some(Expr::int(if sine { 0 } else { 1 }));
    }
    if eq(1, 12) {
        return Some(twelfth_value(sine, false));
    }
    if eq(1, 6) {
        return Some(if sine { Expr::rat(1, 2) } else { sqrt_over(3) });
    }
    if eq(1, 4) {
        return Some(sqrt_over(2));
    }
    if eq(1, 3) {
        return Some(if sine { sqrt_over(3) } else { Expr::rat(1, 2) });
    }
    if eq(5, 12) {
        return Some(twelfth_value(sine, true));
    }
    eq(1, 2).then(|| Expr::int(if sine { 1 } else { 0 }))
}

fn twelfth_value(sine: bool, five_twelfths: bool) -> Expr {
    let s2 = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
    let s3 = Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]);
    let s6 = Expr::mul(vec![s2.clone(), s3]);
    let plus = sine == five_twelfths;
    let numer = if plus {
        Expr::add(vec![s6, s2])
    } else {
        Expr::add(vec![s6, Expr::mul(vec![Expr::int(-1), s2])])
    };
    Expr::mul(vec![Expr::rat(1, 4), numer])
}

/// Reduces `r*pi` modulo `2*pi` and folds into `[0, pi/2]` with sign.
pub(super) fn fold_pi_quadrant(kind: FuncKind, argument: &Expr) -> Option<(Rat, i8)> {
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return None;
    }
    let reduced = reduce_mod_two(&pi_multiple(argument)?)?;
    fold_to_first_quadrant(kind, &reduced)
}

fn pi_multiple(expr: &Expr) -> Option<Rat> {
    if matches!(expr, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coefficient = Rat::one();
    let mut seen = false;
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) {
            if seen {
                return None;
            }
            seen = true;
            continue;
        }
        let value = eval::constant_value(item)?;
        if !value.b().is_zero() {
            return None;
        }
        coefficient = coefficient.checked_mul(value.a()).ok()?;
    }
    seen.then_some(coefficient)
}

fn ratio(num: i64, den: i64) -> Option<Rat> {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).ok()
}

fn is_zero(expr: &Expr) -> bool {
    eval::constant_value(expr).is_some_and(|value| value.is_zero())
}

fn sqrt_over(radicand: i64) -> Expr {
    Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::func(FuncKind::Sqrt, vec![Expr::int(radicand)]),
    ])
}

fn negate(expr: Expr) -> Expr {
    if is_zero(&expr) {
        return Expr::int(0);
    }
    Expr::mul(vec![Expr::int(-1), expr])
}

pub(super) fn atom(tag: &str, argument: &Expr) -> SymbolId {
    let key = normalize_key_expr(argument);
    SymbolId::new(format!("{tag}\u{1}{key:?}"))
}

/// Normalizes an expression key (constants, commutative order, and bounded
/// polynomial/constant-surd folding) for exact atom alignment inside `verify`.
pub(super) fn normalize_key_expr(expr: &Expr) -> Expr {
    normalize_key(expr, 0)
}

/// Pure local AST key normalizer inside `verify` (folds exact constants,
/// simplifies bounded polynomials/constant-surd squares, and sorts commutative
/// `Add`/`Mul` arguments so structurally equivalent atoms align).
fn normalize_key(expr: &Expr, depth: usize) -> Expr {
    if depth > 32 {
        return expr.clone();
    }
    if expr.free_symbols().is_empty()
        && let Some(val) = eval::constant_value(expr)
    {
        return val.to_expr();
    }
    let next = depth + 1;
    let built = match expr {
        Expr::Add(items) => {
            let mut flat = Vec::with_capacity(items.len());
            for item in items {
                match normalize_key(item, next) {
                    Expr::Add(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            add_expr(flat)
        }
        Expr::Mul(items) => {
            let mut flat = Vec::with_capacity(items.len());
            for item in items {
                match normalize_key(item, next) {
                    Expr::Mul(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            mul_expr(flat)
        }
        Expr::Pow(base, exp) => Expr::pow(normalize_key(base, next), normalize_key(exp, next)),
        Expr::Func(kind, args) => {
            return Expr::func(*kind, args.iter().map(|a| normalize_key(a, next)).collect());
        }
        other => return other.clone(),
    };
    super::trig_equiv_norm::normalize_poly_expr(&built)
}

pub(super) fn integer(expr: &Expr) -> Option<i64> {
    let value = eval::constant_value(expr)?;
    let rational = value.b().is_zero().then(|| value.a().clone())?;
    rational
        .is_integer()
        .then(|| rational.numer().to_i64())
        .flatten()
}

pub(super) fn is_zero_const(expr: &Expr) -> bool {
    is_zero(expr)
}

pub(super) fn negated(expr: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (first, rest) = items.split_first()?;
    let positive = match first {
        Expr::Int(value) if value.is_negative() => Expr::Int(value.neg_val()),
        Expr::Rat(value) if value.is_negative() => Expr::Rat(value.neg_val()),
        _ => return None,
    };
    Some(mul_expr(
        std::iter::once(positive)
            .chain(rest.iter().cloned())
            .collect(),
    ))
}

pub(super) fn add_expr(items: Vec<Expr>) -> Expr {
    let mut kept: Vec<Expr> = items.into_iter().filter(|item| !is_zero(item)).collect();
    match kept.len() {
        0 => Expr::int(0),
        1 => kept.remove(0),
        _ => {
            kept.sort();
            Expr::add(kept)
        }
    }
}

pub(super) fn mul_expr(items: Vec<Expr>) -> Expr {
    if items.iter().any(is_zero) {
        return Expr::int(0);
    }
    let mut kept: Vec<Expr> = items.into_iter().filter(|item| !is_one(item)).collect();
    match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => {
            kept.sort();
            Expr::mul(kept)
        }
    }
}

fn is_one(expr: &Expr) -> bool {
    super::exact_eval::as_rat(expr).is_some_and(|value| value.is_one())
}

/// Extracts `u` from a doubled argument `2*u` (or `u*2`).
pub(super) fn doubled(argument: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = argument else {
        return None;
    };
    let mut rest: Vec<Expr> = items
        .iter()
        .filter(|item| !matches!(integer(item), Some(2)))
        .cloned()
        .collect();
    (rest.len() + 1 == items.len() && rest.len() == 1).then(|| rest.remove(0))
}

const MAX_ANGLE_MULT: u32 = 6;

pub(super) fn extract_int_multiple(argument: &Expr) -> Option<(u32, Expr)> {
    let Expr::Mul(items) = argument else {
        return None;
    };
    let mut mult: Option<i64> = None;
    let mut rest = Vec::with_capacity(items.len());
    for item in items {
        if mult.is_none()
            && let Some(k) = integer(item)
            && (2..=i64::from(MAX_ANGLE_MULT)).contains(&k)
        {
            mult = Some(k);
        } else {
            rest.push(item.clone());
        }
    }
    let k = u32::try_from(mult?).ok()?;
    let base = match rest.len() {
        0 => return None,
        1 => rest.remove(0),
        _ => mul_expr(rest),
    };
    (!base.free_symbols().is_empty()).then_some((k, base))
}

pub(super) fn expand_multiple_angle(
    kind: FuncKind,
    k: u32,
    base: &Expr,
) -> Option<super::trig_equiv_ext::Frac> {
    use super::trig_equiv_ext::bounded;
    use crate::poly::multivar::MultiPoly;

    let hyperbolic = matches!(kind, FuncKind::Sinh | FuncKind::Cosh);
    let (s_tag, c_tag) = if hyperbolic {
        ("\u{1}sinh", "\u{1}cosh")
    } else {
        ("\u{1}sin", "\u{1}cos")
    };
    let s1 = MultiPoly::var(atom(s_tag, base));
    let c1 = MultiPoly::var(atom(c_tag, base));
    let (mut sk, mut ck) = (s1.clone(), c1.clone());
    for _ in 1..k {
        let next_s = bounded(
            bounded(sk.checked_mul(&c1).ok()?)?
                .checked_add(&bounded(ck.checked_mul(&s1).ok()?)?)
                .ok()?,
        )?;
        let prod_cc = bounded(ck.checked_mul(&c1).ok()?)?;
        let prod_ss = bounded(sk.checked_mul(&s1).ok()?)?;
        let next_c = bounded(if hyperbolic {
            prod_cc.checked_add(&prod_ss).ok()?
        } else {
            prod_cc.checked_sub(&prod_ss).ok()?
        })?;
        sk = next_s;
        ck = next_c;
    }
    let poly = if matches!(kind, FuncKind::Sin | FuncKind::Sinh) {
        sk
    } else {
        ck
    };
    Some((poly, MultiPoly::one()))
}

fn inverse_trig_value(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    let val = eval::constant_value(argument)?;
    let (num, den) = match kind {
        FuncKind::Asin => asin_angle(&val)?,
        FuncKind::Acos => acos_angle(&val)?,
        FuncKind::Atan => atan_angle(&val)?,
        FuncKind::Acot => acot_angle(&val)?,
        _ => return None,
    };
    Some(pi_frac(num, den))
}

fn pi_frac(num: i64, den: i64) -> Expr {
    if num == 0 {
        Expr::int(0)
    } else if den == 1 {
        if num == 1 {
            Expr::Const(MathConst::Pi)
        } else {
            Expr::mul(vec![Expr::int(num), Expr::Const(MathConst::Pi)])
        }
    } else {
        Expr::mul(vec![Expr::rat(num, den), Expr::Const(MathConst::Pi)])
    }
}

fn is_rat_surd(val: &crate::canon::surd::QuadSurd, n: i64, d: i64) -> bool {
    val.b().is_zero() && ratio(n, d).is_some_and(|r| *val.a() == r)
}

fn is_pure_surd(val: &crate::canon::surd::QuadSurd, n: i64, d: i64, rad: i64) -> bool {
    val.a().is_zero()
        && *val.d() == Int::from_i64(rad)
        && ratio(n, d).is_some_and(|r| *val.b() == r)
}

fn asin_angle(val: &crate::canon::surd::QuadSurd) -> Option<(i64, i64)> {
    if is_rat_surd(val, 0, 1) {
        Some((0, 1))
    } else if is_rat_surd(val, 1, 2) {
        Some((1, 6))
    } else if is_rat_surd(val, -1, 2) {
        Some((-1, 6))
    } else if is_pure_surd(val, 1, 2, 2) {
        Some((1, 4))
    } else if is_pure_surd(val, -1, 2, 2) {
        Some((-1, 4))
    } else if is_pure_surd(val, 1, 2, 3) {
        Some((1, 3))
    } else if is_pure_surd(val, -1, 2, 3) {
        Some((-1, 3))
    } else if is_rat_surd(val, 1, 1) {
        Some((1, 2))
    } else if is_rat_surd(val, -1, 1) {
        Some((-1, 2))
    } else {
        None
    }
}

fn acos_angle(val: &crate::canon::surd::QuadSurd) -> Option<(i64, i64)> {
    let (n, d) = asin_angle(val)?;
    // acos(x) = pi/2 - asin(x) = (d - 2*n) / (2*d) * pi.
    let num = d - 2 * n;
    let den = 2 * d;
    let g = num.unsigned_abs().gcd_u64(den.unsigned_abs()) as i64;
    Some((num / g, den / g))
}

trait GcdU64 {
    fn gcd_u64(self, other: Self) -> Self;
}
impl GcdU64 for u64 {
    fn gcd_u64(mut self, mut other: Self) -> Self {
        while other != 0 {
            let r = self % other;
            self = other;
            other = r;
        }
        self
    }
}

fn atan_angle(val: &crate::canon::surd::QuadSurd) -> Option<(i64, i64)> {
    if is_rat_surd(val, 0, 1) {
        Some((0, 1))
    } else if is_pure_surd(val, 1, 3, 3) {
        Some((1, 6))
    } else if is_pure_surd(val, -1, 3, 3) {
        Some((-1, 6))
    } else if is_rat_surd(val, 1, 1) {
        Some((1, 4))
    } else if is_rat_surd(val, -1, 1) {
        Some((-1, 4))
    } else if is_pure_surd(val, 1, 1, 3) {
        Some((1, 3))
    } else if is_pure_surd(val, -1, 1, 3) {
        Some((-1, 3))
    } else {
        None
    }
}

fn acot_angle(val: &crate::canon::surd::QuadSurd) -> Option<(i64, i64)> {
    if is_pure_surd(val, 1, 1, 3) {
        Some((1, 6))
    } else if is_rat_surd(val, 1, 1) {
        Some((1, 4))
    } else if is_pure_surd(val, 1, 3, 3) {
        Some((1, 3))
    } else if is_rat_surd(val, 0, 1) {
        Some((1, 2))
    } else {
        None
    }
}
