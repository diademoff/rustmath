//! Independent trigonometric and hyperbolic identity checker for `verify`.
//!
//! Supported identity class: exact polynomial/rational equivalence (`eval`),
//! circular and hyperbolic quotient/reciprocal rewrites (`tan`, `cot`, `sec`,
//! `csc`, `tanh`, `coth`, `sech`, `csch`), special angles (`sin`/`cos` on the
//! `pi/12` grid, `sinh(0)`, `cosh(0)`), odd/even parity, Pythagorean reduction
//! (`sin^2 -> 1 - cos^2`, `sinh^2 -> cosh^2 - 1`), and `e^u * e^v -> e^(u+v)`.
//! Angle-addition and half-angle identities stay conservatively unproven (`false`).
//! Fails closed whenever any denominator reduces to zero or any constant is non-finite.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::eval;
use super::trig_equiv_angles::{
    self, add_expr, atom, e_argument, integer, is_zero_const as is_zero, mul_expr, negated,
};

/// Numerator and denominator of an exact rational expression.
type Frac = (MultiPoly, MultiPoly);

/// Maximum multivariate polynomial terms allowed during reduction.
const MAX_POLY_TERMS: usize = 512;

/// Maximum exponent reduced by Pythagorean expansion to prevent binomial DoS.
const MAX_PYTHAG_EXP: u32 = 16;

/// Proves `a == b` using exact symbolic polynomial/trig/hyperbolic reduction.
///
/// `eval::eval_diff_is_zero` is an exact rational/surd symbolic checker (never
/// floating-point sampling).
pub(crate) fn equivalent(a: &Expr, b: &Expr) -> bool {
    if contains_invalid(a) || contains_invalid(b) {
        return false;
    }
    if eval::eval_diff_is_zero(a, b) {
        return true;
    }
    let (Some(lhs), Some(rhs)) = (convert(a, 0), convert(b, 0)) else {
        return false;
    };
    // Both denominators must remain provably nonzero after Pythagorean reduction.
    let (Some(lhs_den), Some(rhs_den)) = (reduce(&lhs.1), reduce(&rhs.1)) else {
        return false;
    };
    if lhs_den.is_zero() || rhs_den.is_zero() {
        return false;
    }
    let (Some(cross_left), Some(cross_right)) = (
        lhs.0.checked_mul(&rhs.1).ok(),
        rhs.0.checked_mul(&lhs.1).ok(),
    ) else {
        return false;
    };
    cross_left
        .checked_sub(&cross_right)
        .ok()
        .and_then(|residual| reduce(&residual))
        .is_some_and(|poly| poly.is_zero())
}

fn contains_invalid(expr: &Expr) -> bool {
    match expr {
        Expr::Const(MathConst::Infinity | MathConst::I) => true,
        Expr::Func(kind, args)
            if args.len() == 1 && trig_equiv_angles::is_closed_pole(*kind, &args[0]) =>
        {
            true
        }
        other => other.any_child(contains_invalid),
    }
}

// ---- Conversion to rational forms over trig atoms ----------------------
fn simple(num: MultiPoly) -> Frac {
    (num, MultiPoly::one())
}

fn bounded(poly: MultiPoly) -> Option<MultiPoly> {
    (poly.terms().len() <= MAX_POLY_TERMS).then_some(poly)
}

fn frac_add(left: Frac, right: Frac) -> Option<Frac> {
    let a = bounded(left.0.checked_mul(&right.1).ok()?)?;
    let b = bounded(right.0.checked_mul(&left.1).ok()?)?;
    let num = bounded(a.checked_add(&b).ok()?)?;
    let den = bounded(left.1.checked_mul(&right.1).ok()?)?;
    Some((num, den))
}

fn frac_mul(left: Frac, right: Frac) -> Option<Frac> {
    let num = bounded(left.0.checked_mul(&right.0).ok()?)?;
    let den = bounded(left.1.checked_mul(&right.1).ok()?)?;
    Some((num, den))
}

fn frac_div(left: Frac, right: Frac) -> Option<Frac> {
    let right_num = reduce(&right.0)?;
    if right_num.is_zero() {
        return None;
    }
    frac_mul(left, (right.1, right.0))
}

fn frac_pow(value: Frac, exponent: i64) -> Option<Frac> {
    if exponent.unsigned_abs() > u64::from(MAX_PYTHAG_EXP) {
        return None;
    }
    let power = u32::try_from(exponent.unsigned_abs()).ok()?;
    let num = bounded(value.0.checked_pow(power).ok()?)?;
    let den = bounded(value.1.checked_pow(power).ok()?)?;
    if exponent < 0 {
        if reduce(&num)?.is_zero() {
            return None;
        }
        Some((den, num))
    } else {
        Some((num, den))
    }
}

fn convert(expr: &Expr, depth: usize) -> Option<Frac> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Some(simple(MultiPoly::constant(Rat::from_int(value.clone())))),
        Expr::Rat(value) => Some(simple(MultiPoly::constant(value.clone()))),
        Expr::Const(MathConst::Pi) => Some(simple(MultiPoly::var(atom("\u{1}pi", expr)))),
        Expr::Const(MathConst::E) => Some(simple(MultiPoly::var(atom("\u{1}exp", &Expr::int(1))))),
        Expr::Const(MathConst::I | MathConst::Infinity) => None,
        Expr::Symbol(_) => Some(simple(MultiPoly::var(atom("\u{1}v", expr)))),
        Expr::Add(items) => {
            let mut total = simple(MultiPoly::constant(Rat::zero()));
            for item in items {
                total = frac_add(total, convert(item, next)?)?;
            }
            Some(total)
        }
        Expr::Mul(items) => convert_mul(items, next),
        Expr::Pow(base, exponent) => convert_pow(base, exponent, expr, next),
        Expr::Func(FuncKind::Mixed, args) if args.len() == 3 => {
            convert(&Expr::mixed_to_sum(args)?, next)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => root_frac(2, &args[0]),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if let Some(deg) = integer(&args[0]).filter(|&d| d >= 2) {
                root_frac(deg, &args[1])
            } else {
                Some(simple(MultiPoly::var(atom("\u{1}o", expr))))
            }
        }
        Expr::Func(kind, args) => match args.as_slice() {
            [argument] => trig_frac(*kind, argument, expr, next),
            _ => Some(simple(MultiPoly::var(atom("\u{1}o", expr)))),
        },
        Expr::Opaque(_)
        | Expr::Rel(_, _, _)
        | Expr::System(_)
        | Expr::Deriv { .. }
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. } => None,
    }
}

fn convert_mul(items: &[Expr], depth: usize) -> Option<Frac> {
    let mut total = simple(MultiPoly::constant(Rat::one()));
    let mut exponents = Vec::new();
    for item in items {
        match e_argument(item) {
            Some(argument) => exponents.push(argument),
            None => total = frac_mul(total, convert(item, depth)?)?,
        }
    }
    if !exponents.is_empty() {
        let sum = add_expr(exponents);
        let factor = if is_zero(&sum) {
            simple(MultiPoly::one())
        } else {
            simple(MultiPoly::var(atom("\u{1}exp", &sum)))
        };
        total = frac_mul(total, factor)?;
    }
    Some(total)
}

fn convert_pow(base: &Expr, exponent: &Expr, expr: &Expr, depth: usize) -> Option<Frac> {
    if matches!(base, Expr::Const(MathConst::E)) {
        return if is_zero(exponent) {
            Some(simple(MultiPoly::one()))
        } else {
            Some(simple(MultiPoly::var(atom("\u{1}exp", exponent))))
        };
    }
    if let Expr::Pow(inner, power) = base
        && matches!(**inner, Expr::Const(MathConst::E))
    {
        let combined = mul_expr(vec![exponent.clone(), (**power).clone()]);
        return convert_pow(inner, &combined, expr, depth);
    }
    match integer(exponent) {
        Some(value) => frac_pow(convert(base, depth)?, value),
        None => {
            if let Some(r) = rational_exponent(exponent)
                && let Some(den) = r.denom().to_i64().filter(|&d| d >= 2)
                && let Some(num) = r.numer().to_i64()
            {
                let root = root_frac(den, base)?;
                return frac_pow(root, num);
            }
            Some(simple(MultiPoly::var(atom("\u{1}p", expr))))
        }
    }
}

fn root_frac(deg: i64, radicand: &Expr) -> Option<Frac> {
    if deg == 2
        && let Some(r) = rational_exponent(radicand)
        && !r.is_negative()
    {
        if r.is_zero() {
            return Some(simple(MultiPoly::zero()));
        }
        let prod = r.numer().checked_mul(&r.denom()).ok()?;
        let (k, d) = prod.square_free_part().ok()?;
        let scale = Rat::new(k, r.denom()).ok()?;
        if d.is_one() {
            return Some(simple(MultiPoly::constant(scale)));
        }
        let atom_var = MultiPoly::var(SymbolId::new(format!("\u{1}croot2\u{1}{d}")));
        let poly = bounded(atom_var.checked_mul(&MultiPoly::constant(scale)).ok()?)?;
        return Some(simple(poly));
    }
    Some(simple(MultiPoly::var(atom(
        &format!("\u{1}root{deg}"),
        radicand,
    ))))
}

fn rational_exponent(expr: &Expr) -> Option<Rat> {
    let value = eval::constant_value(expr)?;
    value.b().is_zero().then(|| value.a().clone())
}

fn trig_frac_direct(kind: FuncKind, argument: &Expr, expr: &Expr, depth: usize) -> Option<Frac> {
    if let Some(positive) = negated(argument) {
        let value = trig_frac(kind, &positive, expr, depth)?;
        if matches!(kind, FuncKind::Sin | FuncKind::Sinh) {
            return Some((value.0.checked_neg().ok()?, value.1));
        }
        return Some(value);
    }
    if let Some(value) = trig_equiv_angles::special_value(kind, argument) {
        return convert(&value, depth);
    }
    let tag = match kind {
        FuncKind::Sin => "\u{1}sin",
        FuncKind::Cos => "\u{1}cos",
        FuncKind::Sinh => "\u{1}sinh",
        _ => "\u{1}cosh",
    };
    Some(simple(MultiPoly::var(atom(tag, argument))))
}

fn trig_frac(kind: FuncKind, argument: &Expr, expr: &Expr, depth: usize) -> Option<Frac> {
    match kind {
        FuncKind::Sin | FuncKind::Cos | FuncKind::Sinh | FuncKind::Cosh => {
            trig_frac_direct(kind, argument, expr, depth)
        }
        FuncKind::Tan => {
            let s = trig_frac(FuncKind::Sin, argument, expr, depth)?;
            let c = trig_frac(FuncKind::Cos, argument, expr, depth)?;
            frac_div(s, c)
        }
        FuncKind::Cot => {
            let c = trig_frac(FuncKind::Cos, argument, expr, depth)?;
            let s = trig_frac(FuncKind::Sin, argument, expr, depth)?;
            frac_div(c, s)
        }
        FuncKind::Sec => {
            let c = trig_frac(FuncKind::Cos, argument, expr, depth)?;
            frac_div(simple(MultiPoly::one()), c)
        }
        FuncKind::Csc => {
            let s = trig_frac(FuncKind::Sin, argument, expr, depth)?;
            frac_div(simple(MultiPoly::one()), s)
        }
        FuncKind::Tanh => {
            let s = trig_frac(FuncKind::Sinh, argument, expr, depth)?;
            let c = trig_frac(FuncKind::Cosh, argument, expr, depth)?;
            frac_div(s, c)
        }
        FuncKind::Coth => {
            let c = trig_frac(FuncKind::Cosh, argument, expr, depth)?;
            let s = trig_frac(FuncKind::Sinh, argument, expr, depth)?;
            frac_div(c, s)
        }
        FuncKind::Sech => {
            let c = trig_frac(FuncKind::Cosh, argument, expr, depth)?;
            frac_div(simple(MultiPoly::one()), c)
        }
        FuncKind::Csch => {
            let s = trig_frac(FuncKind::Sinh, argument, expr, depth)?;
            frac_div(simple(MultiPoly::one()), s)
        }
        _ => Some(simple(MultiPoly::var(atom("\u{1}o", expr)))),
    }
}

// ---- Pythagorean reduction ---------------------------------------------
fn reduce(poly: &MultiPoly) -> Option<MultiPoly> {
    let mut total = MultiPoly::zero();
    for (monomial, coefficient) in poly.terms() {
        let mut term = MultiPoly::constant(coefficient.clone());
        for (var, exponent) in monomial {
            term = bounded(term.checked_mul(&factor(var, *exponent)?).ok()?)?;
        }
        total = bounded(total.checked_add(&term).ok()?)?;
    }
    Some(total)
}

fn factor(var: &SymbolId, exponent: u32) -> Option<MultiPoly> {
    if exponent > MAX_PYTHAG_EXP {
        return None;
    }
    let text = var.as_str();
    let base = MultiPoly::var(var.clone());
    if let Some(rest) = text.strip_prefix("\u{1}croot2\u{1}")
        && exponent >= 2
        && let Ok(d) = crate::num::Int::parse_decimal(rest)
        && d.is_positive()
    {
        let even = d.checked_pow(exponent / 2).ok()?;
        let coeff = MultiPoly::constant(Rat::from_int(even));
        return if exponent % 2 == 1 {
            bounded(coeff.checked_mul(&base).ok()?)
        } else {
            Some(coeff)
        };
    }
    let pair = [
        ("\u{1}sin\u{1}", "\u{1}cos\u{1}"),
        ("\u{1}sinh\u{1}", "\u{1}cosh\u{1}"),
    ]
    .into_iter()
    .enumerate()
    .find_map(|(index, (tag, partner))| {
        text.strip_prefix(tag)
            .map(|argument| (partner, argument, index == 1))
    });
    let Some((partner, argument, hyperbolic)) = pair else {
        return bounded(base.checked_pow(exponent).ok()?);
    };
    let partner = MultiPoly::var(SymbolId::new(format!("{partner}{argument}")));
    let square = partner.checked_pow(2).ok()?;
    let replacement = if hyperbolic {
        square.checked_sub(&MultiPoly::one()).ok()?
    } else {
        MultiPoly::one().checked_sub(&square).ok()?
    };
    let reduced = bounded(replacement.checked_pow(exponent / 2).ok()?)?;
    bounded(
        reduced
            .checked_mul(&base.checked_pow(exponent % 2).ok()?)
            .ok()?,
    )
}
