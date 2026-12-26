//! Independent trigonometric and hyperbolic identity checker for `verify`.
//!
//! Supported identity class: exact polynomial/rational equivalence (`eval`),
//! circular and hyperbolic quotient/reciprocal rewrites (`tan`, `cot`, `sec`,
//! `csc`, `tanh`, `coth`, `sech`, `csch`), special angles (`sin`/`cos` on the
//! `pi/12` grid, `sinh(0)`, `cosh(0)`), odd/even parity, Pythagorean reduction
//! (`sin^2 -> 1 - cos^2`, `sinh^2 -> cosh^2 - 1`), multiple-angle Chebyshev
//! expansion (`sin(k*u)`/`cos(k*u)`/`sinh(k*u)`/`cosh(k*u)` for `2 <= k <= 6`),
//! and `e^u * e^v -> e^(u+v)`.
//! Fails closed whenever any denominator reduces to zero or any constant is non-finite.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::eval;
use super::trig_equiv_angles::{
    self, atom, atom_normalized, expand_multiple_angle, extract_int_multiple, integer,
    is_zero_const as is_zero, mul_expr, negated,
};
use super::trig_equiv_exp::{
    collect_exp_atoms, linearize_trig_products, normalize_exp_sum, reduce_exps,
};
use super::trig_equiv_ext::{
    Frac, bounded, collect_half_angle_targets, contains_invalid, flatten_mul_items,
    frac_add_reduced, frac_mul_reduced, match_half_angle, normalize_poly_radicand,
    reduce_shared_roots, shared_root2_map, simplify_frac,
};

/// Maximum exponent reduced by Pythagorean expansion to prevent binomial DoS.
const MAX_PYTHAG_EXP: u32 = 16;

struct Mode<'a> {
    expand_multiples: bool,
    half_targets: &'a BTreeSet<SymbolId>,
}

/// Proves `a == b` using exact symbolic polynomial/trig/hyperbolic reduction.
///
/// `eval::eval_diff_is_zero` is an exact rational/surd symbolic checker (never
/// floating-point sampling).
pub(crate) fn equivalent(a: &Expr, b: &Expr) -> bool {
    equivalent_with_shared(a, b, &shared_root2_map(a, b))
}

/// Proves `a == b` using `root2` atoms whose domain `u >= 0` is witnessed by `witness`.
pub(crate) fn equivalent_with_roots(a: &Expr, b: &Expr, witness: &Expr) -> bool {
    let mut shared = shared_root2_map(a, b);
    super::trig_equiv_ext::collect_root2_atoms(witness, &mut shared);
    equivalent_with_shared(a, b, &shared)
}

fn equivalent_with_shared(a: &Expr, b: &Expr, shared: &BTreeMap<SymbolId, Expr>) -> bool {
    if contains_invalid(a) || contains_invalid(b) {
        return false;
    }
    if eval::eval_diff_is_zero(a, b) {
        return true;
    }
    let empty = BTreeSet::new();
    let direct = Mode {
        expand_multiples: false,
        half_targets: &empty,
    };
    let mult = Mode {
        expand_multiples: true,
        half_targets: &empty,
    };
    if equivalent_mode(a, b, &direct, shared) || equivalent_mode(a, b, &mult, shared) {
        return true;
    }
    let mut half_targets = BTreeSet::new();
    collect_half_angle_targets(a, &mut half_targets);
    collect_half_angle_targets(b, &mut half_targets);
    if !half_targets.is_empty() {
        let half = Mode {
            expand_multiples: false,
            half_targets: &half_targets,
        };
        if equivalent_mode(a, b, &half, shared) {
            return true;
        }
    }
    let (lin_a, lin_b) = (linearize_trig_products(a), linearize_trig_products(b));
    (lin_a != *a || lin_b != *b) && equivalent_mode(&lin_a, &lin_b, &direct, shared)
}

fn equivalent_mode(
    a: &Expr,
    b: &Expr,
    mode: &Mode<'_>,
    shared_exprs: &BTreeMap<SymbolId, Expr>,
) -> bool {
    let (Some(lhs), Some(rhs)) = (convert(a, 0, mode), convert(b, 0, mode)) else {
        return false;
    };
    let mut shared_fracs = BTreeMap::new();
    for (sym, expr) in shared_exprs {
        if let Some((num, den)) = convert(expr, 0, mode)
            && reduce(&den).is_some_and(|d| !d.is_zero())
        {
            shared_fracs.insert(sym.clone(), (num, den));
        }
    }
    let mut exp_map = BTreeMap::new();
    collect_exp_atoms(a, &mut exp_map);
    collect_exp_atoms(b, &mut exp_map);
    let reduce_all = |poly: &MultiPoly| -> Option<MultiPoly> {
        let first = reduce(poly)?;
        let with_roots = if shared_fracs.is_empty() {
            first
        } else {
            reduce(&reduce_shared_roots(&first, &shared_fracs)?)?
        };
        reduce_exps(&with_roots, &exp_map)
    };
    let (Some(lhs_den), Some(rhs_den)) = (reduce_all(&lhs.1), reduce_all(&rhs.1)) else {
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
        .and_then(|residual| reduce_all(&residual))
        .is_some_and(|poly| poly.is_zero())
}

// ---- Conversion to rational forms over trig atoms ----------------------
fn simple(num: MultiPoly) -> Frac {
    (num, MultiPoly::one())
}

fn reduce_frac((num, den): Frac) -> Option<Frac> {
    let (n, d) = (reduce(&num)?, reduce(&den)?);
    (!d.is_zero()).then(|| simplify_frac(n, d)).flatten()
}
fn frac_add(left: Frac, right: Frac) -> Option<Frac> {
    frac_add_reduced(left, right).and_then(reduce_frac)
}
fn frac_mul(left: Frac, right: Frac) -> Option<Frac> {
    frac_mul_reduced(left, right).and_then(reduce_frac)
}
fn frac_div(left: Frac, right: Frac) -> Option<Frac> {
    (!reduce(&right.0)?.is_zero())
        .then(|| frac_mul(left, (right.1, right.0)))
        .flatten()
}
fn frac_pow(value: Frac, exponent: i64) -> Option<Frac> {
    let power = u32::try_from(exponent.unsigned_abs())
        .ok()
        .filter(|&p| p <= 32)?;
    let num = bounded(value.0.checked_pow(power).ok()?)?;
    let den = bounded(value.1.checked_pow(power).ok()?)?;
    if exponent < 0 {
        (!reduce(&num)?.is_zero())
            .then(|| reduce_frac((den, num)))
            .flatten()
    } else {
        reduce_frac((num, den))
    }
}

fn convert(expr: &Expr, depth: usize, mode: &Mode<'_>) -> Option<Frac> {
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
                total = frac_add(total, convert(item, next, mode)?)?;
            }
            Some(total)
        }
        Expr::Mul(items) => convert_mul(items, next, mode),
        Expr::Pow(base, exponent) => convert_pow(base, exponent, expr, next, mode),
        Expr::Func(FuncKind::Mixed, args) if args.len() == 3 => {
            convert(&Expr::mixed_to_sum(args)?, next, mode)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => root_frac(2, &args[0]),
        Expr::Func(FuncKind::Abs, _) => {
            if let Some(reduced) = super::exact_eval::reduction(expr)
                && &reduced != expr
            {
                convert(&reduced, next, mode)
            } else {
                Some(simple(MultiPoly::var(atom("\u{1}o", expr))))
            }
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if let Some(deg) = integer(&args[0]).filter(|&d| d >= 2) {
                root_frac(deg, &args[1])
            } else {
                Some(simple(MultiPoly::var(atom("\u{1}o", expr))))
            }
        }
        Expr::Func(kind, args) => match args.as_slice() {
            [argument] => trig_frac(*kind, argument, expr, next, mode),
            _ => Some(simple(super::trig_equiv_ext::function_atom(expr))),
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

fn convert_mul(items: &[Expr], depth: usize, mode: &Mode<'_>) -> Option<Frac> {
    let mut flat = Vec::with_capacity(items.len());
    flatten_mul_items(items, &mut flat);
    let folded = super::trig_equiv_ext::fold_large_rat_pow_product(&flat);
    let (mut total, skip) = match folded {
        Some((coeff, indices)) => (simple(MultiPoly::constant(coeff)), indices),
        None => (simple(MultiPoly::constant(Rat::one())), Vec::new()),
    };
    for (idx, item) in flat.into_iter().enumerate() {
        if skip.contains(&idx) {
            continue;
        }
        total = frac_mul(total, convert(item, depth, mode)?)?;
    }
    Some(total)
}

fn convert_pow(
    base: &Expr,
    exponent: &Expr,
    expr: &Expr,
    depth: usize,
    mode: &Mode<'_>,
) -> Option<Frac> {
    if matches!(base, Expr::Const(MathConst::E)) {
        let norm = normalize_exp_sum(vec![exponent.clone()]);
        return if is_zero(&norm) {
            Some(simple(MultiPoly::one()))
        } else {
            Some(simple(MultiPoly::var(atom("\u{1}exp", &norm))))
        };
    }
    if let Expr::Pow(inner, power) = base
        && matches!(**inner, Expr::Const(MathConst::E))
    {
        let combined = mul_expr(vec![exponent.clone(), (**power).clone()]);
        return convert_pow(inner, &combined, expr, depth, mode);
    }
    match integer(exponent) {
        Some(value) if value > i64::from(MAX_PYTHAG_EXP) && !base.free_symbols().is_empty() => {
            Some(simple(MultiPoly::var(atom(
                &format!("\u{1}bigpow\u{1}{value}"),
                base,
            ))))
        }
        Some(value) => frac_pow(convert(base, depth, mode)?, value),
        None => {
            if let Some(r) = rational_exponent(exponent)
                && let Some(den) = r.denom().to_i64().filter(|&d| d >= 2)
                && let Some(num) = r.numer().to_i64()
            {
                let quot = num / den;
                let rem = num % den;
                let rem_part = frac_pow(root_frac(den, base)?, rem)?;
                if quot == 0 {
                    return Some(rem_part);
                }
                let int_part = frac_pow(convert(base, depth, mode)?, quot)?;
                return frac_mul(int_part, rem_part);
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
        let atom_var = super::trig_equiv_ext::squarefree_root_poly(&d)?;
        let poly = bounded(atom_var.checked_mul(&MultiPoly::constant(scale)).ok()?)?;
        return Some(simple(poly));
    }
    if deg == 2
        && let Some((content, primitive)) = normalize_poly_radicand(radicand)
    {
        let root_atom = simple(MultiPoly::var(atom("\u{1}root2", &primitive)));
        if content.is_one() {
            return Some(root_atom);
        }
        return frac_mul(root_frac(2, &Expr::Rat(content))?, root_atom);
    }
    if deg >= 3
        && let Ok(d) = u32::try_from(deg)
        && let Some(normalized) = super::trig_equiv_ext::const_higher_root_frac(d, radicand)
    {
        return Some(normalized);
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

fn trig_frac_direct(
    kind: FuncKind,
    argument: &Expr,
    expr: &Expr,
    depth: usize,
    mode: &Mode<'_>,
) -> Option<Frac> {
    let norm = trig_equiv_angles::normalize_key_expr(argument);
    let argument = &norm;
    if let Some(positive) = negated(argument) {
        let value = trig_frac(kind, &positive, expr, depth, mode)?;
        if matches!(kind, FuncKind::Sin | FuncKind::Sinh) {
            return Some((value.0.checked_neg().ok()?, value.1));
        }
        return Some(value);
    }
    if let Some(value) = trig_equiv_angles::special_value(kind, argument) {
        return convert(&value, depth, mode);
    }
    if let Some(shifted) = super::trig_equiv_inv_ext::shifted_trig_expr(kind, argument) {
        return convert(&shifted, depth, mode);
    }
    if mode.expand_multiples
        && let Some((k, base)) = extract_int_multiple(argument)
            .or_else(|| super::trig_equiv_inv_ext::extract_add_int_multiple(argument))
    {
        return expand_multiple_angle(kind, k, &base);
    }
    if matches!(kind, FuncKind::Sin | FuncKind::Cos)
        && let Some(half) = match_half_angle(argument, mode.half_targets)
    {
        return expand_multiple_angle(kind, 2, &half);
    }
    let tag = match kind {
        FuncKind::Sin => "\u{1}sin",
        FuncKind::Cos => "\u{1}cos",
        FuncKind::Sinh => "\u{1}sinh",
        _ => "\u{1}cosh",
    };
    Some(simple(MultiPoly::var(atom_normalized(tag, argument))))
}

fn trig_frac(
    kind: FuncKind,
    argument: &Expr,
    expr: &Expr,
    depth: usize,
    mode: &Mode<'_>,
) -> Option<Frac> {
    match kind {
        FuncKind::Sin | FuncKind::Cos | FuncKind::Sinh | FuncKind::Cosh => {
            trig_frac_direct(kind, argument, expr, depth, mode)
        }
        FuncKind::Tan => {
            let s = trig_frac(FuncKind::Sin, argument, expr, depth, mode)?;
            let c = trig_frac(FuncKind::Cos, argument, expr, depth, mode)?;
            frac_div(s, c)
        }
        FuncKind::Cot => {
            let c = trig_frac(FuncKind::Cos, argument, expr, depth, mode)?;
            let s = trig_frac(FuncKind::Sin, argument, expr, depth, mode)?;
            frac_div(c, s)
        }
        FuncKind::Sec => {
            let c = trig_frac(FuncKind::Cos, argument, expr, depth, mode)?;
            frac_div(simple(MultiPoly::one()), c)
        }
        FuncKind::Csc => {
            let s = trig_frac(FuncKind::Sin, argument, expr, depth, mode)?;
            frac_div(simple(MultiPoly::one()), s)
        }
        FuncKind::Tanh => {
            let s = trig_frac(FuncKind::Sinh, argument, expr, depth, mode)?;
            let c = trig_frac(FuncKind::Cosh, argument, expr, depth, mode)?;
            frac_div(s, c)
        }
        FuncKind::Coth => {
            let c = trig_frac(FuncKind::Cosh, argument, expr, depth, mode)?;
            let s = trig_frac(FuncKind::Sinh, argument, expr, depth, mode)?;
            frac_div(c, s)
        }
        FuncKind::Sech => {
            let c = trig_frac(FuncKind::Cosh, argument, expr, depth, mode)?;
            frac_div(simple(MultiPoly::one()), c)
        }
        FuncKind::Csch => {
            let s = trig_frac(FuncKind::Sinh, argument, expr, depth, mode)?;
            frac_div(simple(MultiPoly::one()), s)
        }
        FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot => {
            if let Some(value) = trig_equiv_angles::special_value(kind, argument) {
                return convert(&value, depth, mode);
            }
            Some(simple(MultiPoly::var(atom("\u{1}o", expr))))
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
    if exponent > 128 {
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
    .find_map(|(i, (tag, p))| text.strip_prefix(tag).map(|arg| (p, arg, i == 1)));
    let Some((partner, argument, hyperbolic)) = pair else {
        return bounded(base.checked_pow(exponent).ok()?);
    };
    if exponent > MAX_PYTHAG_EXP {
        return None;
    }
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
