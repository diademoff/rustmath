//! Extended exact rational, radical, half-angle and product-to-sum helpers for
//! `verify::trig_equiv`.
//!
//! All transformations are exact algebraic identities that preserve real-domain
//! soundness: polynomial radicand normalization factors only strictly positive
//! rational contents, and `sqrt(u)^2 -> u` reduction applies strictly to radical
//! atoms present on BOTH sides of the comparison.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::{Monomial, MultiPoly};

use super::eval;
use super::trig_equiv_angles::{self, atom};

/// True when `expr` contains `Infinity`, `i`, or an exact closed trig/hyperbolic pole.
pub(super) fn contains_invalid(expr: &Expr) -> bool {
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

/// Flattens nested `Expr::Mul` nodes without allocating owned clones.
pub(super) fn flatten_mul_items<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for item in items {
        if let Expr::Mul(inner) = item {
            flatten_mul_items(inner, out);
        } else {
            out.push(item);
        }
    }
}

/// Maximum polynomial terms allowed in intermediate rational combinations.
const MAX_POLY_TERMS: usize = 512;

/// Rational expression over multivariate polynomial atoms.
pub(super) type Frac = (MultiPoly, MultiPoly);

pub(super) fn bounded(poly: MultiPoly) -> Option<MultiPoly> {
    (poly.terms().len() <= MAX_POLY_TERMS).then_some(poly)
}

/// Simplifies `num / den` by dividing out any monomial factor shared by all terms
/// of both `num` and `den`, keeping denominator degrees bounded.
pub(super) fn simplify_frac(num: MultiPoly, den: MultiPoly) -> Option<Frac> {
    if num.is_zero() {
        return Some((MultiPoly::zero(), MultiPoly::one()));
    }
    let common = common_monomial(&num, &den);
    if common.is_empty() {
        return Some((bounded(num)?, bounded(den)?));
    }
    Some((
        bounded(div_monomial(&num, &common)?)?,
        bounded(div_monomial(&den, &common)?)?,
    ))
}

/// Adds two rational forms using their monomial-reduced common denominator.
pub(super) fn frac_add_reduced(left: Frac, right: Frac) -> Option<Frac> {
    if left.0.is_zero() {
        return Some(right);
    }
    if right.0.is_zero() {
        return Some(left);
    }
    if left.1 == right.1 {
        let num = bounded(left.0.checked_add(&right.0).ok()?)?;
        return simplify_frac(num, left.1);
    }
    let gcd_den = common_monomial(&left.1, &right.1);
    let left_scale = div_monomial(&right.1, &gcd_den)?;
    let right_scale = div_monomial(&left.1, &gcd_den)?;
    let a = bounded(left.0.checked_mul(&left_scale).ok()?)?;
    let b = bounded(right.0.checked_mul(&right_scale).ok()?)?;
    let num = bounded(a.checked_add(&b).ok()?)?;
    let den = bounded(left.1.checked_mul(&left_scale).ok()?)?;
    simplify_frac(num, den)
}

/// Multiplies two rational forms and cancels any shared monomial factor.
pub(super) fn frac_mul_reduced(left: Frac, right: Frac) -> Option<Frac> {
    let num = bounded(left.0.checked_mul(&right.0).ok()?)?;
    let den = bounded(left.1.checked_mul(&right.1).ok()?)?;
    simplify_frac(num, den)
}

fn common_monomial(a: &MultiPoly, b: &MultiPoly) -> Monomial {
    let mut iter = a.terms().keys().chain(b.terms().keys());
    let Some(first) = iter.next() else {
        return Monomial::new();
    };
    let mut acc = first.clone();
    for mon in iter {
        acc.retain(|sym, exp| {
            if let Some(&other) = mon.get(sym) {
                *exp = (*exp).min(other);
                *exp > 0
            } else {
                false
            }
        });
        if acc.is_empty() {
            break;
        }
    }
    acc
}

fn div_monomial(poly: &MultiPoly, divisor: &Monomial) -> Option<MultiPoly> {
    if divisor.is_empty() {
        return Some(poly.clone());
    }
    let mut terms = BTreeMap::new();
    for (mon, coeff) in poly.terms() {
        let mut reduced = mon.clone();
        for (sym, &drop_exp) in divisor {
            let current = reduced.get(sym).copied().unwrap_or(0);
            let next = current.checked_sub(drop_exp)?;
            if next == 0 {
                reduced.remove(sym);
            } else {
                reduced.insert(sym.clone(), next);
            }
        }
        terms.insert(reduced, coeff.clone());
    }
    MultiPoly::from_terms(terms).ok()
}

/// Factors a strictly positive rational content `c > 0` out of a polynomial radicand
/// `expr = c * primitive` so `sqrt(expr) = sqrt(c) * sqrt(primitive)` identically on R.
pub(super) fn normalize_poly_radicand(expr: &Expr) -> Option<(Rat, Expr)> {
    super::trig_equiv_norm::normalize_general_radicand(expr)
}

/// Collects `(root2_atom, normalized_radicand)` pairs appearing on both sides.
pub(super) fn shared_root2_map(a: &Expr, b: &Expr) -> BTreeMap<SymbolId, Expr> {
    let (mut left, mut right) = (BTreeMap::new(), BTreeMap::new());
    collect_root2_atoms(a, &mut left);
    collect_root2_atoms(b, &mut right);
    left.retain(|key, _| right.contains_key(key));
    left
}

/// Collects `(root2_atom, normalized_radicand)` pairs appearing inside `expr`.
pub(super) fn collect_root2_atoms(expr: &Expr, out: &mut BTreeMap<SymbolId, Expr>) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            register_root2(&args[0], out);
            collect_root2_atoms(&args[0], out);
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if super::trig_equiv_angles::integer(&args[0]) == Some(2) {
                register_root2(&args[1], out);
            }
            collect_root2_atoms(&args[1], out);
        }
        Expr::Pow(base, exp) => {
            if let Some(val) = eval::constant_value(exp)
                && val.b().is_zero()
                && val.a().denom() == Int::from_i64(2)
            {
                register_root2(base, out);
            }
            collect_root2_atoms(base, out);
            collect_root2_atoms(exp, out);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_root2_atoms(item, out);
            }
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_root2_atoms(arg, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_root2_atoms(left, out);
            collect_root2_atoms(right, out);
        }
        Expr::Deriv { body, .. } => collect_root2_atoms(body, out),
        _ => {}
    }
}

fn register_root2(radicand: &Expr, out: &mut BTreeMap<SymbolId, Expr>) {
    if radicand.free_symbols().is_empty() {
        return;
    }
    let norm = normalize_poly_radicand(radicand)
        .map(|(_, prim)| prim)
        .unwrap_or_else(|| radicand.clone());
    let sym = atom("\u{1}root2", &norm);
    out.entry(sym).or_insert(norm);
}

/// Reduces even powers `r^(2k) -> (num/den)^k` strictly for `root2` atoms
/// proven present on both sides of the equivalence check, clearing nonzero
/// denominators uniformly across all terms so zero-testing stays exact.
pub(super) fn reduce_shared_roots(
    poly: &MultiPoly,
    shared: &BTreeMap<SymbolId, Frac>,
) -> Option<MultiPoly> {
    if shared.is_empty() {
        return Some(poly.clone());
    }
    let mut max_half: BTreeMap<SymbolId, u32> = BTreeMap::new();
    for monomial in poly.terms().keys() {
        for (var, &exp) in monomial {
            if exp >= 2
                && let Some((_, den)) = shared.get(var)
                && *den != MultiPoly::one()
            {
                let slot = max_half.entry(var.clone()).or_insert(0);
                *slot = (*slot).max(exp / 2);
            }
        }
    }
    let mut total = MultiPoly::zero();
    for (monomial, coeff) in poly.terms() {
        let mut term = MultiPoly::constant(coeff.clone());
        for (var, &exp) in monomial {
            if exp >= 2
                && let Some((rad_num, _)) = shared.get(var)
            {
                let even = bounded(rad_num.checked_pow(exp / 2).ok()?)?;
                term = bounded(term.checked_mul(&even).ok()?)?;
                if exp % 2 == 1 {
                    term = bounded(term.checked_mul(&MultiPoly::var(var.clone())).ok()?)?;
                }
            } else {
                let pow = bounded(MultiPoly::var(var.clone()).checked_pow(exp).ok()?)?;
                term = bounded(term.checked_mul(&pow).ok()?)?;
            }
        }
        for (var, &max_k) in &max_half {
            let used_k = monomial.get(var).copied().unwrap_or(0) / 2;
            let extra = max_k.saturating_sub(used_k);
            if extra > 0
                && let Some((_, den)) = shared.get(var)
            {
                let scale = bounded(den.checked_pow(extra).ok()?)?;
                term = bounded(term.checked_mul(&scale).ok()?)?;
            }
        }
        total = bounded(total.checked_add(&term).ok()?)?;
    }
    Some(total)
}

/// Collects normalized `u` where a trig function of `u/2` appears in `expr`.
pub(super) fn collect_half_angle_targets(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) if args.len() == 1 => {
            if let Some(full) = double_half_arg(&args[0]) {
                out.insert(atom("\u{1}half", &full));
            }
            collect_half_angle_targets(&args[0], out);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_half_angle_targets(item, out);
            }
        }
        Expr::Pow(base, exp) => {
            collect_half_angle_targets(base, out);
            collect_half_angle_targets(exp, out);
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_half_angle_targets(arg, out);
            }
        }
        _ => {}
    }
}

/// Given an argument like `(1/2)*x` or `x/2`, returns `2 * argument` (`x`) as a polynomial.
fn double_half_arg(arg: &Expr) -> Option<Expr> {
    super::trig_equiv_norm::double_general_half_arg(arg)
}

/// Returns `argument / 2` as a canonical polynomial when `argument` matches a half-angle target.
pub(super) fn match_half_angle(argument: &Expr, targets: &BTreeSet<SymbolId>) -> Option<Expr> {
    super::trig_equiv_norm::match_general_half_angle(argument, targets)
}

/// Factors a square-free positive integer `d` into prime-root atoms so
/// `sqrt(6) == sqrt(2) * sqrt(3)` holds identically in `trig_equiv`.
pub(super) fn squarefree_root_poly(d: &Int) -> Option<MultiPoly> {
    let Some(mut n) = d.to_i64().filter(|&v| v > 1 && v <= 1_000_000) else {
        return Some(MultiPoly::var(SymbolId::new(format!(
            "\u{1}croot2\u{1}{d}"
        ))));
    };
    let mut acc = MultiPoly::one();
    let mut p = 2i64;
    while p.saturating_mul(p) <= n {
        if n % p == 0 {
            let var = MultiPoly::var(SymbolId::new(format!("\u{1}croot2\u{1}{p}")));
            acc = bounded(acc.checked_mul(&var).ok()?)?;
            n /= p;
        }
        p = if p == 2 { 3 } else { p + 2 };
    }
    if n > 1 {
        let var = MultiPoly::var(SymbolId::new(format!("\u{1}croot2\u{1}{n}")));
        acc = bounded(acc.checked_mul(&var).ok()?)?;
    }
    Some(acc)
}

/// Folds constant rational powers with large integer exponents (such as
/// `(1/3)^2000 * 27^669 = 3^7 = 2187`) via exact prime-exponent cancellation.
pub(super) fn fold_large_rat_pow_product(factors: &[&Expr]) -> Option<(Rat, Vec<usize>)> {
    let mut indices = Vec::new();
    let mut sign = 1i8;
    let mut exponents: BTreeMap<i64, i64> = BTreeMap::new();
    for (idx, factor) in factors.iter().enumerate() {
        let Expr::Pow(base, exp) = factor else {
            continue;
        };
        let Some(k) = super::trig_equiv_angles::integer(exp) else {
            continue;
        };
        if k.unsigned_abs() <= 16 {
            continue;
        }
        let Some(base_rat) = super::exact_eval::constant_rational(base) else {
            continue;
        };
        if base_rat.is_zero() {
            return None;
        }
        if base_rat.is_negative() && k % 2 != 0 {
            sign = -sign;
        }
        add_prime_exponents(base_rat.numer().abs().to_i64()?, k, &mut exponents)?;
        add_prime_exponents(base_rat.denom().to_i64()?, -k, &mut exponents)?;
        indices.push(idx);
    }
    if indices.is_empty() {
        return None;
    }
    let mut result = if sign < 0 {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    for (prime, total_exp) in exponents {
        if total_exp == 0 {
            continue;
        }
        if total_exp.unsigned_abs() > 32 {
            return None;
        }
        let p = Rat::from_i64(prime);
        let term = p.checked_pow(i32::try_from(total_exp).ok()?).ok()?;
        result = result.checked_mul(&term).ok()?;
    }
    Some((result, indices))
}

fn add_prime_exponents(mut n: i64, mult: i64, out: &mut BTreeMap<i64, i64>) -> Option<()> {
    if n <= 0 || n > 1_000_000 {
        return None;
    }
    let mut p = 2i64;
    while p.saturating_mul(p) <= n {
        let mut count = 0i64;
        while n % p == 0 {
            count += 1;
            n /= p;
        }
        if count > 0 {
            let delta = count.checked_mul(mult)?;
            let entry = out.entry(p).or_insert(0);
            *entry = entry.checked_add(delta)?;
        }
        p = if p == 2 { 3 } else { p + 2 };
    }
    if n > 1 {
        let entry = out.entry(n).or_insert(0);
        *entry = entry.checked_add(mult)?;
    }
    Some(())
}
