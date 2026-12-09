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
    if expr.free_symbols().is_empty() {
        return None;
    }
    let poly = MultiPoly::from_expr(expr).ok()??;
    if poly.is_zero() || poly.as_constant().is_some() {
        return None;
    }
    let mut g_num = Int::zero();
    let mut l_den = Int::one();
    for coeff in poly.terms().values() {
        let abs_n = coeff.numer().abs();
        g_num = if g_num.is_zero() {
            abs_n
        } else {
            g_num.gcd(&abs_n)
        };
        let d = coeff.denom();
        let g = l_den.gcd(&d);
        let q = d.checked_div_exact(&g).ok()??;
        l_den = l_den.checked_mul(&q).ok()?;
    }
    let content = Rat::new(g_num, l_den).ok()?;
    if !content.is_positive() {
        return None;
    }
    let inv = content.checked_recip().ok()?;
    let primitive = poly.checked_scale(&inv).ok()?;
    Some((content, primitive.to_expr()))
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

/// Reduces even powers `r^(2k) -> radicand_poly^k` strictly for `root2` atoms
/// proven present on both sides of the equivalence check.
pub(super) fn reduce_shared_roots(
    poly: &MultiPoly,
    shared: &BTreeMap<SymbolId, MultiPoly>,
) -> Option<MultiPoly> {
    if shared.is_empty() {
        return Some(poly.clone());
    }
    let mut total = MultiPoly::zero();
    for (monomial, coeff) in poly.terms() {
        let mut term = MultiPoly::constant(coeff.clone());
        for (var, &exp) in monomial {
            if exp >= 2
                && let Some(rad_poly) = shared.get(var)
            {
                let even = bounded(rad_poly.checked_pow(exp / 2).ok()?)?;
                term = bounded(term.checked_mul(&even).ok()?)?;
                if exp % 2 == 1 {
                    term = bounded(term.checked_mul(&MultiPoly::var(var.clone())).ok()?)?;
                }
            } else {
                let pow = bounded(MultiPoly::var(var.clone()).checked_pow(exp).ok()?)?;
                term = bounded(term.checked_mul(&pow).ok()?)?;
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
    if arg.free_symbols().is_empty() {
        return None;
    }
    let poly = MultiPoly::from_expr(arg).ok()??;
    if !poly.terms().values().any(|c| c.denom() == Int::from_i64(2)) {
        return None;
    }
    let doubled = poly.checked_scale(&Rat::from_i64(2)).ok()?;
    Some(doubled.to_expr())
}

/// Returns `argument / 2` as a canonical polynomial when `argument` matches a half-angle target.
pub(super) fn match_half_angle(argument: &Expr, targets: &BTreeSet<SymbolId>) -> Option<Expr> {
    if targets.is_empty() || argument.free_symbols().is_empty() {
        return None;
    }
    let poly = MultiPoly::from_expr(argument).ok()??;
    let key = atom("\u{1}half", &poly.to_expr());
    if !targets.contains(&key) {
        return None;
    }
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    Some(poly.checked_scale(&half).ok()?.to_expr())
}
