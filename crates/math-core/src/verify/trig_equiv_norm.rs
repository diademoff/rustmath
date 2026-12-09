//! Polynomial, constant-surd, and Puiseux-power normalizers for `verify`.
//!
//! Used exclusively inside the independent verifier (`trig_equiv` and
//! `calc_step_support`) to unify equivalent arguments inside opaque function
//! atoms, radicands, half-angle targets, and fractional-power sums without
//! calling the engine or canonicalizer.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::eval;
use super::trig_equiv_angles::{atom, integer, normalize_key_expr};

const MAX_NORM_NODES: usize = 64;
const MAX_NORM_TERMS: usize = 64;

/// Reduces constant square-root squares `(c * sqrt(q))^2 -> c^2 * q` (`q >= 0`)
/// and canonicalizes polynomial structure (including polynomials over opaque
/// non-polynomial atoms such as `ln(x)` or `sqrt(x + 2)`).
pub(super) fn normalize_poly_expr(expr: &Expr) -> Expr {
    let reduced = reduce_const_sqrt_squares(expr, 0);
    if reduced.node_count() > MAX_NORM_NODES {
        return reduced;
    }
    if let Ok(Some(poly)) = MultiPoly::from_expr(&reduced)
        && poly.terms().len() <= MAX_NORM_TERMS
    {
        return poly.to_expr();
    }
    let mut table = BTreeMap::new();
    let abstracted = abstract_opaque(&reduced, &mut table);
    if let Ok(Some(poly)) = MultiPoly::from_expr(&abstracted)
        && poly.terms().len() <= MAX_NORM_TERMS
    {
        return restore_opaque(&poly.to_expr(), &table);
    }
    reduced
}

/// Factors a strictly positive rational content `c > 0` out of a polynomial
/// radicand over symbols and opaque function atoms (e.g. `1 - (9/4)*ln(x)^2 =
/// (1/4)*(4 - 9*ln(x)^2)` and `1 - ((1/2)*x*sqrt(3))^2 = (1/4)*(4 - 3*x^2)`).
pub(super) fn normalize_general_radicand(expr: &Expr) -> Option<(Rat, Expr)> {
    if expr.free_symbols().is_empty() {
        return None;
    }
    let reduced = normalize_key_expr(&reduce_const_sqrt_squares(expr, 0));
    if reduced.node_count() > MAX_NORM_NODES {
        return None;
    }
    let mut table = BTreeMap::new();
    let abstracted = abstract_opaque(&reduced, &mut table);
    let poly = MultiPoly::from_expr(&abstracted).ok()??;
    if poly.is_zero() || poly.as_constant().is_some() || poly.terms().len() > MAX_NORM_TERMS {
        return None;
    }
    let content = positive_poly_content(&poly)?;
    let inv = content.checked_recip().ok()?;
    let primitive = poly.checked_scale(&inv).ok()?;
    Some((content, restore_opaque(&primitive.to_expr(), &table)))
}

/// Doubles an argument containing a half-integer rational coefficient (including
/// opaque atoms like `(1/2)*ln(x) -> ln(x)`).
pub(super) fn double_general_half_arg(arg: &Expr) -> Option<Expr> {
    if arg.free_symbols().is_empty() || arg.node_count() > MAX_NORM_NODES {
        return None;
    }
    let mut table = BTreeMap::new();
    let abstracted = abstract_opaque(arg, &mut table);
    let poly = MultiPoly::from_expr(&abstracted).ok()??;
    if !poly.terms().values().any(|c| c.denom() == Int::from_i64(2)) {
        return None;
    }
    let doubled = poly.checked_scale(&Rat::from_i64(2)).ok()?;
    Some(restore_opaque(&doubled.to_expr(), &table))
}

/// Halves `argument` when its canonical form appears in `targets`.
pub(super) fn match_general_half_angle(
    argument: &Expr,
    targets: &BTreeSet<SymbolId>,
) -> Option<Expr> {
    if targets.is_empty()
        || argument.free_symbols().is_empty()
        || argument.node_count() > MAX_NORM_NODES
    {
        return None;
    }
    let mut table = BTreeMap::new();
    let abstracted = abstract_opaque(argument, &mut table);
    let poly = MultiPoly::from_expr(&abstracted).ok()??;
    let canonical = restore_opaque(&poly.to_expr(), &table);
    let key = atom("\u{1}half", &canonical);
    if !targets.contains(&key) {
        return None;
    }
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let halved = poly.checked_scale(&half).ok()?;
    Some(restore_opaque(&halved.to_expr(), &table))
}

fn positive_poly_content(poly: &MultiPoly) -> Option<Rat> {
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
    content.is_positive().then_some(content)
}

fn reduce_const_sqrt_squares(expr: &Expr, depth: usize) -> Expr {
    if depth > 24 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| reduce_const_sqrt_squares(i, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| reduce_const_sqrt_squares(i, next))
                .collect(),
        ),
        Expr::Pow(base, exp) => {
            let base = reduce_const_sqrt_squares(base, next);
            let exp = reduce_const_sqrt_squares(exp, next);
            if let Some(n) = integer(&exp).filter(|&v| (2..=8).contains(&v)) {
                if n % 2 == 0
                    && let Some(q) = const_nonneg_sqrt_radicand(&base)
                {
                    let half = i32::try_from(n / 2).unwrap_or(1);
                    if let Ok(val) = q.checked_pow(half) {
                        return rat_to_expr(&val);
                    }
                }
                if let Expr::Mul(factors) = &base
                    && factors
                        .iter()
                        .any(|f| const_nonneg_sqrt_radicand(f).is_some())
                {
                    let raised = factors
                        .iter()
                        .map(|f| {
                            reduce_const_sqrt_squares(&Expr::pow(f.clone(), exp.clone()), next)
                        })
                        .collect();
                    return Expr::mul(raised);
                }
            }
            Expr::pow(base, exp)
        }
        other => other.clone(),
    }
}

fn const_nonneg_sqrt_radicand(expr: &Expr) -> Option<Rat> {
    let Expr::Func(FuncKind::Sqrt, args) = expr else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let val = eval::constant_value(arg)?;
    (val.b().is_zero() && !val.a().is_negative()).then(|| val.a().clone())
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn abstract_opaque(expr: &Expr, table: &mut BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => expr.clone(),
        Expr::Add(items) => Expr::add(items.iter().map(|i| abstract_opaque(i, table)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| abstract_opaque(i, table)).collect()),
        Expr::Pow(base, exp) if integer(exp).is_some_and(|n| (0..=8).contains(&n)) => {
            Expr::pow(abstract_opaque(base, table), exp.as_ref().clone())
        }
        other => {
            let key = SymbolId::new(format!("\u{1}natom\u{1}{other:?}"));
            table.entry(key.clone()).or_insert_with(|| other.clone());
            Expr::Symbol(key)
        }
    }
}

fn restore_opaque(expr: &Expr, table: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(name) => table.get(name).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(items) => Expr::add(items.iter().map(|i| restore_opaque(i, table)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| restore_opaque(i, table)).collect()),
        Expr::Pow(base, exp) => Expr::pow(restore_opaque(base, table), restore_opaque(exp, table)),
        other => other.clone(),
    }
}

/// Exact equivalence for positive-rational-exponent univariate sums/products
/// such as `(x^(3/2) - 3*x^(3/5))^2 * (4*x^(3/2) - (1/3)*x^(2/3))` or high-power
/// sums in a shared compound base `((3x+2)^14 + (3x+2)^7 + 1)^2 * (3x+2)^6`.
///
/// Soundness: requires the same single symbol `var` on both sides, strictly
/// positive exponents only, and even-denominator exponents on the base must be
/// witnessed on BOTH sides (or neither) so the real domain matches.
pub(crate) fn puiseux_equiv(a: &Expr, b: &Expr) -> bool {
    let syms_a = a.free_symbols();
    let syms_b = b.free_symbols();
    if syms_a.len() != 1 || syms_a != syms_b {
        return false;
    }
    let Some(var) = syms_a.into_iter().next() else {
        return false;
    };
    let sym_target = Expr::Symbol(var);
    if puiseux_for_target(a, b, &sym_target) {
        return true;
    }
    let Some(compound) = find_compound_power_base(a) else {
        return false;
    };
    let target = normalize_key_expr(&compound);
    puiseux_for_target(a, b, &target)
}

fn puiseux_for_target(a: &Expr, b: &Expr, target: &Expr) -> bool {
    let (Some((pa, even_a)), Some((pb, even_b))) =
        (to_puiseux(a, target, 0), to_puiseux(b, target, 0))
    else {
        return false;
    };
    even_a == even_b && pa == pb
}

fn find_compound_power_base(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exp)
            if !matches!(base.as_ref(), Expr::Symbol(_))
                && !base.free_symbols().is_empty()
                && integer(exp).is_some_and(|n| n >= 2) =>
        {
            find_compound_power_base(base).or_else(|| Some(base.as_ref().clone()))
        }
        Expr::Add(items) | Expr::Mul(items) => items.iter().find_map(find_compound_power_base),
        Expr::Pow(base, _) => find_compound_power_base(base),
        _ => None,
    }
}

fn to_puiseux(expr: &Expr, target: &Expr, depth: usize) -> Option<(BTreeMap<Rat, Rat>, bool)> {
    if depth > 24 {
        return None;
    }
    if expr == target || (!matches!(target, Expr::Symbol(_)) && normalize_key_expr(expr) == *target)
    {
        return Some((puiseux_monomial(Rat::one(), Rat::one()), false));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some((puiseux_const(Rat::from_int(v.clone())), false)),
        Expr::Rat(v) => Some((puiseux_const(v.clone()), false)),
        Expr::Add(items) => {
            let mut acc = BTreeMap::new();
            let mut even = false;
            for item in items {
                let (part, e) = to_puiseux(item, target, next)?;
                even |= e;
                puiseux_add(&mut acc, &part)?;
            }
            Some((acc, even))
        }
        Expr::Mul(items) => {
            let mut acc = puiseux_const(Rat::one());
            let mut even = false;
            for item in items {
                let (part, e) = to_puiseux(item, target, next)?;
                even |= e;
                acc = puiseux_mul(&acc, &part)?;
            }
            Some((acc, even))
        }
        Expr::Func(FuncKind::Sqrt, args)
            if args.len() == 1
                && (&args[0] == target
                    || (!matches!(target, Expr::Symbol(_))
                        && normalize_key_expr(&args[0]) == *target)) =>
        {
            let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
            Some((puiseux_monomial(half, Rat::one()), true))
        }
        Expr::Pow(base, exp) => puiseux_pow(base, exp, target, next),
        _ => None,
    }
}

fn puiseux_pow(
    base: &Expr,
    exp: &Expr,
    target: &Expr,
    depth: usize,
) -> Option<(BTreeMap<Rat, Rat>, bool)> {
    let val = eval::constant_value(exp)?;
    if !val.b().is_zero() {
        return None;
    }
    let r = val.a();
    if base == target || (!matches!(target, Expr::Symbol(_)) && normalize_key_expr(base) == *target)
    {
        if !r.is_positive() {
            return None;
        }
        let even = r.denom().to_i64().is_none_or(|d| d % 2 == 0);
        return Some((puiseux_monomial(r.clone(), Rat::one()), even));
    }
    let n = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
    if !(1..=6).contains(&n) {
        return None;
    }
    let (base_p, even) = to_puiseux(base, target, depth)?;
    let mut acc = puiseux_const(Rat::one());
    for _ in 0..n {
        acc = puiseux_mul(&acc, &base_p)?;
    }
    Some((acc, even))
}

fn puiseux_const(c: Rat) -> BTreeMap<Rat, Rat> {
    let mut map = BTreeMap::new();
    if !c.is_zero() {
        map.insert(Rat::zero(), c);
    }
    map
}

fn puiseux_monomial(exp: Rat, coeff: Rat) -> BTreeMap<Rat, Rat> {
    let mut map = BTreeMap::new();
    if !coeff.is_zero() {
        map.insert(exp, coeff);
    }
    map
}

fn puiseux_add(acc: &mut BTreeMap<Rat, Rat>, part: &BTreeMap<Rat, Rat>) -> Option<()> {
    for (exp, coeff) in part {
        let entry = acc.entry(exp.clone()).or_insert_with(Rat::zero);
        *entry = entry.checked_add(coeff).ok()?;
        if entry.is_zero() {
            acc.remove(exp);
        }
        if acc.len() > MAX_NORM_TERMS {
            return None;
        }
    }
    Some(())
}

fn puiseux_mul(a: &BTreeMap<Rat, Rat>, b: &BTreeMap<Rat, Rat>) -> Option<BTreeMap<Rat, Rat>> {
    let mut out = BTreeMap::new();
    for (ea, ca) in a {
        for (eb, cb) in b {
            let exp = ea.checked_add(eb).ok()?;
            let prod = ca.checked_mul(cb).ok()?;
            let entry = out.entry(exp.clone()).or_insert_with(Rat::zero);
            *entry = entry.checked_add(&prod).ok()?;
            if entry.is_zero() {
                out.remove(&exp);
            }
            if out.len() > MAX_NORM_TERMS {
                return None;
            }
        }
    }
    Some(out)
}
