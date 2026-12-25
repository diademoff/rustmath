//! Exact same-base logarithm product and prime-factorized exponential verification.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, exact_eval};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum LogBase {
    E,
    Rat(Rat),
}

/// True when substituting `root` turns `ctx.original_problem` into a vanishing
/// same-base constant logarithm identity or exact prime-factorized power equality.
pub(super) fn substituted_log_residual_is_zero(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    root: &Expr,
) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let left = domain_check::substitute_expr(left, var, root);
    let right = domain_check::substitute_expr(right, var, root);
    exact_log_residual_zero(&difference_expr(&left, &right))
        || super::exact_log_sum_sign(&difference_expr(&left, &right))
            == Some(core::cmp::Ordering::Equal)
        || super::log_eq_reduce_verify::check_log_quotient_zero(&left, &right)
        || exact_exp_equality_holds(&left, &right)
        || super::exp_eq_verify::substituted_exp_zero(&left, &right)
        || super::exp_subst_eval::substituted_exp_sum_zero(&left, &right)
        || super::log_power_verify::substituted_log_power_zero(&left, &right)
        || super::domain_filter_log_ext::diff_linear_log_zero(ctx.original_problem, var, root)
        || super::domain_filter_log_quad::single_log_quad_zero(ctx.original_problem, var, root)
        || super::exp_log_ext_verify::substituted_exp_log_zero(&left, &right)
}

/// Proves `sum_i c_i * log_b(u_i) == 0` by exact `QuadSurd` product `prod u_i^c_i == 1`,
/// or `const + sum_i c_i * log_{b_i}(u_i) == 0` via exact prime-log ratios for power arguments.
fn exact_log_residual_zero(expr: &Expr) -> bool {
    let Some((constant, atoms)) = flatten_log_sum(expr, Rat::one(), 0) else {
        return false;
    };
    if atoms.is_empty() {
        return false;
    }
    if exact_prime_log_sum_zero(&constant, &atoms) {
        return true;
    }
    let mut groups: BTreeMap<LogBase, Vec<(Rat, QuadSurd)>> = BTreeMap::new();
    for (coeff, atom) in atoms {
        let Some((base, argument)) = log_parts(&atom) else {
            return false;
        };
        groups.entry(base).or_default().push((coeff, argument));
    }
    if !constant.is_zero() {
        if groups.len() != 1 {
            return false;
        }
        let Some((LogBase::Rat(base), terms)) = groups.iter_mut().next() else {
            return false;
        };
        terms.push((constant, QuadSurd::from_rat(base)));
    }
    groups.values().all(|terms| log_product_is_one(terms))
}

fn exact_prime_log_sum_zero(constant: &Rat, atoms: &[(Rat, Expr)]) -> bool {
    let mut total = constant.clone();
    for (coeff, atom) in atoms {
        let Some((base_poly, arg_poly)) = atom_prime_log_polys(atom) else {
            return false;
        };
        let Some(ratio) = poly_rational_ratio(&arg_poly, &base_poly) else {
            return false;
        };
        let Ok(scaled) = coeff.checked_mul(&ratio) else {
            return false;
        };
        let Ok(next) = total.checked_add(&scaled) else {
            return false;
        };
        total = next;
    }
    total.is_zero()
}

fn atom_prime_log_polys(atom: &Expr) -> Option<(MultiPoly, MultiPoly)> {
    match atom {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let base = positive_rat(&args[1])?;
            if base.is_one() {
                return None;
            }
            Some((prime_log_poly(&base)?, expr_prime_log_poly(&args[0], 0)?))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((
            prime_log_poly(&Rat::from_i64(10))?,
            expr_prime_log_poly(&args[0], 0)?,
        )),
        _ => None,
    }
}

/// Evaluates `ln(expr)` as a linear combination of `#ln_prime` for positive rational power products.
fn expr_prime_log_poly(expr: &Expr, depth: usize) -> Option<MultiPoly> {
    if depth > 32 {
        return None;
    }
    if let Some(q) = positive_rat(expr) {
        return prime_log_poly(&q);
    }
    match expr {
        Expr::Add(items) => {
            // Handle `(-1 + 2^(2/3)) + 1` where rational terms cancel to 0, leaving one power product.
            let mut sum = Rat::zero();
            let mut non_rat = Vec::new();
            for item in items {
                if let Some(q) = exact_eval::constant_rational(item) {
                    sum = sum.checked_add(&q).ok()?;
                } else if let Expr::Add(inner) = item {
                    for sub in inner {
                        if let Some(q) = exact_eval::constant_rational(sub) {
                            sum = sum.checked_add(&q).ok()?;
                        } else {
                            non_rat.push(sub.clone());
                        }
                    }
                } else {
                    non_rat.push(item.clone());
                }
            }
            if !sum.is_zero() || non_rat.len() != 1 {
                return None;
            }
            expr_prime_log_poly(&non_rat[0], depth + 1)
        }
        Expr::Mul(items) => {
            let mut acc = MultiPoly::zero();
            for item in items {
                let part = expr_prime_log_poly(item, depth + 1)?;
                acc = acc.checked_add(&part).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let e = exact_eval::constant_rational(exp)?;
            let inner = expr_prime_log_poly(base, depth + 1)?;
            inner.checked_mul(&MultiPoly::constant(e)).ok()
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = expr_prime_log_poly(&args[0], depth + 1)?;
            let half = Rat::new(Int::one(), Int::from_u64(2)).ok()?;
            inner.checked_mul(&MultiPoly::constant(half)).ok()
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = exact_eval::constant_rational(&args[0])?;
            if !deg.is_integer() || !deg.is_positive() {
                return None;
            }
            let inv = Rat::one().checked_div(&deg).ok()?;
            let inner = expr_prime_log_poly(&args[1], depth + 1)?;
            inner.checked_mul(&MultiPoly::constant(inv)).ok()
        }
        _ => None,
    }
}

/// Returns `q` when `numer == q * denom` identically for nonzero `denom`.
fn poly_rational_ratio(numer: &MultiPoly, denom: &MultiPoly) -> Option<Rat> {
    let (lead_mon, lead_den) = denom.terms().iter().next()?;
    if lead_den.is_zero() {
        return None;
    }
    let lead_num = numer
        .terms()
        .get(lead_mon)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let ratio = lead_num.checked_div(lead_den).ok()?;
    let scaled = denom
        .checked_mul(&MultiPoly::constant(ratio.clone()))
        .ok()?;
    numer
        .checked_sub(&scaled)
        .ok()
        .is_some_and(|diff| diff.is_zero())
        .then_some(ratio)
}

/// Proves `a^p == b^q` for positive rational bases and affine log exponents via
/// formal polynomial equivalence over prime logarithms `ln(prime)`.
fn exact_exp_equality_holds(left: &Expr, right: &Expr) -> bool {
    let (Expr::Pow(bl, el), Expr::Pow(br, er)) = (left, right) else {
        return false;
    };
    let (Some(base_l), Some(base_r)) = (positive_rat(bl), positive_rat(br)) else {
        return false;
    };
    let (Some(poly_l), Some(poly_r)) = (prime_log_poly(&base_l), prime_log_poly(&base_r)) else {
        return false;
    };
    let (Some((cl, atoms_l)), Some((cr, atoms_r))) = (
        flatten_log_sum(el, Rat::one(), 0),
        flatten_log_sum(er, Rat::one(), 0),
    ) else {
        return false;
    };
    let Some(common_base) = shared_log_base(&atoms_l, &atoms_r) else {
        return false;
    };
    let Some(denom_poly) = log_base_poly(&common_base) else {
        return false;
    };
    let Some(num_l) = affine_exp_numer(&cl, &atoms_l, &denom_poly) else {
        return false;
    };
    let Some(num_r) = affine_exp_numer(&cr, &atoms_r, &denom_poly) else {
        return false;
    };
    let (Ok(lhs), Ok(rhs)) = (num_l.checked_mul(&poly_l), num_r.checked_mul(&poly_r)) else {
        return false;
    };
    lhs.checked_sub(&rhs).is_ok_and(|diff| diff.is_zero())
}

fn shared_log_base(left: &[(Rat, Expr)], right: &[(Rat, Expr)]) -> Option<LogBase> {
    let mut base: Option<LogBase> = None;
    for (_, atom) in left.iter().chain(right.iter()) {
        let (item_base, _) = rat_log_parts(atom)?;
        match &base {
            Some(existing) if *existing != item_base => return None,
            Some(_) => {}
            None => base = Some(item_base),
        }
    }
    base
}

fn affine_exp_numer(
    constant: &Rat,
    atoms: &[(Rat, Expr)],
    denom_poly: &MultiPoly,
) -> Option<MultiPoly> {
    let mut total = denom_poly
        .checked_mul(&MultiPoly::constant(constant.clone()))
        .ok()?;
    for (coeff, atom) in atoms {
        let (_, arg) = rat_log_parts(atom)?;
        let term = prime_log_poly(&arg)?
            .checked_mul(&MultiPoly::constant(coeff.clone()))
            .ok()?;
        total = total.checked_add(&term).ok()?;
    }
    Some(total)
}

fn log_base_poly(base: &LogBase) -> Option<MultiPoly> {
    match base {
        LogBase::E => Some(MultiPoly::one()),
        LogBase::Rat(r) => prime_log_poly(r),
    }
}

/// Encodes `ln(p/q)` as an exact linear form `sum e_i * X_{prime_i}`.
fn prime_log_poly(value: &Rat) -> Option<MultiPoly> {
    if !value.is_positive() {
        return None;
    }
    let num = u64::try_from(value.numer().to_i64()?).ok()?;
    let den = u64::try_from(value.denom().to_i64()?).ok()?;
    let mut exps: BTreeMap<u64, i64> = BTreeMap::new();
    factor_into(num, 1, &mut exps)?;
    factor_into(den, -1, &mut exps)?;
    let mut poly = MultiPoly::zero();
    for (prime, exp) in exps {
        if exp == 0 {
            continue;
        }
        let var = MultiPoly::var(SymbolId::new(format!("#ln_{prime}")));
        let term = var
            .checked_mul(&MultiPoly::constant(Rat::from_i64(exp)))
            .ok()?;
        poly = poly.checked_add(&term).ok()?;
    }
    Some(poly)
}

fn factor_into(mut n: u64, sign: i64, out: &mut BTreeMap<u64, i64>) -> Option<()> {
    if n == 0 {
        return None;
    }
    let mut d = 2u64;
    while d.saturating_mul(d) <= n {
        while n.is_multiple_of(d) {
            *out.entry(d).or_insert(0) += sign;
            n /= d;
        }
        d = if d == 2 { 3 } else { d + 2 };
        if d > 100_000 {
            return None;
        }
    }
    if n > 1 {
        *out.entry(n).or_insert(0) += sign;
    }
    Some(())
}

fn flatten_log_sum(expr: &Expr, coeff: Rat, depth: usize) -> Option<(Rat, Vec<(Rat, Expr)>)> {
    if depth > 64 {
        return None;
    }
    let mut constant = Rat::zero();
    let mut atoms = Vec::new();
    match expr {
        Expr::Add(items) => {
            for item in items {
                let (extra, mut terms) = flatten_log_sum(item, coeff.clone(), depth + 1)?;
                constant = constant.checked_add(&extra).ok()?;
                atoms.append(&mut terms);
            }
        }
        Expr::Mul(items) => {
            let mut factor = Rat::one();
            let mut factors = Vec::new();
            for item in items {
                if let Some(value) = exact_eval::constant_rational(item) {
                    factor = factor.checked_mul(&value).ok()?;
                } else {
                    factors.push(item.clone());
                }
            }
            if factors.is_empty() {
                constant = coeff.checked_mul(&factor).ok()?;
            } else {
                let [single] = factors.as_slice() else {
                    return None;
                };
                let next = coeff.checked_mul(&factor).ok()?;
                if matches!(single, Expr::Add(_)) {
                    let (extra, mut terms) = flatten_log_sum(single, next, depth + 1)?;
                    constant = constant.checked_add(&extra).ok()?;
                    atoms.append(&mut terms);
                } else {
                    atoms.push((next, single.clone()));
                }
            }
        }
        _ => match exact_eval::constant_rational(expr) {
            Some(value) => constant = coeff.checked_mul(&value).ok()?,
            None => atoms.push((coeff, expr.clone())),
        },
    }
    Some((constant, atoms))
}

fn log_parts(atom: &Expr) -> Option<(LogBase, QuadSurd)> {
    match atom {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((LogBase::E, positive_surd(&args[0])?))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((LogBase::Rat(Rat::from_i64(10)), positive_surd(&args[0])?))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((log_base(&args[1])?, positive_surd(&args[0])?))
        }
        _ => None,
    }
}

fn rat_log_parts(atom: &Expr) -> Option<(LogBase, Rat)> {
    match atom {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((LogBase::E, positive_rat(&args[0])?))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((LogBase::Rat(Rat::from_i64(10)), positive_rat(&args[0])?))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((log_base(&args[1])?, positive_rat(&args[0])?))
        }
        _ => None,
    }
}

fn positive_surd(expr: &Expr) -> Option<QuadSurd> {
    let value = exact_eval::constant_expr_value(expr)?;
    (value.sign_real().ok() == Some(core::cmp::Ordering::Greater)).then_some(value)
}

fn positive_rat(expr: &Expr) -> Option<Rat> {
    let value = exact_eval::constant_rational(expr)?;
    value.is_positive().then_some(value)
}

fn log_base(expr: &Expr) -> Option<LogBase> {
    if expr == &Expr::Const(MathConst::E) {
        return Some(LogBase::E);
    }
    let value = exact_eval::constant_rational(expr)?;
    (value.is_positive() && !value.is_one()).then_some(LogBase::Rat(value))
}

fn log_product_is_one(terms: &[(Rat, QuadSurd)]) -> bool {
    fn inner(terms: &[(Rat, QuadSurd)]) -> Option<bool> {
        let common = common_denominator(terms)?;
        let scale = Rat::from_int(common);
        let one = QuadSurd::from_rat(&Rat::one());
        let mut product = one.clone();
        for (coeff, argument) in terms {
            let scaled = coeff.checked_mul(&scale).ok()?;
            if !scaled.is_integer() {
                return None;
            }
            let exponent = i32::try_from(scaled.numer().to_i64()?).ok()?;
            let factor = surd_int_pow(argument, exponent)?;
            product = product.checked_mul(&factor).ok()?;
        }
        Some(product == one)
    }
    inner(terms) == Some(true)
}

fn surd_int_pow(base: &QuadSurd, exp: i32) -> Option<QuadSurd> {
    let mag = exp.unsigned_abs();
    if mag > 16 {
        return None;
    }
    let one = QuadSurd::from_rat(&Rat::one());
    let mut acc = one.clone();
    for _ in 0..mag {
        acc = acc.checked_mul(base).ok()?;
    }
    if exp < 0 {
        one.checked_div(&acc).ok()
    } else {
        Some(acc)
    }
}

fn common_denominator(terms: &[(Rat, QuadSurd)]) -> Option<Int> {
    let mut common = Int::one();
    for (coeff, _) in terms {
        let denom = coeff.denom();
        let gcd = common.gcd(&denom);
        let reduced = common.checked_div_exact(&gcd).ok().flatten()?;
        common = reduced.checked_mul(&denom).ok()?;
    }
    Some(common)
}
