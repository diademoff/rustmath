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
        || exact_exp_equality_holds(&left, &right)
}

/// Proves `sum_i c_i * log_b(u_i) == 0` by exact `QuadSurd` product `prod u_i^c_i == 1`.
fn exact_log_residual_zero(expr: &Expr) -> bool {
    let Some((constant, atoms)) = flatten_log_sum(expr, Rat::one(), 0) else {
        return false;
    };
    if !constant.is_zero() || atoms.is_empty() {
        return false;
    }
    let mut groups: BTreeMap<LogBase, Vec<(Rat, QuadSurd)>> = BTreeMap::new();
    for (coeff, atom) in atoms {
        let Some((base, argument)) = log_parts(&atom) else {
            return false;
        };
        groups.entry(base).or_default().push((coeff, argument));
    }
    groups.values().all(|terms| log_product_is_one(terms))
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
