//! Exact same-base logarithm product verification for candidate roots.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::{Int, Rat};

use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, exact_eval};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum LogBase {
    E,
    Rat(Rat),
}

/// True when substituting `root` turns `ctx.original_problem` into a vanishing
/// same-base constant logarithm identity `sum_i c_i * log_b(u_i) == 0`.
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
}

/// Proves `sum_i c_i * log_b(u_i) == 0` by the exact product `prod u_i^c_i == 1`.
fn exact_log_residual_zero(expr: &Expr) -> bool {
    let Some((constant, atoms)) = flatten_log_sum(expr, Rat::one(), 0) else {
        return false;
    };
    if !constant.is_zero() || atoms.is_empty() {
        return false;
    }
    let mut groups: BTreeMap<LogBase, Vec<(Rat, Rat)>> = BTreeMap::new();
    for (coeff, atom) in atoms {
        let Some((base, argument)) = log_parts(&atom) else {
            return false;
        };
        groups.entry(base).or_default().push((coeff, argument));
    }
    groups.values().all(|terms| log_product_is_one(terms))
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
        _ => match exact_eval::constant_rational(expr) {
            Some(value) => constant = coeff.checked_mul(&value).ok()?,
            None => atoms.push((coeff, expr.clone())),
        },
    }
    Some((constant, atoms))
}

fn log_parts(atom: &Expr) -> Option<(LogBase, Rat)> {
    match atom {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((LogBase::E, positive_rational(&args[0])?))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((
            LogBase::Rat(Rat::from_i64(10)),
            positive_rational(&args[0])?,
        )),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((log_base(&args[1])?, positive_rational(&args[0])?))
        }
        _ => None,
    }
}

fn positive_rational(expr: &Expr) -> Option<Rat> {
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

fn log_product_is_one(terms: &[(Rat, Rat)]) -> bool {
    fn inner(terms: &[(Rat, Rat)]) -> Option<bool> {
        let common = common_denominator(terms)?;
        let scale = Rat::from_int(common);
        let mut product = Rat::one();
        for (coeff, argument) in terms {
            let scaled = coeff.checked_mul(&scale).ok()?;
            if !scaled.is_integer() {
                return None;
            }
            let exponent = i32::try_from(scaled.numer().to_i64()?).ok()?;
            product = product
                .checked_mul(&argument.checked_pow(exponent).ok()?)
                .ok()?;
        }
        Some(product.is_one())
    }
    inner(terms) == Some(true)
}

fn common_denominator(terms: &[(Rat, Rat)]) -> Option<Int> {
    let mut common = Int::one();
    for (coeff, _) in terms {
        let denom = coeff.denom();
        let gcd = common.gcd(&denom);
        let reduced = common.checked_div_exact(&gcd).ok().flatten()?;
        common = reduced.checked_mul(&denom).ok()?;
    }
    Some(common)
}
