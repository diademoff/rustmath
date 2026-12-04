//! Independent derivation of domain guards from `before` and `after`.
//!
//! The checker never trusts a rule's `domain_add` metadata: it walks both
//! sides of a step, derives every needed nonzero/non-negative condition and
//! rejects the step when the active domain does not cover it.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::eval;

/// Sign of `a + b * sqrt(d)` without floating point.
pub(crate) fn surd_sign(value: &QuadSurd) -> Option<Ordering> {
    if value.b().is_zero() {
        return Some(value.a().cmp(&Rat::zero()));
    }
    let a = value.a();
    let b = value.b();
    let sign_a = a.cmp(&Rat::zero());
    let sign_b = b.cmp(&Rat::zero());
    if sign_a == sign_b {
        return Some(sign_a);
    }
    if sign_a == Ordering::Equal {
        return Some(sign_b);
    }
    let a_squared = a.checked_mul(a).ok()?;
    let b_squared = b.checked_mul(b).ok()?;
    let radicand = Rat::from_int(value.d().clone());
    let b_squared_d = b_squared.checked_mul(&radicand).ok()?;
    Some(if sign_a == Ordering::Greater {
        a_squared.cmp(&b_squared_d)
    } else {
        b_squared_d.cmp(&a_squared)
    })
}

/// Verifies that `active` covers every guard required by the two expressions.
pub(crate) fn check_domain(
    active: &Domain,
    before: &Expr,
    after: &Expr,
) -> Result<(), VerifyFailure> {
    let mut required = BTreeSet::new();
    collect_required(before, active.base_set, &mut required);
    collect_required(after, active.base_set, &mut required);
    for constraint in required {
        if !covers(active, &constraint) {
            return Err(VerifyFailure::MissingDomainGuard(constraint));
        }
    }
    Ok(())
}

fn collect_required(expr: &Expr, base_set: BaseSet, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(base, exponent) => {
            if let Expr::Int(power) = exponent.as_ref()
                && power.is_negative()
                && !base.free_symbols().is_empty()
            {
                out.insert(Constraint::NonZero(base.as_ref().clone()));
            }
            collect_required(base, base_set, out);
            collect_required(exponent, base_set, out);
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            if base_set == BaseSet::Real && args.len() == 1 && !args[0].free_symbols().is_empty() {
                out.insert(Constraint::NonNegative(args[0].clone()));
            }
            for arg in args {
                collect_required(arg, base_set, out);
            }
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            for item in items {
                collect_required(item, base_set, out);
            }
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_required(arg, base_set, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_required(left, base_set, out);
            collect_required(right, base_set, out);
        }
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => {}
    }
}

fn covers(active: &Domain, needed: &Constraint) -> bool {
    for present in &active.constraints {
        if same_constraint(present, needed) {
            return true;
        }
        if let Constraint::Positive(expr) = present
            && let Constraint::NonZero(target) | Constraint::NonNegative(target) = needed
            && eval::equivalent(expr, target)
        {
            return true;
        }
        if let Constraint::Negative(expr) = present
            && let Constraint::NonZero(target) = needed
            && eval::equivalent(expr, target)
        {
            return true;
        }
    }
    false
}

fn same_constraint(left: &Constraint, right: &Constraint) -> bool {
    match (left, right) {
        (Constraint::NonZero(a), Constraint::NonZero(b))
        | (Constraint::NonNegative(a), Constraint::NonNegative(b))
        | (Constraint::Positive(a), Constraint::Positive(b))
        | (Constraint::Negative(a), Constraint::Negative(b))
        | (Constraint::Zero(a), Constraint::Zero(b)) => eval::equivalent(a, b),
        _ => false,
    }
}
