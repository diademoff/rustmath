//! Independent derivation of domain guards from `before` and `after`.
//!
//! The checker never trusts a rule's `domain_add` metadata: it walks both
//! sides of a step, derives every needed nonzero/non-negative condition and
//! rejects the step when the active domain does not cover it.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::{eval, exact_eval, sturm};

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

/// Collects every domain guard required by `expr`.
pub(crate) fn collect_required(expr: &Expr, base_set: BaseSet, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(base, exponent) => {
            power_required(base, exponent, base_set, out);
            collect_required(base, base_set, out);
            collect_required(exponent, base_set, out);
        }
        Expr::Func(kind, args) => {
            function_required(kind, args, base_set, out);
            for arg in args {
                collect_required(arg, base_set, out);
            }
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            for item in items {
                collect_required(item, base_set, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_required(left, base_set, out);
            collect_required(right, base_set, out);
        }
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => {}
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            super::domain_check_m3::collect_calculus(expr, base_set, out);
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => {
            super::domain_check_m3::collect_m4(expr, base_set, out);
        }
    }
}
fn power_required(base: &Expr, exponent: &Expr, base_set: BaseSet, out: &mut BTreeSet<Constraint>) {
    let symbolic = !base.free_symbols().is_empty();
    match exponent {
        Expr::Int(power) if power.is_negative() && symbolic => {
            out.insert(Constraint::NonZero(base.clone()));
        }
        Expr::Rat(value) if matches!(base_set, BaseSet::Real | BaseSet::Integer) => {
            let even_denominator = value.denom().to_i64().is_some_and(|denom| denom % 2 == 0);
            if symbolic && even_denominator {
                out.insert(Constraint::NonNegative(base.clone()));
            }
            if symbolic && value.is_negative() {
                out.insert(Constraint::NonZero(base.clone()));
            }
        }
        _ => {}
    }
}
fn function_required(
    kind: &FuncKind,
    args: &[Expr],
    base_set: BaseSet,
    out: &mut BTreeSet<Constraint>,
) {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return;
    }
    if super::domain_check_m3::function_required(kind, args, base_set, out) {
        return;
    }
    match kind {
        FuncKind::Sqrt => {
            if let [argument] = args
                && !argument.free_symbols().is_empty()
            {
                out.insert(Constraint::NonNegative(argument.clone()));
            }
        }
        FuncKind::Root => root_required(args, out),
        FuncKind::Ln | FuncKind::Log10 => {
            if let [argument] = args {
                insert_positive(argument, out);
            }
        }
        FuncKind::Log => {
            if let [argument, base] = args {
                insert_positive(argument, out);
                require_log_base(base, out);
            }
        }
        FuncKind::Abs => {}
        _ => {}
    }
}
fn root_required(args: &[Expr], out: &mut BTreeSet<Constraint>) {
    let [degree, radicand] = args else {
        return;
    };
    let even = match degree {
        Expr::Int(value) => value.to_i64().is_none_or(|n| n < 2 || n % 2 == 0),
        _ => true,
    };
    if even && !radicand.free_symbols().is_empty() {
        out.insert(Constraint::NonNegative(radicand.clone()));
    }
}
fn insert_positive(argument: &Expr, out: &mut BTreeSet<Constraint>) {
    if argument.free_symbols().is_empty() && known_positive(argument) {
        return;
    }
    out.insert(Constraint::Positive(argument.clone()));
}
fn require_log_base(base: &Expr, out: &mut BTreeSet<Constraint>) {
    if !base.free_symbols().is_empty() {
        out.insert(Constraint::Positive(base.clone()));
        out.insert(Constraint::NonZero(minus_one(base)));
        return;
    }
    let Some(value) = eval::constant_value(base) else {
        out.insert(Constraint::Positive(base.clone()));
        out.insert(Constraint::NonZero(minus_one(base)));
        return;
    };
    let sign = value.sign_real().ok();
    if sign != Some(Ordering::Greater) {
        out.insert(Constraint::Positive(base.clone()));
    }
    if value == eval::one_surd() {
        out.insert(Constraint::NonZero(minus_one(base)));
    }
}
fn minus_one(expr: &Expr) -> Expr {
    Expr::add(vec![expr.clone(), Expr::int(-1)])
}
fn known_positive(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_positive(),
        Expr::Rat(value) => value.is_positive(),
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        _ => eval::constant_value(expr)
            .is_some_and(|value| matches!(surd_sign(&value), Some(Ordering::Greater))),
    }
}
fn covers(active: &Domain, needed: &Constraint) -> bool {
    if active.constraints.iter().any(|present| {
        if same_constraint(present, needed) {
            return true;
        }
        match (present, needed) {
            (
                Constraint::Positive(expr),
                Constraint::NonZero(target) | Constraint::NonNegative(target),
            )
            | (Constraint::Negative(expr), Constraint::NonZero(target)) => {
                eval::equivalent(expr, target)
            }
            _ => false,
        }
    }) {
        return true;
    }
    active.base_set == BaseSet::Real
        && matches!(needed, Constraint::NonZero(target) if sturm::expr_has_no_real_roots(target))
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

/// Returns `Ok` when `expr` is a provably positive constant or guarded.
pub(crate) fn require_positive(active: &Domain, expr: &Expr) -> Result<(), VerifyFailure> {
    if let Some(value) = exact_eval::constant_expr_value(expr)
        && value.sign_real().ok() == Some(Ordering::Greater)
    {
        return Ok(());
    }
    let guarded = active.constraints.iter().any(|constraint| {
        matches!(constraint, Constraint::Positive(inner) if eval::equivalent(inner, expr))
    });
    if guarded {
        Ok(())
    } else {
        Err(VerifyFailure::MissingDomainGuard(Constraint::Positive(
            expr.clone(),
        )))
    }
}

/// Returns true when both the scope and the problem themselves impose no guards.
pub(crate) fn has_no_domain_guards(domain: &Domain, problem: &Expr) -> bool {
    if !domain.constraints.is_empty() {
        return false;
    }
    let mut required = BTreeSet::new();
    collect_required(problem, domain.base_set, &mut required);
    required.is_empty()
}

/// Returns true when substituting `root` into the equation clears it.
pub(crate) fn substituted_residual_is_zero(
    problem: &Expr,
    var: &crate::ast::SymbolId,
    root: &Expr,
) -> bool {
    let Expr::Rel(crate::ast::RelOp::Eq, left, right) = problem else {
        return false;
    };
    let left = substitute(left, var, root, 0);
    let right = substitute(right, var, root, 0);
    eval::eval_diff_is_zero(&left, &right)
}

/// Substitutes `root` for `var` throughout `expr`.
pub(crate) fn substitute_expr(expr: &Expr, var: &crate::ast::SymbolId, root: &Expr) -> Expr {
    substitute(expr, var, root, 0)
}
fn substitute(expr: &Expr, var: &crate::ast::SymbolId, root: &Expr, depth: usize) -> Expr {
    if depth > 128 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if name == var => root.clone(),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, var, root, next),
            substitute(exponent, var, root, next),
        ),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            let items = items
                .iter()
                .map(|item| substitute(item, var, root, next))
                .collect();
            match expr {
                Expr::Mul(_) => Expr::mul(items),
                Expr::Add(_) => Expr::add(items),
                _ => Expr::system(items),
            }
        }
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute(arg, var, root, next))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute(left, var, root, next),
            substitute(right, var, root, next),
        ),
        _ => expr.clone(),
    }
}

/// Returns the first scope or derived guard violated at `point`.
pub(crate) fn violated_constraint(
    domain: &Domain,
    problem: &Expr,
    var: &crate::ast::SymbolId,
    point: &QuadSurd,
) -> Option<Constraint> {
    let mut required = BTreeSet::new();
    collect_required(problem, domain.base_set, &mut required);
    for constraint in domain.constraints.iter().chain(required.iter()) {
        if !constraint_holds(constraint, var, point) {
            return Some(constraint.clone());
        }
    }
    None
}
fn constraint_holds(constraint: &Constraint, var: &crate::ast::SymbolId, point: &QuadSurd) -> bool {
    let (expr, kind) = match constraint {
        Constraint::NonZero(expr) => (expr, 0u8),
        Constraint::NonNegative(expr) => (expr, 1u8),
        Constraint::Positive(expr) => (expr, 2u8),
        Constraint::Negative(expr) => (expr, 3u8),
        Constraint::Zero(expr) => (expr, 4u8),
    };
    let Some(value) = exact_eval::eval_at_point(expr, var, point) else {
        return false;
    };
    let Some(sign) = surd_sign(&value) else {
        return false;
    };
    match kind {
        0 => sign != Ordering::Equal,
        1 => sign != Ordering::Less,
        2 => sign == Ordering::Greater,
        3 => sign == Ordering::Less,
        _ => sign == Ordering::Equal,
    }
}
