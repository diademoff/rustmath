//! Domain filtering and implication certificates for M2 verification.

use super::domain_filter_log::substituted_log_residual_is_zero;
use super::filter_cert::{
    abs_reduction, completeness_failure, matches_expected, provably_non_negative,
};
use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, eval, exact_eval, interval_scan, rational_eval};
use crate::ast::{Answer, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;

pub(crate) use super::domain_filter_sym::check_apply_injective;

pub(crate) fn rel_parts(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}
pub(super) fn after_is(step: &Expr, expected_left: &Expr, expected_right: &Expr) -> bool {
    matches!(step, Expr::Rel(RelOp::Eq, left, right)
        if eval::equivalent(left, expected_left) && eval::equivalent(right, expected_right))
}

pub(crate) fn check_implication_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    if let Some(ok) = super::equation_coordinates::implication(ctx, step) {
        return (!ok).then_some(VerifyFailure::NonZeroResidual);
    }
    let Some((before_op, before_left, before_right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((after_op, after_left, after_right)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let passed = if before_op == RelOp::Eq && after_op == RelOp::Eq {
        implication_equation(before_left, before_right, after_left, after_right)
    } else {
        implication_inequality(
            ctx,
            before_op,
            before_left,
            before_right,
            after_op,
            after_left,
            after_right,
        )
    };
    (!passed).then_some(VerifyFailure::NonZeroResidual)
}
fn implication_equation(l1: &Expr, r1: &Expr, l2: &Expr, r2: &Expr) -> bool {
    if rational_eval::numerators_equal((l1, r1), (l2, r2)) {
        return true;
    }
    let target = difference_expr(l2, r2);
    if sqrt_reduction(l1, r1, &target)
        || sqrt_reduction(r1, l1, &target)
        || squared_sqrt_reduction(l1, r1, &target)
    {
        return true;
    }
    if let Some((first, second)) = signed_scaled_sqrt_sum(l1)
        && matches_expected(
            &target,
            &interval_scan::sqrt_sum_square(&first, &second, r1),
        )
    {
        return true;
    }
    if let Some((first, second)) = signed_scaled_sqrt_sum(r1)
        && matches_expected(
            &target,
            &interval_scan::sqrt_sum_square(&first, &second, l1),
        )
    {
        return true;
    }
    if let Some(expected) = isolated_sqrt_sum(l1, r1)
        && matches_expected(&target, &expected)
    {
        return true;
    }
    if let Some(expected) = isolated_sqrt_sum(r1, l1)
        && matches_expected(&target, &expected)
    {
        return true;
    }
    if abs_reduction(l1, r1, &target) || super::radical_imply::check(l1, r1, &target) {
        return true;
    }
    (2..=8).any(|power| {
        let expected = difference_expr(
            &Expr::pow(l1.clone(), Expr::int(power)),
            &Expr::pow(r1.clone(), Expr::int(power)),
        );
        matches_expected(&target, &expected)
    })
}

fn implication_inequality(
    ctx: &VerificationContext<'_>,
    before_op: RelOp,
    l1: &Expr,
    r1: &Expr,
    after_op: RelOp,
    l2: &Expr,
    r2: &Expr,
) -> bool {
    if before_op == RelOp::Eq || after_op != before_op {
        return false;
    }
    if !matches!(before_op, RelOp::Lt | RelOp::Le) && !provably_non_negative(ctx, r1) {
        return false;
    }
    let Some(argument) = sqrt_argument(l1) else {
        return false;
    };
    eval::equivalent(l2, argument) && eval::equivalent(r2, &Expr::pow(r1.clone(), Expr::int(2)))
}
fn squared_sqrt_reduction(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    let mut changed = false;
    let rl = replace_even_sqrt_pow(l1, &mut changed);
    let rr = replace_even_sqrt_pow(r1, &mut changed);
    changed && matches_expected(target, &difference_expr(&rl, &rr))
}

fn replace_even_sqrt_pow(expr: &Expr, changed: &mut bool) -> Expr {
    match expr {
        Expr::Pow(base, exp) => {
            if let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
                && let [u] = args.as_slice()
                && let Expr::Int(v) = exp.as_ref()
                && let Some(n) = v.to_i64()
                && n >= 2
                && n % 2 == 0
            {
                *changed = true;
                let inner = replace_even_sqrt_pow(u, changed);
                let half = n / 2;
                return if half == 1 {
                    inner
                } else {
                    Expr::pow(inner, Expr::int(half))
                };
            }
            Expr::pow(
                replace_even_sqrt_pow(base, changed),
                replace_even_sqrt_pow(exp, changed),
            )
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| replace_even_sqrt_pow(i, changed))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| replace_even_sqrt_pow(i, changed))
                .collect(),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| replace_even_sqrt_pow(a, changed))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn sqrt_reduction(sqrt_side: &Expr, other: &Expr, target: &Expr) -> bool {
    if let Some(argument) = sqrt_argument(sqrt_side) {
        if let Some(other_arg) = sqrt_argument(other)
            && matches_expected(target, &difference_expr(argument, other_arg))
        {
            return true;
        }
        let expected = difference_expr(argument, &Expr::pow(other.clone(), Expr::int(2)));
        if matches_expected(target, &expected) {
            return true;
        }
    }
    let Some((radicand, rhs)) = interval_scan::isolated_single_sqrt(sqrt_side, other) else {
        return false;
    };
    let expected = difference_expr(&radicand, &Expr::pow(rhs, Expr::int(2)));
    matches_expected(target, &expected)
}

/// Squared target for an isolated form `sqrt(A) = C +- c*sqrt(B)`.
fn isolated_sqrt_sum(sqrt_side: &Expr, other: &Expr) -> Option<Expr> {
    let argument = signed_scaled_sqrt_radicand(sqrt_side)?;
    let Expr::Add(items) = other else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    let (radicand, constant) = match (
        signed_scaled_sqrt_radicand(first),
        signed_scaled_sqrt_radicand(second),
    ) {
        (Some(radicand), None) if second.free_symbols().is_empty() => (radicand, second),
        (None, Some(radicand)) if first.free_symbols().is_empty() => (radicand, first),
        _ => return None,
    };
    Some(interval_scan::sqrt_sum_square(
        &argument, &radicand, constant,
    ))
}

pub(super) fn require(condition: bool) -> Option<VerifyFailure> {
    (!condition).then_some(VerifyFailure::NonZeroResidual)
}
fn sqrt_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => args.first(),
        _ => None,
    }
}

/// Extracts effective squared radicands `(A, B)` for `±c1*sqrt(p) ± c2*sqrt(q)` or `sqrt(c)*sqrt(p) ± sqrt(q)`.
fn signed_scaled_sqrt_sum(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    Some((
        signed_scaled_sqrt_radicand(first)?,
        signed_scaled_sqrt_radicand(second)?,
    ))
}

fn signed_scaled_sqrt_radicand(expr: &Expr) -> Option<Expr> {
    if let Some(arg) = sqrt_argument(expr) {
        return Some(arg.clone());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut factors = Vec::new();
    let mut saw_sqrt = false;
    for item in items {
        if let Some(arg) = sqrt_argument(item) {
            saw_sqrt = true;
            factors.push(arg.clone());
        } else {
            let val = exact_eval::constant_rational(item)?;
            let sq = val.checked_mul(&val).ok()?;
            if !sq.is_one() {
                factors.push(Expr::Rat(sq));
            }
        }
    }
    if !saw_sqrt || factors.is_empty() {
        return None;
    }
    Some(if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    })
}

pub(crate) fn check_domain_filter(
    ctx: &VerificationContext<'_>,
    step: &Step,
    discarded: &[Expr],
) -> Option<VerifyFailure> {
    if let Some(result) = super::equation_coordinates::filter(ctx, step, discarded) {
        return result;
    }
    let Some(Answer::RootSet {
        roots,
        completeness,
    }) = ctx.answer
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if roots.is_empty() {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        return check_complex_domain_filter(ctx, &var, roots, discarded);
    }
    for root in roots {
        if let Some(failure) = kept_root_failure(ctx, &var, &root.expr) {
            return Some(failure);
        }
    }
    for candidate in discarded {
        if candidate_is_valid(ctx, &var, candidate) {
            return Some(VerifyFailure::ValidRootDiscarded(candidate.clone()));
        }
    }
    completeness_failure(ctx, step, &var, roots, discarded, *completeness)
}

fn check_complex_domain_filter(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[crate::ast::Root],
    discarded: &[Expr],
) -> Option<VerifyFailure> {
    if let Some(failure) = super::root_check::check_roots(ctx, var, roots) {
        return Some(failure);
    }
    for candidate in discarded {
        if super::root_check::complex_nonzero_guard(ctx, var, candidate).is_none()
            && super::complex_verify::check_complex_root(ctx.original_problem, var, candidate)
        {
            return Some(VerifyFailure::ValidRootDiscarded(candidate.clone()));
        }
    }
    super::root_check::check_complex_completeness(ctx, var, roots)
}
fn root_zero(ctx: &VerificationContext<'_>, var: &SymbolId, root: &Expr) -> bool {
    if super::root_check::radical_zero(ctx, var, root)
        || domain_check::substituted_residual_is_zero(ctx.original_problem, var, root)
    {
        return true;
    }
    if substituted_log_residual_is_zero(ctx, var, root) {
        return true;
    }
    exact_eval::constant_expr_value(root).is_some_and(|value| {
        if exact_eval::eval_at_point(ctx.original_problem, var, &value) == Some(eval::zero_surd()) {
            return true;
        }
        rel_parts(ctx.original_problem).is_some_and(|(op, l, r)| {
            op == RelOp::Eq
                && super::radical_empty::satisfies_at_surd(l, r, var, &value) == Some(true)
        })
    })
}
fn root_domain_ok(ctx: &VerificationContext<'_>, var: &SymbolId, root: &Expr) -> bool {
    match exact_eval::constant_expr_value(root) {
        Some(value) => domain_holds(ctx, var, &value),
        None => {
            if domain_check::has_no_domain_guards(ctx.active_domain, ctx.original_problem) {
                return true;
            }
            symbolic_domain_holds(ctx, var, root)
        }
    }
}
fn symbolic_domain_holds(ctx: &VerificationContext<'_>, var: &SymbolId, root: &Expr) -> bool {
    let mut required = std::collections::BTreeSet::new();
    domain_check::collect_required(
        ctx.original_problem,
        ctx.active_domain.base_set,
        &mut required,
    );
    ctx.active_domain
        .constraints
        .iter()
        .chain(required.iter())
        .all(|constraint| match constraint {
            crate::ast::Constraint::Positive(arg) => {
                let substituted = domain_check::substitute_expr(arg, var, root);
                exact_eval::is_provably_positive_const(&substituted)
                    || super::exp_subst_eval::const_exp_product_positive(&substituted)
                    || super::domain_filter_log_quad::is_quad_sqrt_positive(arg, var, root)
            }
            crate::ast::Constraint::NonZero(arg) => {
                let substituted = domain_check::substitute_expr(arg, var, root);
                if eval::eval_diff_is_zero(&substituted, &Expr::int(0)) {
                    return false;
                }
                exact_eval::is_provably_positive_const(&substituted)
                    || super::exp_subst_eval::const_exp_product_positive(&substituted)
                    || exact_eval::is_provably_positive_const(&Expr::mul(vec![
                        Expr::int(-1),
                        substituted.clone(),
                    ]))
                    || exact_eval::constant_expr_value(&substituted)
                        .is_some_and(|value| !value.is_zero())
                    || (super::root_check::radical_divisor(root).is_some_and(|div| {
                        crate::poly::unipoly::UniPoly::from_expr(arg, var)
                            .ok()
                            .flatten()
                            .and_then(|p| p.checked_gcd(&div).ok())
                            .is_some_and(|g| g.degree() == Some(0))
                    }))
                    || ctx
                        .active_domain
                        .constraints
                        .iter()
                        .any(|guard| match guard {
                            crate::ast::Constraint::NonZero(expr)
                            | crate::ast::Constraint::Positive(expr)
                            | crate::ast::Constraint::Negative(expr) => {
                                eval::equivalent(expr, &substituted)
                            }
                            _ => false,
                        })
            }
            crate::ast::Constraint::NonNegative(arg) => {
                let substituted = domain_check::substitute_expr(arg, var, root);
                exact_eval::is_provably_non_negative_const(&substituted)
                    || eval::eval_diff_is_zero(&substituted, &Expr::int(0))
            }
            _ => false,
        })
}
fn candidate_is_valid(ctx: &VerificationContext<'_>, var: &SymbolId, candidate: &Expr) -> bool {
    root_zero(ctx, var, candidate) && root_domain_ok(ctx, var, candidate)
}
fn kept_root_failure(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    root: &Expr,
) -> Option<VerifyFailure> {
    if !root_zero(ctx, var, root) {
        return Some(VerifyFailure::ExtraneousRootKept(root.clone()));
    }
    match exact_eval::constant_expr_value(root) {
        Some(value) => {
            domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, &value)
                .map(VerifyFailure::MissingDomainGuard)
        }
        None => (!root_domain_ok(ctx, var, root)).then(|| VerifyFailure::InvalidRoot(root.clone())),
    }
}
fn domain_holds(ctx: &VerificationContext<'_>, var: &SymbolId, point: &QuadSurd) -> bool {
    domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, point).is_none()
}
