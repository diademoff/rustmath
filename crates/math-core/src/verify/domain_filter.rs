//! Domain filtering and implication certificates for M2 verification.

use super::filter_cert::{
    abs_reduction, completeness_failure, matches_expected, provably_non_negative,
};
use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, eval, exact_eval, interval_scan, rational_eval};
use crate::ast::{Answer, Expr, FuncKind, InjectiveKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Int;

pub(crate) fn rel_parts(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}
fn after_is(step: &Expr, expected_left: &Expr, expected_right: &Expr) -> bool {
    matches!(step, Expr::Rel(RelOp::Eq, left, right)
        if eval::equivalent(left, expected_left) && eval::equivalent(right, expected_right))
}

pub(crate) fn check_implication_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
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
    if sqrt_reduction(l1, r1, &target) || sqrt_reduction(r1, l1, &target) {
        return true;
    }
    if let Some((first, second)) = interval_scan::sqrt_sum(l1) {
        return matches_expected(&target, &interval_scan::sqrt_sum_square(first, second, r1));
    }
    if abs_reduction(l1, r1, &target) {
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
fn sqrt_reduction(sqrt_side: &Expr, other: &Expr, target: &Expr) -> bool {
    let Some(argument) = sqrt_argument(sqrt_side) else {
        return false;
    };
    let expected = difference_expr(argument, &Expr::pow(other.clone(), Expr::int(2)));
    matches_expected(target, &expected)
}

fn require(condition: bool) -> Option<VerifyFailure> {
    (!condition).then_some(VerifyFailure::NonZeroResidual)
}
fn sqrt_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => args.first(),
        _ => None,
    }
}

pub(crate) fn check_apply_injective(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    kind: InjectiveKind,
) -> Option<VerifyFailure> {
    match kind {
        InjectiveKind::ExpSameBase => exp_same_base(step),
        InjectiveKind::ExpTakeLog => exp_take_log(ctx, step),
        InjectiveKind::LogSameBase => log_same_base(ctx, step),
        InjectiveKind::LogLift => log_lift(ctx, step),
        InjectiveKind::OddRoot => odd_root(step),
    }
}
fn exp_same_base(step: &crate::ast::Step) -> Option<VerifyFailure> {
    let (RelOp::Eq, left, right) = rel_parts(&step.before)? else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Expr::Pow(base, first) = left else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !exact_eval::valid_exp_base(base) {
        return Some(VerifyFailure::FactorNotProvablyNonZero(
            base.as_ref().clone(),
        ));
    }
    if let Expr::Pow(other, second) = right {
        if !exact_eval::valid_exp_base(other) {
            return Some(VerifyFailure::NonZeroResidual);
        }
        if eval::equivalent(base, other) {
            return require(after_is(&step.after, first, second));
        }
        let (Some(first_value), Some(second_value)) = (
            exact_eval::constant_expr_value(base),
            exact_eval::constant_expr_value(other),
        ) else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        let Some(log) = exact_eval::log_value(&second_value, &first_value) else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        let expected = Expr::mul(vec![log.to_expr(), (**second).clone()]);
        return require(after_is(&step.after, first, &expected));
    }
    if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)) {
        let expected = if exact_eval::constant_expr_value(right) == Some(eval::one_surd()) {
            Expr::int(0)
        } else if right == &Expr::Const(crate::ast::MathConst::E) {
            Expr::int(1)
        } else {
            return Some(VerifyFailure::NonZeroResidual);
        };
        return require(after_is(&step.after, first, &expected));
    }
    let (Some(value), Some(base_value)) = (
        exact_eval::constant_expr_value(right),
        exact_eval::constant_expr_value(base),
    ) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some(log) = exact_eval::log_value(&value, &base_value) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    require(after_is(&step.after, first, &log.to_expr()))
}

fn exp_take_log(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let (RelOp::Eq, left, right) = rel_parts(&step.before)? else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Expr::Pow(base, exponent) = left else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !exact_eval::valid_exp_base(base) {
        return Some(VerifyFailure::FactorNotProvablyNonZero(
            base.as_ref().clone(),
        ));
    }
    if let Err(failure) = domain_check::require_positive(ctx.active_domain, right) {
        return Some(failure);
    }
    let Some((RelOp::Eq, after_left, after_right)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !eval::equivalent(after_left, exponent) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    let candidates: Vec<Expr> = if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)) {
        vec![
            Expr::ln(right.clone()),
            Expr::log(right.clone(), base.as_ref().clone()),
        ]
    } else if matches!(base.as_ref(), Expr::Int(value) if *value == Int::from_u64(10)) {
        vec![
            Expr::log10(right.clone()),
            Expr::log(right.clone(), base.as_ref().clone()),
        ]
    } else {
        vec![Expr::log(right.clone(), base.as_ref().clone())]
    };
    if candidates
        .iter()
        .any(|candidate| eval::equivalent(after_right, candidate))
    {
        return None;
    }
    let exact = exact_eval::constant_expr_value(right)
        .zip(exact_eval::constant_expr_value(base))
        .zip(exact_eval::constant_expr_value(after_right))
        .and_then(|((argument, base), found)| {
            (exact_eval::log_value(&argument, &base)? == found).then_some(())
        });
    require(exact.is_some())
}
fn log_operands(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Ln, args) => args
            .first()
            .map(|arg| (arg, Expr::constant(crate::ast::MathConst::E))),
        Expr::Func(FuncKind::Log10, args) => args.first().map(|arg| (arg, Expr::int(10))),
        _ => None,
    }
}
fn log_same_base(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let (RelOp::Eq, left, right) = rel_parts(&step.before)? else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let (Some((first_arg, first_base)), Some((second_arg, second_base))) =
        (log_operands(left), log_operands(right))
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !eval::equivalent(&first_base, &second_base) || !exact_eval::valid_exp_base(&first_base) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    for argument in [first_arg, second_arg] {
        if let Err(failure) = domain_check::require_positive(ctx.active_domain, argument) {
            return Some(failure);
        }
    }
    require(after_is(&step.after, first_arg, second_arg))
}
fn log_lift(ctx: &VerificationContext<'_>, step: &crate::ast::Step) -> Option<VerifyFailure> {
    let (RelOp::Eq, left, right) = rel_parts(&step.before)? else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((argument, base)) = log_operands(left) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if !exact_eval::valid_exp_base(&base) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    if let Err(failure) = domain_check::require_positive(ctx.active_domain, argument) {
        return Some(failure);
    }
    let lifted = Expr::pow(base, right.clone());
    require(after_is(&step.after, argument, &lifted))
}
fn odd_root(step: &crate::ast::Step) -> Option<VerifyFailure> {
    let (RelOp::Eq, left, right) = rel_parts(&step.before)? else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Expr::Pow(base, exponent) = left
        && let Some(degree) = exact_eval::as_int(exponent).and_then(|value| value.to_i64())
        && degree >= 3
        && degree % 2 == 1
    {
        let expected = Expr::root(Expr::int(degree), right.clone());
        return require(after_is(&step.after, base, &expected));
    }
    if let Expr::Func(FuncKind::Root, args) = left
        && let [degree, radicand] = args.as_slice()
        && let Some(value) = exact_eval::as_int(degree).and_then(|value| value.to_i64())
        && value >= 3
        && value % 2 == 1
    {
        let expected = Expr::pow(right.clone(), Expr::int(value));
        return require(after_is(&step.after, radicand, &expected));
    }
    Some(VerifyFailure::NonZeroResidual)
}
pub(crate) fn check_domain_filter(
    ctx: &VerificationContext<'_>,
    step: &Step,
    discarded: &[Expr],
) -> Option<VerifyFailure> {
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
fn root_zero(ctx: &VerificationContext<'_>, var: &SymbolId, root: &Expr) -> bool {
    if domain_check::substituted_residual_is_zero(ctx.original_problem, var, root) {
        return true;
    }
    exact_eval::constant_expr_value(root).is_some_and(|value| {
        exact_eval::eval_at_point(ctx.original_problem, var, &value) == Some(eval::zero_surd())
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
