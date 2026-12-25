//! Independent derivation of domain guards from `before` and `after`.
//! The checker never trusts a rule's `domain_add`: it derives and checks guards.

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
    super::domain_check_imply::covers_set(active, &required)
}
/// A complete real solution cannot assume any extra restrictions on its input.
pub(super) fn intrinsic_only(active: &Domain, problem: &Expr) -> bool {
    if active.base_set != BaseSet::Real {
        return false;
    }
    let mut intrinsic = Domain::real();
    collect_required(problem, BaseSet::Real, &mut intrinsic.constraints);
    super::domain_check_imply::covers_set(&intrinsic, &active.constraints).is_ok()
}
/// Collects every domain guard required by `expr`.
pub(crate) fn collect_required(expr: &Expr, base_set: BaseSet, out: &mut BTreeSet<Constraint>) {
    collect_required_in(expr, base_set, None, out);
}

pub(crate) fn collect_required_with_int_var(
    expr: &Expr,
    base_set: BaseSet,
    int_var: Option<&crate::ast::SymbolId>,
    out: &mut BTreeSet<Constraint>,
) {
    collect_required_in(expr, base_set, int_var, out);
}

fn collect_required_in(
    expr: &Expr,
    base_set: BaseSet,
    int_var: Option<&crate::ast::SymbolId>,
    out: &mut BTreeSet<Constraint>,
) {
    match expr {
        Expr::Pow(base, exponent) => {
            power_required(base, exponent, base_set, int_var, out);
            collect_required_in(base, base_set, int_var, out);
            collect_required_in(exponent, base_set, int_var, out);
        }
        Expr::Func(kind, args) => {
            function_required(kind, args, base_set, out);
            for arg in args {
                collect_required_in(arg, base_set, int_var, out);
            }
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            for item in items {
                collect_required_in(item, base_set, int_var, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_required_in(left, base_set, int_var, out);
            collect_required_in(right, base_set, int_var, out);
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
fn is_integer_index_expr(expr: &Expr, var: &crate::ast::SymbolId) -> bool {
    match expr {
        Expr::Int(_) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            !items.is_empty() && items.iter().all(|item| is_integer_index_expr(item, var))
        }
        _ => false,
    }
}
fn power_required(
    base: &Expr,
    exponent: &Expr,
    base_set: BaseSet,
    int_var: Option<&crate::ast::SymbolId>,
    out: &mut BTreeSet<Constraint>,
) {
    let symbolic = !base.free_symbols().is_empty();
    let real_like = matches!(base_set, BaseSet::Real | BaseSet::Integer);
    let Some(power) = exact_eval::constant_rational(exponent) else {
        let int_indexed = int_var.is_some_and(|v| is_integer_index_expr(exponent, v));
        let needs_pos = real_like
            && !int_indexed
            && if symbolic {
                symbolic_exponent_needs_positive(exponent, base)
            } else {
                !matches!(exponent, Expr::Const(MathConst::Infinity))
                    && !const_is_positive(base)
                    && !(exact_eval::constant_expr_value(base).is_some_and(|v| v.is_zero())
                        && exact_eval::is_provably_positive_const(exponent))
            };
        if needs_pos {
            out.insert(Constraint::Positive(base.clone()));
        }
        return;
    };
    if (power.is_negative() || power.is_zero())
        && (symbolic || !const_is_nonzero_in(base, base_set))
    {
        out.insert(Constraint::NonZero(base.clone()));
    }
    if real_like
        && power
            .denom()
            .checked_rem_euclid(&crate::num::Int::from_i64(2))
            .is_ok_and(|rem| rem.is_zero())
        && (symbolic || !const_is_nonnegative(base))
    {
        out.insert(Constraint::NonNegative(base.clone()));
    }
}

fn const_is_nonzero_in(expr: &Expr, base_set: BaseSet) -> bool {
    if base_set == BaseSet::Complex {
        return super::complex_verify_core::is_provably_nonzero(expr);
    }
    exact_eval::constant_expr_value(expr).is_some_and(|value| !value.is_zero())
        || exact_eval::is_provably_positive_const(expr)
        || is_nonneg_int_factorial(expr)
        || super::domain_filter_log_ext::is_interval_nonzero(expr)
        || super::matrix_verify_vector_compound::nonzero_norm_product(expr)
}

fn is_nonneg_int_factorial(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Factorial, args) if args.len() == 1
        && exact_eval::constant_rational(&args[0]).is_some_and(|r| r.is_integer() && !r.is_negative()))
}

fn const_is_positive(expr: &Expr) -> bool {
    exact_eval::is_provably_positive_const(expr)
        || exact_eval::constant_expr_value(expr)
            .is_some_and(|value| surd_sign(&value) == Some(Ordering::Greater))
}

fn const_is_nonnegative(expr: &Expr) -> bool {
    exact_eval::is_provably_non_negative_const(expr)
        || exact_eval::constant_expr_value(expr)
            .is_some_and(|value| surd_sign(&value).is_some_and(|sign| sign != Ordering::Less))
}

fn symbolic_exponent_needs_positive(exponent: &Expr, base: &Expr) -> bool {
    match exponent {
        Expr::Symbol(_) => base == exponent || !base.free_symbols().is_empty(),
        _ => true,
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
                && (!argument.free_symbols().is_empty() || !const_is_nonnegative(argument))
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
        FuncKind::Mixed => {
            if let [_, _, den] = args {
                out.insert(Constraint::NonZero(den.clone()));
            }
        }
        _ => {}
    }
}
fn root_required(args: &[Expr], out: &mut BTreeSet<Constraint>) {
    let [degree, radicand] = args else {
        return;
    };
    let even = exact_eval::constant_rational(degree)
        .and_then(|value| value.is_integer().then(|| value.numer().to_i64()).flatten())
        .is_none_or(|value| value < 2 || value % 2 == 0);
    if even && (!radicand.free_symbols().is_empty() || !const_is_nonnegative(radicand)) {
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
    if matches!(base, Expr::Const(MathConst::E | MathConst::Pi)) {
        return;
    }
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
        Expr::Int(v) => v.is_positive(),
        Expr::Rat(v) => v.is_positive(),
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        _ => {
            eval::constant_value(expr).is_some_and(|v| surd_sign(&v) == Some(Ordering::Greater))
                || exact_eval::is_provably_positive_const(expr)
        }
    }
}
pub(crate) fn constraint_kind_implies(
    present: &Constraint,
    needed: &Constraint,
    exprs_equal: bool,
) -> bool {
    use Constraint::{Negative, NonNegative, NonZero, Positive, Zero};
    exprs_equal
        && matches!(
            (present, needed),
            (NonZero(_), NonZero(_))
                | (NonNegative(_), NonNegative(_))
                | (Positive(_), Positive(_) | NonZero(_) | NonNegative(_))
                | (Negative(_), Negative(_) | NonZero(_))
                | (Zero(_), Zero(_))
        )
}
fn constraint_expr(c: &Constraint) -> &Expr {
    match c {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    }
}
pub(crate) fn covers(active: &Domain, needed: &Constraint) -> bool {
    let direct = active.constraints.iter().any(|present| {
        let eq = constraint_expr(present) == constraint_expr(needed)
            || eval::eval_diff_is_zero_in(
                constraint_expr(present),
                constraint_expr(needed),
                active.base_set,
            );
        constraint_kind_implies(present, needed, eq)
    });
    direct
        || super::domain_check_m3::sym_covers(active, needed)
        || (active.base_set == BaseSet::Real
            && matches!(needed, Constraint::NonZero(t) if sturm::expr_has_no_real_roots(t)))
}
/// Returns `Ok` when `expr` is a provably positive constant or guarded.
pub(crate) fn require_positive(active: &Domain, expr: &Expr) -> Result<(), VerifyFailure> {
    if let Some(value) = exact_eval::constant_expr_value(expr)
        && value.sign_real().ok() == Some(Ordering::Greater)
    {
        return Ok(());
    }
    let mut required = BTreeSet::new();
    required.insert(Constraint::Positive(expr.clone()));
    super::domain_check_imply::covers_set(active, &required)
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
    if eval::eval_diff_is_zero(&left, &right) {
        return true;
    }
    let residual = Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]);
    exact_eval::constant_expr_value(&residual) == Some(eval::zero_surd())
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
        let symbols = constraint_expr(constraint).free_symbols();
        if !symbols.is_empty() && !symbols.contains(var) {
            if required.contains(constraint) && !covers(domain, constraint) {
                return Some(constraint.clone());
            }
            continue;
        }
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
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && matches!(kind, 0..=2)
    {
        let inner = match kind {
            1 => Constraint::NonNegative(args[0].clone()),
            _ => Constraint::Positive(args[0].clone()),
        };
        return constraint_holds(&inner, var, point);
    }
    let sign = if let Some(value) = exact_eval::eval_at_point(expr, var, point) {
        let Some(s) = surd_sign(&value) else {
            return false;
        };
        s
    } else if let Expr::Pow(base, exp) = expr
        && pow_positive_at(base, exp, var, point)
    {
        Ordering::Greater
    } else if let Some(s) = super::exact_log_sum_sign(&substitute_expr(expr, var, &point.to_expr()))
    {
        s
    } else if super::exp_subst_eval::const_exp_product_positive(&substitute_expr(
        expr,
        var,
        &point.to_expr(),
    )) {
        Ordering::Greater
    } else {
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
fn pow_positive_at(base: &Expr, exp: &Expr, var: &crate::ast::SymbolId, point: &QuadSurd) -> bool {
    let base_pos = known_positive(base)
        || exact_eval::eval_at_point(base, var, point)
            .and_then(|v| surd_sign(&v))
            .is_some_and(|s| s == Ordering::Greater);
    if !base_pos || matches!(exp, Expr::Const(MathConst::I | MathConst::Infinity)) {
        return false;
    }
    if exact_eval::eval_at_point(exp, var, point).is_some() {
        return true;
    }
    let mut req = BTreeSet::new();
    collect_required(exp, BaseSet::Real, &mut req);
    !req.is_empty() && req.iter().all(|c| constraint_holds(c, var, point))
}
