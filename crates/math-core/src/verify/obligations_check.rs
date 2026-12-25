//! M1 obligation decision procedures moved out of `obligations`.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Constraint, Expr, MathConst, RelOp, Root, Step, StepKind, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;

use super::chain_equiv::chain_equiv;
use super::obligations::{VerificationContext, target_symbol};
use super::solution::{coefficient, difference_expr, vieta_totals};
use super::tcb_gates::{eq_scale_factor_allowed, root_isolation_shape_ok};
use super::{domain_check, eval, exact_eval, rational_eval::univariate, root_check, sym_surd};

/// Exact algebraic identity of two residuals after canonical reduction.
fn identity_holds(left: &Expr, right: &Expr) -> bool {
    if chain_equiv(left, right) {
        return true;
    }
    let exp_left = super::domain_filter_log_ext::expand_shifted_powers(left);
    let exp_right = super::domain_filter_log_ext::expand_shifted_powers(right);
    (exp_left != *left || exp_right != *right) && chain_equiv(&exp_left, &exp_right)
}

/// Exact constant identity for nested radicals that the polynomial evaluator
/// cannot absorb, such as `sqrt(3 + 2*sqrt(2)) == sqrt(2) + 1`.
fn exact_constant_identity(left: &Expr, right: &Expr) -> bool {
    match (
        exact_eval::constant_expr_value(left),
        exact_eval::constant_expr_value(right),
    ) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

pub(super) fn check_expr_identity(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    if matches!(step.before, Expr::Integral { .. })
        && step.before == step.after
        && super::odd_substitution::split_identity(ctx, step) == Some(false)
    {
        return Some(VerifyFailure::DefiniteIntegralMismatch);
    }
    let relational =
        matches!(step.before, Expr::Rel(_, _, _)) || matches!(step.after, Expr::Rel(_, _, _));
    let base_set = ctx.active_domain.base_set;
    let ok = if base_set == BaseSet::Complex {
        eval::eval_diff_is_zero_in(&step.before, &step.after, base_set)
    } else {
        eval::eval_diff_is_zero(&step.before, &step.after)
            || exact_constant_identity(&step.before, &step.after)
            || super::multisurd::constant_radical_equal(&step.before, &step.after)
            || super::poly_sqrt_equiv::sqrt_poly_square_equal(&step.before, &step.after)
            || (base_set == BaseSet::Real
                && pure_radical_identity(&step.before, &step.after) == Some(true))
            || mixed_power_identity(&step.before, &step.after) == Some(true)
            || super::trig_equiv::equivalent(&step.before, &step.after)
            || super::sym_exp_verify::equivalent_radicals_in_domain(
                &step.before,
                &step.after,
                ctx.active_domain,
            )
            || super::calc_deriv_equiv::equivalent_in_domain(
                &step.before,
                &step.after,
                ctx.active_domain,
            )
    };
    if relational || !ok {
        Some(VerifyFailure::NonZeroResidual)
    } else {
        None
    }
}

pub(super) fn check_eq_add_sub(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    if super::equation_coordinates::proof(ctx, step) == Some(false) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    match (&step.before, &step.after) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            if l1 == l2 && r1 == r2 {
                return None;
            }
            let left = difference_expr(l1, r1);
            let right = difference_expr(l2, r2);
            let ok = if ctx.active_domain.base_set == BaseSet::Complex {
                eval::eval_diff_is_zero_in(&left, &right, BaseSet::Complex)
            } else {
                identity_holds(&left, &right)
                    || super::log_normal::identity_under(&left, &right, ctx.active_domain)
            };
            if ok {
                None
            } else {
                Some(VerifyFailure::NonZeroResidual)
            }
        }
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

pub(super) fn check_eq_scale(
    ctx: &VerificationContext<'_>,
    step: &Step,
    factor: &Expr,
) -> Option<VerifyFailure> {
    if !factor_is_nonzero(ctx, factor) {
        return Some(VerifyFailure::FactorNotProvablyNonZero(factor.clone()));
    }
    match (&step.before, &step.after) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            let left = difference_expr(l1, r1);
            let right = difference_expr(l2, r2);
            let scaled_right = Expr::mul(vec![factor.clone(), right.clone()]);
            let scaled_left = Expr::mul(vec![factor.clone(), left.clone()]);
            let base_set = ctx.active_domain.base_set;
            if eval::eval_diff_is_zero_in(&left, &scaled_right, base_set)
                || eval::eval_diff_is_zero_in(&scaled_left, &right, base_set)
            {
                None
            } else {
                Some(VerifyFailure::NonZeroResidual)
            }
        }
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

fn factor_is_nonzero(ctx: &VerificationContext<'_>, factor: &Expr) -> bool {
    let const_nonzero = match factor {
        Expr::Const(MathConst::Pi | MathConst::E) => Some(true),
        _ => eval::constant_value(factor).map(|value| !value.is_zero()),
    };
    if const_nonzero.is_some() {
        return eq_scale_factor_allowed(const_nonzero, false);
    }
    let needed = Constraint::NonZero(factor.clone());
    let guarded = ctx.active_domain.constraints.iter().any(|c| {
        let same_expr = match c {
            Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
                eval::equivalent(e, factor)
            }
            _ => false,
        };
        domain_check::constraint_kind_implies(c, &needed, same_expr)
    });
    eq_scale_factor_allowed(None, guarded)
}

pub(super) fn check_substitution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::InvalidRoot(step.after.clone()));
    };
    let roots = roots_for(ctx, step, &var);
    if roots.is_empty() {
        return Some(VerifyFailure::InvalidRoot(step.after.clone()));
    }
    root_check::check_roots(ctx, &var, &roots)
}

pub(super) fn check_root_isolation(
    ctx: &VerificationContext<'_>,
    step: &Step,
    degree: u8,
) -> Option<VerifyFailure> {
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(Answer::RootSet { roots, .. }) = ctx.answer else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if ctx.active_domain.base_set == BaseSet::Complex {
        return root_check::complex_root_isolation(ctx, &var, roots, degree);
    }
    let coefficients = eval::equation_residual(ctx.original_problem)
        .ok()
        .flatten()
        .and_then(|poly| univariate(&poly, &var));
    let Some(coefficients) = coefficients else {
        if let Some(result) = radical_root_isolation(ctx, &var, roots, degree) {
            return result;
        }
        return symbolic_root_isolation(ctx, step, &var, roots, degree);
    };
    if let Some(failure) = root_check::check_roots(ctx, &var, roots) {
        return Some(failure);
    }
    match degree {
        1 => check_linear_isolation(step, &coefficients, &var, roots),
        2 => check_quadratic_vieta(&coefficients, roots)
            .and_then(|_| symbolic_root_isolation(ctx, step, &var, roots, degree)),
        3..=6 => symbolic_root_isolation(ctx, step, &var, roots, degree),
        _ => Some(VerifyFailure::VietaMismatch),
    }
}

fn check_linear_isolation(
    step: &Step,
    coefficients: &BTreeMap<u32, QuadSurd>,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if let Some(failure) = check_linear_vieta(coefficients, roots) {
        return Some(failure);
    }
    if step.kind != StepKind::Transform {
        return None;
    }
    let Some(root) = roots.first() else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let expected = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.expr.clone());
    if !chain_equiv(&step.after, &expected) {
        return Some(VerifyFailure::VietaMismatch);
    }
    None
}

/// Certifies one root of `sqrt(R) = C` by squaring under `C >= 0`.
fn radical_root_isolation(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<Option<VerifyFailure>> {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    let (radicand, other) = match (
        super::interval_scan::sqrt_argument(left),
        super::interval_scan::sqrt_argument(right),
    ) {
        (Some(radicand), None) => (radicand, right),
        (None, Some(radicand)) => (radicand, left),
        _ => return None,
    };
    let [root] = roots else {
        return Some(Some(VerifyFailure::VietaMismatch));
    };
    let Some((numer, denom)) = linear_radicand_parts(radicand, var) else {
        return Some(Some(VerifyFailure::VietaMismatch));
    };
    if degree != 1
        || root.multiplicity != 1
        || other.free_symbols().contains(var)
        || !rhs_nonnegative(ctx, other)
        || !linear_squared_has_nonzero_lead(ctx, var, &numer, &denom, other)
    {
        return Some(Some(VerifyFailure::VietaMismatch));
    }
    if !sym_surd::root_satisfies_domain(ctx.active_domain, var, &root.expr) {
        return Some(Some(VerifyFailure::InvalidRoot(root.expr.clone())));
    }
    let denom_at_root = domain_check::substitute_expr(&denom, var, &root.expr);
    if !sym_surd::sym_expr(&denom_at_root)
        .is_some_and(|v| v.b().is_zero() && sym_surd::nonzero(ctx.active_domain, v.a()))
    {
        return Some(Some(VerifyFailure::InvalidRoot(root.expr.clone())));
    }
    let radicand = domain_check::substitute_expr(radicand, var, &root.expr);
    let other = domain_check::substitute_expr(other, var, &root.expr);
    let square = Expr::pow(other, Expr::int(2));
    if !eval::eval_diff_is_zero(&radicand, &square) {
        return Some(Some(VerifyFailure::InvalidRoot(root.expr.clone())));
    }
    Some(None)
}

fn linear_radicand_parts(radicand: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    if let Some(poly) = sym_surd::poly_of(radicand) {
        return (poly.degree_in(var) == 1).then(|| (radicand.clone(), Expr::int(1)));
    }
    let Expr::Mul(items) = radicand else {
        return None;
    };
    let mut numer = Vec::new();
    let mut denom = Vec::new();
    let mut numer_deg = 0u32;
    let mut denom_deg = 0u32;
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
        {
            denom_deg = denom_deg.saturating_add(sym_surd::poly_of(base)?.degree_in(var));
            denom.push((**base).clone());
        } else {
            numer_deg = numer_deg.saturating_add(sym_surd::poly_of(item)?.degree_in(var));
            numer.push(item.clone());
        }
    }
    (numer_deg.max(denom_deg) == 1).then(|| (Expr::mul(numer), Expr::mul(denom)))
}

fn linear_squared_has_nonzero_lead(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    numer: &Expr,
    denom: &Expr,
    other: &Expr,
) -> bool {
    let squared = Expr::rel(
        RelOp::Eq,
        numer.clone(),
        Expr::mul(vec![Expr::pow(other.clone(), Expr::int(2)), denom.clone()]),
    );
    let Some(coeffs) = sym_surd::equation_coeffs(&squared, var) else {
        return false;
    };
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    degree == 1
        && coeffs
            .get(&1)
            .is_some_and(|lead| sym_surd::nonzero(ctx.active_domain, lead))
}

fn rhs_nonnegative(ctx: &VerificationContext<'_>, expr: &Expr) -> bool {
    let Some(poly) = sym_surd::poly_of(expr) else {
        return false;
    };
    matches!(
        sym_surd::sign_of(ctx.active_domain, &poly),
        Some(sym_surd::Sign::Positive | sym_surd::Sign::NonNegative | sym_surd::Sign::Zero)
    )
}

fn symbolic_root_isolation(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    let Some(coefficients) = sym_surd::equation_coeffs(ctx.original_problem, var) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let actual = *coefficients.keys().next_back().unwrap_or(&0);
    let pole_reduced = actual > 0
        && actual < u32::from(degree)
        && super::sym_surd_higher::has_var_denominator(ctx.original_problem, var);
    if actual != u32::from(degree) && !pole_reduced {
        return Some(VerifyFailure::VietaMismatch);
    }
    if let Some(failure) =
        sym_surd::check_roots(ctx.original_problem, ctx.active_domain, var, roots)
    {
        return Some(failure);
    }
    if step.kind != StepKind::Transform {
        return None;
    }
    let [root] = roots else {
        return Some(VerifyFailure::VietaMismatch);
    };
    (!symbolic_after_root(step, var, &root.expr)).then_some(VerifyFailure::VietaMismatch)
}

/// True when `after` isolates `var` on the parametrically equivalent root.
fn symbolic_after_root(step: &Step, var: &SymbolId, root: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = &step.after else {
        return false;
    };
    if !eval::equivalent(left, &Expr::Symbol(var.clone())) {
        return false;
    }
    if eval::equivalent(right, root) {
        return true;
    }
    match (sym_surd::sym_expr(right), sym_surd::sym_expr(root)) {
        (Some(actual), Some(expected)) => actual
            .checked_sub(&expected)
            .is_ok_and(|difference| difference.is_zero()),
        _ => false,
    }
}

fn check_linear_vieta(
    coefficients: &BTreeMap<u32, QuadSurd>,
    roots: &[Root],
) -> Option<VerifyFailure> {
    let max_deg = coefficients.keys().copied().max().unwrap_or(0);
    let a = coefficient(coefficients, 1);
    let mults: Vec<u8> = roots.iter().map(|r| r.multiplicity).collect();
    if !root_isolation_shape_ok(1, max_deg, a.is_zero(), &mults) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let Some(root) = roots.first() else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let expected = match eval::zero_surd()
        .checked_sub(&coefficient(coefficients, 0))
        .and_then(|value| value.checked_div(&a))
    {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    match eval::constant_value(&root.expr) {
        Some(value) if value == expected => None,
        _ => Some(VerifyFailure::VietaMismatch),
    }
}

fn check_quadratic_vieta(
    coefficients: &BTreeMap<u32, QuadSurd>,
    roots: &[Root],
) -> Option<VerifyFailure> {
    let max_deg = coefficients.keys().copied().max().unwrap_or(0);
    let a = coefficient(coefficients, 2);
    let mults: Vec<u8> = roots.iter().map(|r| r.multiplicity).collect();
    if !root_isolation_shape_ok(2, max_deg, a.is_zero(), &mults) {
        return Some(VerifyFailure::VietaMismatch);
    }
    let b = coefficient(coefficients, 1);
    let c = coefficient(coefficients, 0);
    let expected_sum = match eval::zero_surd()
        .checked_sub(&b)
        .and_then(|value| value.checked_div(&a))
    {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    let expected_product = match c.checked_div(&a) {
        Ok(value) => value,
        Err(_) => return Some(VerifyFailure::VietaMismatch),
    };
    let Some((sum, product)) = vieta_totals(roots) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    if sum == expected_sum && product == expected_product {
        None
    } else {
        Some(VerifyFailure::VietaMismatch)
    }
}

fn roots_for(ctx: &VerificationContext<'_>, step: &Step, var: &SymbolId) -> Vec<Root> {
    match ctx.answer {
        Some(Answer::RootSet { roots, .. }) => roots.clone(),
        Some(Answer::Expr(expr)) => vec![Root {
            expr: expr.clone(),
            multiplicity: 1,
        }],
        Some(
            Answer::NoSolution { .. }
            | Answer::Identity(_)
            | Answer::IntervalSet { .. }
            | Answer::PeriodicSet { .. }
            | Answer::PeriodicIntervalSet { .. }
            | Answer::SystemSolution { .. }
            | Answer::SolutionTuples { .. }
            | Answer::Conditional { .. }
            | Answer::Antiderivative { .. }
            | Answer::Diverges { .. }
            | Answer::Complex(_)
            | Answer::Series(_)
            | Answer::Eigen(_)
            | Answer::Conic(_)
            | Answer::FunctionAnalysis(_)
            | Answer::Ode(_),
        ) => Vec::new(),
        None => super::solution::root_from_after(step, var),
    }
}

// X^12-p is irreducible by Eisenstein. Compare both cross products exactly.
fn mixed_power_identity(a: &Expr, b: &Expr) -> Option<bool> {
    use crate::num::radical_sum::fraction;
    let (x, y) = fraction(a, super::rat_interval::is_interval_nonzero)?;
    let (u, v) = fraction(b, super::rat_interval::is_interval_nonzero)?;
    Some(x.mul(&v)? == u.mul(&y)?)
}

fn pure_radical_identity(a: &Expr, b: &Expr) -> Option<bool> {
    use crate::num::radical::{fraction, generator};
    if a.node_count() + b.node_count() > 256 {
        return None;
    }
    let p = generator(a).or_else(|| generator(b))?;
    let (x, y) = fraction(a, p, 0)?;
    let (u, v) = fraction(b, p, 0)?;
    Some(x.mul(&v, p)?.0 == u.mul(&y, p)?.0)
}
