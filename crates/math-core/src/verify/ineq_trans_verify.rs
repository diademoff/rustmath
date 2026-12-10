//! Independent TCB verification for linear logarithmic inequalities with
//! transcendental/non-surd bounds (such as `ln(a*x + b) <= c`).

use crate::ast::{
    Bound, Constraint, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId,
    VerifyFailure,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{cell_samples, holds_at, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, exact_eval, rational_eval, sturm, trig_equiv};

/// Independently verifies `log_b(a*x + c) op k` when `b^k` is a positive non-surd
/// constant (returns `None` when this shape does not apply).
pub(super) fn check_linear_log(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    if let Some(verdict) = super::ineq_quad_exp_verify::check_quad_exp(ctx, var, claimed) {
        return Some(verdict);
    }
    let (op, argument, base, constant) = parse_linear_log(ctx.original_problem)?;
    if exact_eval::constant_expr_value(&Expr::pow(base.clone(), constant.clone())).is_some() {
        return None;
    }
    let poly = UniPoly::from_expr(&argument, var).ok().flatten()?;
    if poly.degree() != Some(1) {
        return None;
    }
    let c_rat = exact_eval::constant_rational(&constant)?;
    let increasing = base_increasing(&base)?;
    let a = poly.coeff(1);
    let b = poly.coeff(0);
    if a.is_zero() {
        return None;
    }
    if !has_positive_guard(ctx, &argument) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let inv_a = Rat::one().checked_div(&a).ok()?;
    let x0 = Expr::Rat(b.neg_val().checked_div(&a).ok()?);
    let target = Expr::pow(base, rat_expr(&c_rat));
    let x1 = Expr::mul(vec![
        Expr::add(vec![target, Expr::Rat(b.neg_val())]),
        Expr::Rat(inv_a),
    ]);
    let effective = if increasing { op } else { flip_op(op) };
    let expected = build_expected(a.is_positive(), effective, x0, x1);
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(exp, got)| intervals_match(exp, got));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

fn parse_linear_log(problem: &Expr) -> Option<(RelOp, Expr, Expr, Expr)> {
    let (op, left, right) = rel_parts(problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some((arg, base)) = log_parts(left)
        && right.free_symbols().is_empty()
    {
        return Some((op, arg.clone(), base, right.clone()));
    }
    if let Some((arg, base)) = log_parts(right)
        && left.free_symbols().is_empty()
    {
        return Some((flip_op(op), arg.clone(), base, left.clone()));
    }
    parse_affine_log(op, left, right)
}

fn parse_affine_log(op: RelOp, left: &Expr, right: &Expr) -> Option<(RelOp, Expr, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut found: Option<(Rat, Expr, Expr)> = None;
    let mut const_sum = Rat::zero();
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let val = exact_eval::constant_rational(term)?;
            let signed = if sign < 0 { val.neg_val() } else { val };
            const_sum = const_sum.checked_add(&signed).ok()?;
            continue;
        }
        let (coeff, arg, base) = scaled_log(term)?;
        let eff = if sign < 0 { coeff.neg_val() } else { coeff };
        match &mut found {
            None => found = Some((eff, arg, base)),
            Some((ec, ea, eb)) if *ea == arg && *eb == base => {
                *ec = ec.checked_add(&eff).ok()?;
            }
            _ => return None,
        }
    }
    let (coeff, arg, base) = found?;
    if coeff.is_zero() {
        return None;
    }
    let rhs = const_sum.neg_val().checked_div(&coeff).ok()?;
    let eff_op = if coeff.is_negative() { flip_op(op) } else { op };
    Some((eff_op, arg, base, rat_expr(&rhs)))
}

fn scaled_log(expr: &Expr) -> Option<(Rat, Expr, Expr)> {
    if let Some((arg, base)) = log_parts(expr) {
        return Some((Rat::one(), arg.clone(), base));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut coeff, mut found) = (Rat::one(), None);
    for item in items {
        if let Some(val) = exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else if found.is_none()
            && let Some((a, b)) = log_parts(item)
        {
            found = Some((a.clone(), b));
        } else {
            return None;
        }
    }
    let (arg, base) = found?;
    Some((coeff, arg, base))
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_signed(item, sign, out);
            }
        }
        other => out.push((sign, other)),
    }
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        _ => None,
    }
}

fn base_increasing(base: &Expr) -> Option<bool> {
    if matches!(base, Expr::Const(MathConst::E)) {
        return Some(true);
    }
    let value = exact_eval::constant_rational(base)?;
    if !value.is_positive() || value.is_one() {
        return None;
    }
    Some(value > Rat::one())
}

fn has_positive_guard(ctx: &VerificationContext<'_>, argument: &Expr) -> bool {
    ctx.active_domain
        .constraints
        .iter()
        .any(|guard| match guard {
            Constraint::Positive(expr) => eval::equivalent(expr, argument),
            _ => false,
        })
}

fn build_expected(positive_slope: bool, op: RelOp, x0: Expr, x1: Expr) -> Vec<(Bound, Bound)> {
    if positive_slope {
        match op {
            RelOp::Lt => vec![(Bound::open(x0), Bound::open(x1))],
            RelOp::Le => vec![(Bound::open(x0), Bound::closed(x1))],
            RelOp::Gt => vec![(Bound::open(x1), Bound::pos_inf())],
            RelOp::Ge => vec![(Bound::closed(x1), Bound::pos_inf())],
            RelOp::Neq => vec![
                (Bound::open(x0), Bound::open(x1.clone())),
                (Bound::open(x1), Bound::pos_inf()),
            ],
            RelOp::Eq => Vec::new(),
        }
    } else {
        match op {
            RelOp::Lt => vec![(Bound::open(x1), Bound::open(x0))],
            RelOp::Le => vec![(Bound::closed(x1), Bound::open(x0))],
            RelOp::Gt => vec![(Bound::neg_inf(), Bound::open(x1))],
            RelOp::Ge => vec![(Bound::neg_inf(), Bound::closed(x1))],
            RelOp::Neq => vec![
                (Bound::neg_inf(), Bound::open(x1.clone())),
                (Bound::open(x1), Bound::open(x0)),
            ],
            RelOp::Eq => Vec::new(),
        }
    }
}

fn intervals_match((exp_lo, exp_hi): &(Bound, Bound), got: &Interval) -> bool {
    bounds_match(exp_lo, got.lower()) && bounds_match(exp_hi, got.upper())
}

fn bounds_match(expected: &Bound, got: &Bound) -> bool {
    if expected.is_inclusive() != got.is_inclusive() {
        return false;
    }
    match (expected.endpoint(), got.endpoint()) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(a), Endpoint::Finite(b)) => trig_equiv::equivalent(a, b),
        _ => false,
    }
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

/// Proves `|A(x)| op B(x)` (or symmetric) has an empty real solution set by exact
/// piecewise-rational sign inspection across every critical root and open cell.
pub(super) fn empty_abs_inequality(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> bool {
    let Some((inner, other)) = abs_pair(left, right) else {
        return false;
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let neg_other = Expr::mul(vec![Expr::int(-1), other.clone()]);
    let mut critical = Vec::new();
    for (lhs, rhs) in [
        (inner, &Expr::int(0)),
        (inner, other),
        (inner, &neg_other),
        (other, &Expr::int(0)),
    ] {
        let Some((numer, denom)) = rational_eval::univariate_fraction(lhs, rhs, &var) else {
            return false;
        };
        for poly in [&numer, &denom] {
            if poly.is_zero() {
                continue;
            }
            let Some(roots) = roots_of(poly) else {
                return false;
            };
            if sturm::real_root_count(poly) != Ok(roots.len()) {
                return false;
            }
            critical.extend(roots);
        }
    }
    let Some(critical) = sorted_critical(critical) else {
        return false;
    };
    let Some(samples) = cell_samples(&critical) else {
        return false;
    };
    critical
        .iter()
        .chain(samples.iter())
        .all(|point| !holds_at(ctx.original_problem, &var, point, op))
}

/// Proves any non-rational inequality covered by `ineq_shapes` has an empty real
/// solution set by Sturm-complete critical-point and cell-sample sign inspection.
pub(super) fn empty_shape_inequality(ctx: &VerificationContext<'_>, op: RelOp) -> bool {
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let mut critical = Vec::new();
    super::ineq_shapes::shape_boundaries(ctx.original_problem, &var, &mut critical);
    super::ineq_verify::derived_boundaries(ctx.original_problem, &var, &mut critical);
    let Some(critical) = sorted_critical(critical) else {
        return false;
    };
    if !super::ineq_shapes::root_complete(ctx.original_problem, &var, &critical) {
        return false;
    }
    let Some(samples) = cell_samples(&critical) else {
        return false;
    };
    critical.iter().chain(samples.iter()).all(|point| {
        !(super::interval_scan::in_intrinsic_domain(ctx, &var, point)
            && holds_at(ctx.original_problem, &var, point, op))
    })
}

fn abs_pair<'a>(left: &'a Expr, right: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
    match (left, right) {
        (Expr::Func(FuncKind::Abs, args), other) if args.len() == 1 => Some((&args[0], other)),
        (other, Expr::Func(FuncKind::Abs, args)) if args.len() == 1 => Some((&args[0], other)),
        _ => None,
    }
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}
