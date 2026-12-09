//! Independent TCB verification for linear logarithmic inequalities with
//! transcendental/non-surd bounds (such as `ln(a*x + b) <= c`).

use crate::ast::{
    Bound, Constraint, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId,
    VerifyFailure,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::rel_parts;
use super::obligations::VerificationContext;
use super::{eval, exact_eval, trig_equiv};

/// Independently verifies `log_b(a*x + c) op k` when `b^k` is a positive non-surd
/// constant (returns `None` when this shape does not apply).
pub(super) fn check_linear_log(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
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
    None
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

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}
