//! Absolute-value inequality kernel and shared sign-chart helpers.

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Constraint, Expr, FuncKind, Interval, RelOp, SymbolId,
    Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::alg_eq;
use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::num_error;

pub(crate) fn relation(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}

pub(crate) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(crate) fn holds(op: RelOp, sign: Ordering) -> bool {
    match op {
        RelOp::Neq => sign != Ordering::Equal,
        RelOp::Lt => sign == Ordering::Less,
        RelOp::Le => sign != Ordering::Greater,
        RelOp::Gt => sign == Ordering::Greater,
        RelOp::Ge => sign != Ordering::Less,
        RelOp::Eq => sign == Ordering::Equal,
    }
}

fn minus_one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(-1))
}

fn abs_surd(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    if value.sign_real()? == Ordering::Less {
        value.checked_mul(&minus_one())
    } else {
        Ok(value.clone())
    }
}

fn abs_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.first(),
        _ => None,
    }
}

pub(crate) fn roots_of(poly: &UniPoly) -> Result<Vec<QuadSurd>, Unsupported> {
    let extraction = alg_eq::real_roots(poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    let mut roots = Vec::with_capacity(extraction.roots.len());
    for (expr, _) in extraction.roots {
        let Some(value) = QuadSurd::try_from_expr(&expr)? else {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        };
        roots.push(value);
    }
    Ok(roots)
}

pub(crate) fn sorted_roots(mut roots: Vec<QuadSurd>) -> Result<Vec<QuadSurd>, Unsupported> {
    let mut failed = false;
    roots.sort_by(|left, right| match left.cmp_real(right) {
        Ok(ordering) => ordering,
        Err(_) => {
            failed = true;
            Ordering::Equal
        }
    });
    if failed {
        return Err(Unsupported::OutOfScope("unorderable_interval_endpoint"));
    }
    roots.dedup();
    Ok(roots)
}

pub(super) fn sample_between(low: &QuadSurd, high: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    if let Ok(sum) = low.checked_add(high) {
        return sum.checked_div(&two);
    }
    let bound = radius(low)?
        .checked_add(&radius(high)?)
        .map_err(num_error)?
        .checked_add(&Rat::one())
        .map_err(num_error)?;
    let (mut lo, mut hi) = (bound.neg_val(), bound);
    let half = Rat::from_i64(2);
    for _ in 0..64 {
        let mid = lo
            .checked_add(&hi)
            .map_err(num_error)?
            .checked_div(&half)
            .map_err(num_error)?;
        let candidate = QuadSurd::from_rat(&mid);
        match (candidate.cmp_real(low)?, candidate.cmp_real(high)?) {
            (Ordering::Greater, Ordering::Less) => return Ok(candidate),
            (Ordering::Less | Ordering::Equal, _) => lo = mid,
            (_, Ordering::Greater | Ordering::Equal) => hi = mid,
        }
    }
    Err(Unsupported::OutOfScope("unorderable_interval_endpoint"))
}

fn radius(value: &QuadSurd) -> Result<Rat, Unsupported> {
    let a_abs = if value.a().is_negative() {
        value.a().neg_val()
    } else {
        value.a().clone()
    };
    let b_abs = if value.b().is_negative() {
        value.b().neg_val()
    } else {
        value.b().clone()
    };
    let d_plus = Rat::from_int(value.d().clone())
        .checked_add(&Rat::one())
        .map_err(num_error)?;
    let spread = b_abs.checked_mul(&d_plus).map_err(num_error)?;
    a_abs.checked_add(&spread).map_err(num_error)
}

#[rustfmt::skip]
pub(crate) fn intervals_from_checks<F, G>(critical: &[QuadSurd], mut cell_holds: F, mut point_holds: G) -> Result<Vec<Interval>, Unsupported>
where F: FnMut(&QuadSurd) -> Result<bool, Unsupported>, G: FnMut(&QuadSurd) -> Result<bool, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut raw = Vec::new();
    let Some(first) = critical.first() else {
        if cell_holds(&zero)? { raw.push(Interval::all_reals()); }
        return coalesce_intervals(raw, &Condition::empty());
    };
    if cell_holds(&first.checked_sub(&one)?)? {
        raw.push(Interval::new(Bound::neg_inf(), Bound::open(first.to_expr()))?);
    }
    for pair in critical.windows(2) {
        let [low, high] = pair else { continue };
        if cell_holds(&sample_between(low, high)?)? {
            raw.push(Interval::new(Bound::open(low.to_expr()), Bound::open(high.to_expr()))?);
        }
    }
    let last = critical.last().ok_or(Unsupported::OutOfScope("unorderable_interval_endpoint"))?;
    if cell_holds(&last.checked_add(&one)?)? {
        raw.push(Interval::new(Bound::open(last.to_expr()), Bound::pos_inf())?);
    }
    for root in critical {
        if point_holds(root)? { raw.push(Interval::point(root.to_expr())); }
    }
    coalesce_intervals(raw, &Condition::empty())
}

pub(crate) fn finish(
    current: &Expr,
    var: &SymbolId,
    intervals: Vec<Interval>,
    guards: Vec<Constraint>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if intervals.is_empty() {
        let answer = Answer::NoSolution {
            base_set: BaseSet::Real,
        };
        let mut result = outcome(
            current.clone(),
            crate::ast::Obligation::NoSolutionProof,
            Some(answer),
            Vec::new(),
        );
        result.guards = guards;
        return Ok(Some(result));
    }
    let answer = Answer::IntervalSet {
        var: var.clone(),
        intervals,
    };
    let mut result = outcome(
        current.clone(),
        crate::ast::Obligation::IntervalSignProof,
        Some(answer),
        Vec::new(),
    );
    result.guards = guards;
    Ok(Some(result))
}

fn abs_holds(
    op: RelOp,
    first: &UniPoly,
    second: &UniPoly,
    second_is_abs: bool,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let left = abs_surd(&first.eval_surd(point)?)?;
    let right = second.eval_surd(point)?;
    let right = if second_is_abs {
        abs_surd(&right)?
    } else {
        right
    };
    Ok(holds(op, left.checked_sub(&right)?.sign_real()?))
}

fn abs_offset(argument: &Expr) -> Option<(&Expr, QuadSurd)> {
    if let Some(inner) = abs_argument(argument) {
        return Some((inner, QuadSurd::from_rat(&Rat::zero())));
    }
    let Expr::Add(items) = argument else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    for (candidate, offset) in [(first, second), (second, first)] {
        if let Some(inner) = abs_argument(candidate)
            && let Some(value) = QuadSurd::try_from_expr(offset).ok().flatten()
            && value.b().is_zero()
        {
            return Some((inner, value));
        }
    }
    None
}

/// Critical points for `||linear| + offset| op constant`.
fn nested_abs_intervals(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Some((original_op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (argument, other) = if let Some(argument) = abs_argument(left) {
        (argument, right)
    } else if let Some(argument) = abs_argument(right) {
        (argument, left)
    } else {
        return Ok(None);
    };
    let Some((inner, offset)) = abs_offset(argument) else {
        return Ok(None);
    };
    let Some(inner) = UniPoly::from_expr(inner, var)? else {
        return Ok(None);
    };
    if inner.degree().is_none_or(|degree| degree > 1) {
        return Ok(None);
    }
    let Some(bound) = QuadSurd::try_from_expr(other)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&inner)?;
    let slope = inner.coeff(1);
    let intercept = inner.coeff(0);
    if !slope.is_zero() {
        for radius in [
            bound.checked_sub(&offset)?,
            QuadSurd::from_rat(&Rat::from_i64(-1))
                .checked_mul(&bound)?
                .checked_sub(&offset)?,
        ] {
            if radius.sign_real()? == Ordering::Less {
                continue;
            }
            for direction in [
                QuadSurd::from_rat(&Rat::one()),
                QuadSurd::from_rat(&Rat::from_i64(-1)),
            ] {
                let target = radius
                    .checked_mul(&direction)?
                    .checked_sub(&QuadSurd::from_rat(&intercept))?;
                critical.push(target.checked_div(&QuadSurd::from_rat(&slope))?);
            }
        }
    }
    let critical = sorted_roots(critical)?;
    let residual = super::alg_eq::difference(left, right);
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let Some(value) = crate::verify::eval_at_point(&residual, var, point) else {
            return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
        };
        Ok(holds(original_op, value.sign_real()?))
    };
    intervals_from_checks(&critical, check, check).map(Some)
}

/// Solves `|f(x)| op g(x)` and `|f(x)| op |g(x)|` over the reals.
pub(crate) fn abs_solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some((original_op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (op, argument, other) = if let Some(argument) = abs_argument(left) {
        (original_op, argument, right)
    } else if let Some(argument) = abs_argument(right) {
        (flip_op(original_op), argument, left)
    } else {
        return super::ineq_abs_piecewise::solve(current, problem, var);
    };
    if UniPoly::from_expr(argument, var)?.is_none()
        && let Some(intervals) = nested_abs_intervals(problem, var)?
    {
        return finish(current, var, intervals, Vec::new());
    }
    let Some(first) = UniPoly::from_expr(argument, var)? else {
        return super::ineq_abs_piecewise::solve(current, problem, var);
    };
    let (second_expr, second_is_abs) = match abs_argument(other) {
        Some(inner) => (inner, true),
        None => (other, false),
    };
    let Some(second) = UniPoly::from_expr(second_expr, var)? else {
        return super::ineq_abs_piecewise::solve(current, problem, var);
    };
    let mut critical = roots_of(&first)?;
    critical.extend(roots_of(&second)?);
    let sum = Expr::add(vec![argument.clone(), second_expr.clone()]);
    let difference = Expr::add(vec![
        argument.clone(),
        Expr::mul(vec![Expr::int(-1), second_expr.clone()]),
    ]);
    for expr in [&sum, &difference] {
        if let Some(poly) = UniPoly::from_expr(expr, var)? {
            critical.extend(roots_of(&poly)?);
        }
    }
    let critical = sorted_roots(critical)?;
    let intervals = intervals_from_checks(
        &critical,
        |point| abs_holds(op, &first, &second, second_is_abs, point),
        |point| abs_holds(op, &first, &second, second_is_abs, point),
    )?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let result = finish(current, var, intervals, Vec::new())?;
    super::m2_sign_chart::attach(result, problem, var, original_op, chart_points, &[])
}
