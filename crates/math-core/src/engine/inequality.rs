//! Linear, polynomial and rational inequality kernels.

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Constraint, Expr, Interval, MethodId, Obligation, RelOp,
    SymbolId, Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::{RationalForm, extract_rational};
use crate::poly::unipoly::UniPoly;

use super::alg_eq;
use super::kernels::{KernelOutcome, outcome};
use super::poly_extract::{self, coefficient, num_error, rat_expr};

fn relation(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}

fn residual(problem: &Expr) -> Option<Expr> {
    let (_, left, right) = relation(problem)?;
    Some(Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]))
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

fn holds(op: RelOp, sign: Ordering) -> bool {
    match op {
        RelOp::Neq => sign != Ordering::Equal,
        RelOp::Lt => sign == Ordering::Less,
        RelOp::Le => sign != Ordering::Greater,
        RelOp::Gt => sign == Ordering::Greater,
        RelOp::Ge => sign != Ordering::Less,
        RelOp::Eq => sign == Ordering::Equal,
    }
}

fn linear_coefficients(problem: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(residual) = residual(problem) else {
        return Ok(None);
    };
    let Some(coefficients) = poly_extract::expression_coefficients(&residual, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    Ok(Some((
        coefficient(&coefficients, 1),
        coefficient(&coefficients, 0),
    )))
}

/// Emits the verified scaling step for a linear inequality.
pub(crate) fn linear_scaling(
    rule_id: &str,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some((a, b)) = linear_coefficients(problem, var)? else {
        return Ok(None);
    };
    let flipped = match rule_id {
        "ineq_linear_isolate" if a.is_positive() => false,
        "ineq_linear_flip_negative" if a.is_negative() => true,
        _ => return Ok(None),
    };
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let root = b.neg_val().checked_div(&a).map_err(num_error)?;
    let root_expr = rat_expr(&root);
    let after_op = if flipped { flip_op(op) } else { op };
    let after = Expr::rel(after_op, Expr::Symbol(var.clone()), root_expr.clone());
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::InequalityPreserved {
            scale: Some(rat_expr(&a)),
            flipped,
        },
        None,
        vec![root_expr, rat_expr(&a)],
    )))
}

fn rational_form(problem: &Expr, var: &SymbolId) -> Result<Option<RationalForm>, Unsupported> {
    let Some(residual) = residual(problem) else {
        return Ok(None);
    };
    extract_rational(&residual, var)
}

fn has_poles(form: &RationalForm) -> bool {
    form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty()
}

/// Terminal polynomial sign-chart kernel.
pub(crate) fn polynomial_final(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some(form) = rational_form(problem, var)? else {
        return Ok(None);
    };
    if has_poles(&form) {
        return Ok(None);
    }
    polynomial_outcome(current, problem, var, &form.numer, Vec::new())
}

/// Terminal rational sign-chart kernel.
pub(crate) fn rational_final(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some(form) = rational_form(problem, var)? else {
        return Ok(None);
    };
    if !has_poles(&form) {
        return Ok(None);
    }
    rational_outcome(current, problem, var, &form)
}

/// Final kernel dispatched by the plan's `BuildSignChart` phase.
pub(crate) fn build_sign_chart(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !matches!(
        method,
        MethodId::InequalityLinear | MethodId::InequalitySignChart
    ) {
        return Ok(None);
    }
    let Some(var) = target else { return Ok(None) };
    let Some(form) = rational_form(problem, var)? else {
        return Ok(None);
    };
    if has_poles(&form) {
        rational_outcome(current, problem, var, &form)
    } else {
        polynomial_outcome(current, problem, var, &form.numer, Vec::new())
    }
}

fn polynomial_outcome(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    poly: &UniPoly,
    guards: Vec<Constraint>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let critical = sorted_roots(roots_of(poly)?)?;
    let intervals = intervals_from_checks(
        &critical,
        |sample| Ok(holds(op, poly.eval_surd(sample)?.sign_real()?)),
        |root| Ok(holds(op, poly.eval_surd(root)?.sign_real()?)),
    )?;
    finish(current, var, intervals, guards)
}

fn rational_outcome(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    form: &RationalForm,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let mut critical = roots_of(&form.numer)?;
    let denom_roots = roots_of(&form.denom)?;
    let mut poles = denom_roots.clone();
    critical.extend(denom_roots);
    let mut guards = Vec::new();
    for guard in &form.guards {
        let Some(poly) = UniPoly::from_expr(guard, var)? else {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        };
        let roots = roots_of(&poly)?;
        poles.extend(roots.iter().cloned());
        critical.extend(roots);
        guards.push(Constraint::non_zero(guard.clone()));
    }
    if form.denom.degree().is_some_and(|degree| degree >= 1) {
        guards.push(Constraint::non_zero(form.denom.to_expr(var)));
    }
    let critical = sorted_roots(critical)?;
    let poles = sorted_roots(poles)?;
    let intervals = intervals_from_checks(
        &critical,
        |sample| Ok(holds(op, ratio_sign(form, sample)?)),
        |root| {
            if poles.iter().any(|pole| pole == root) {
                return Ok(false);
            }
            Ok(holds(op, ratio_sign(form, root)?))
        },
    )?;
    finish(current, var, intervals, guards)
}

fn ratio_sign(form: &RationalForm, point: &QuadSurd) -> Result<Ordering, Unsupported> {
    let numer = form.numer.eval_surd(point)?.sign_real()?;
    let denom = form.denom.eval_surd(point)?.sign_real()?;
    if denom == Ordering::Equal {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    Ok(match (numer, denom) {
        (Ordering::Equal, _) => Ordering::Equal,
        (left, right) if left == right => Ordering::Greater,
        _ => Ordering::Less,
    })
}

fn roots_of(poly: &UniPoly) -> Result<Vec<QuadSurd>, Unsupported> {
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

fn sorted_roots(mut roots: Vec<QuadSurd>) -> Result<Vec<QuadSurd>, Unsupported> {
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

#[rustfmt::skip]
fn intervals_from_checks<F, G>(critical: &[QuadSurd], mut cell_holds: F, mut point_holds: G) -> Result<Vec<Interval>, Unsupported>
where F: FnMut(&QuadSurd) -> Result<bool, Unsupported>, G: FnMut(&QuadSurd) -> Result<bool, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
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
        let sample = sample_between(low, high, &two)?;
        if cell_holds(&sample)? {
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

fn sample_between(
    low: &QuadSurd,
    high: &QuadSurd,
    two: &QuadSurd,
) -> Result<QuadSurd, Unsupported> {
    if let Ok(sum) = low.checked_add(high) {
        return sum.checked_div(two);
    }
    let radius = |s: &QuadSurd| -> Result<Rat, Unsupported> {
        let a_abs = if s.a().is_negative() {
            s.a().neg_val()
        } else {
            s.a().clone()
        };
        let b_abs = if s.b().is_negative() {
            s.b().neg_val()
        } else {
            s.b().clone()
        };
        let d_plus = Rat::from_int(s.d().clone())
            .checked_add(&Rat::one())
            .map_err(num_error)?;
        a_abs
            .checked_add(&b_abs.checked_mul(&d_plus).map_err(num_error)?)
            .map_err(num_error)
    };
    let bound = radius(low)?
        .checked_add(&radius(high)?)
        .map_err(num_error)?
        .checked_add(&Rat::one())
        .map_err(num_error)?;
    let (mut lo, mut hi, half) = (bound.neg_val(), bound, Rat::from_i64(2));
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

#[rustfmt::skip]
fn finish(current: &Expr, var: &SymbolId, intervals: Vec<Interval>, guards: Vec<Constraint>) -> Result<Option<KernelOutcome>, Unsupported> {
    if intervals.is_empty() {
        let answer = Answer::NoSolution { base_set: BaseSet::Real };
        let mut result = outcome(current.clone(), Obligation::NoSolutionProof, Some(answer), Vec::new());
        result.guards = guards;
        return Ok(Some(result));
    }
    let answer = Answer::IntervalSet { var: var.clone(), intervals };
    let mut result = outcome(current.clone(), Obligation::IntervalSignProof, Some(answer), Vec::new());
    result.guards = guards;
    Ok(Some(result))
}
