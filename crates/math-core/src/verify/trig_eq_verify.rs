//! Independent periodic-answer verifier for trigonometric relations.
//!
//! Families are checked by substituting `k = -1, 0, 1, 2` into the original
//! problem. Special angles are proved exactly through `trig_equiv`; inverse
//! trigonometric constants fall back to a numeric residual and never claim
//! `Confidence::Proved`.

use crate::ast::{Answer, BaseSet, Confidence, Expr, FuncKind, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::obligations::VerificationContext;
use super::tcb_gates_v3::periodic_family_gate_ok;
use super::{numeric_eval, trig_equiv, trig_equiv_radicals};

const TOLERANCE: f64 = 1e-9;
const SAMPLES: [i64; 4] = [-1, 0, 1, 2];

/// Verifies `Answer::PeriodicSet` against the original equation.
pub(super) fn check_equation(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
) -> Result<Confidence, VerifyFailure> {
    let Some(Answer::PeriodicSet { var, families, .. }) = ctx.answer else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    if !periodic_family_gate_ok(families.is_empty(), step.before == step.after, true) {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let residual = residual_expr(ctx.original_problem);
    let mut exact = true;
    for family in families {
        if !periodic_family_gate_ok(false, true, positive(&family.period)) {
            return Err(VerifyFailure::NonZeroResidual);
        }
        for k in SAMPLES {
            let argument = Expr::add(vec![
                family.base.clone(),
                Expr::mul(vec![family.period.clone(), Expr::int(k)]),
            ]);
            let point = substitute(&argument, &family.param, &Expr::int(k));
            if exact_zero(&residual, var, &point, ctx) {
                continue;
            }
            exact = false;
            if !numeric_zero(&residual, var, &point) {
                return Err(VerifyFailure::NonZeroResidual);
            }
        }
    }
    Ok(if exact {
        Confidence::Proved
    } else {
        Confidence::Numeric
    })
}

/// Verifies `Answer::PeriodicIntervalSet` against the original inequality.
pub(super) fn check_inequality(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
) -> Result<Confidence, VerifyFailure> {
    let Some(Answer::PeriodicIntervalSet { var, intervals }) = ctx.answer else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    if !periodic_family_gate_ok(intervals.is_empty(), step.before == step.after, true) {
        return Err(VerifyFailure::NonZeroResidual);
    }
    for interval in intervals {
        if !periodic_family_gate_ok(false, true, positive(&interval.period)) {
            return Err(VerifyFailure::NonZeroResidual);
        }
        let span = numeric_span(&interval.lower, &interval.upper);
        let period = numeric_eval::numeric_value(&interval.period);
        let full = span
            .zip(period)
            .is_some_and(|(span, period)| span >= period - TOLERANCE);
        for k in [0, 1] {
            let midpoint = midpoint(&interval.lower, &interval.upper, &interval.period, k);
            if satisfies(ctx.original_problem, var, &midpoint) != Some(true) {
                return Err(VerifyFailure::NonZeroResidual);
            }
        }
        for (endpoint, closed) in [
            (&interval.lower, interval.lower_closed),
            (&interval.upper, interval.upper_closed),
        ] {
            let point = endpoint.clone();
            let accepted = satisfies(ctx.original_problem, var, &point);
            if closed && accepted != Some(true) {
                return Err(VerifyFailure::NonZeroResidual);
            }
            if !closed && accepted == Some(true) {
                return Err(VerifyFailure::NonZeroResidual);
            }
        }
        if !full
            && let (Some(lower), Some(upper)) = (
                numeric_eval::numeric_value(&interval.lower),
                numeric_eval::numeric_value(&interval.upper),
            )
        {
            let delta = (upper - lower).abs() * 1e-3;
            let delta = if delta.is_finite() && delta > 0.0 {
                delta
            } else {
                TOLERANCE
            };
            for outside in [lower - delta, upper + delta] {
                let Some(point) = rat_of(outside) else {
                    continue;
                };
                if satisfies(ctx.original_problem, var, &Expr::Rat(point)) == Some(true) {
                    return Err(VerifyFailure::NonZeroResidual);
                }
            }
        }
    }
    Ok(Confidence::Numeric)
}

/// Proves an empty trigonometric solution set claimed by `NoSolutionProof`.
pub(super) fn check_no_solution(
    ctx: &VerificationContext<'_>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Some(Answer::NoSolution { base_set }) = ctx.answer else {
        return None;
    };
    if *base_set != BaseSet::Real {
        return None;
    }
    match ctx.original_problem {
        Expr::Rel(RelOp::Eq, left, right) => {
            if let Some(value) = basic_value(left, right).or_else(|| basic_value(right, left)) {
                return Some(if outside_unit(&value) {
                    Ok(Confidence::Proved)
                } else {
                    Err(VerifyFailure::NoSolutionUnproved)
                });
            }
            if super::trig_eq_verify_poles::tan_cot_pair_all_poles(left, right) {
                return Some(Ok(Confidence::Proved));
            }
            let residual = residual_expr(ctx.original_problem);
            if let Some((sine, cosine, constant, _)) = sin_cos_terms(&residual) {
                let radius = sine
                    .checked_mul(&sine)
                    .ok()?
                    .checked_add(&cosine.checked_mul(&cosine).ok()?)
                    .ok()?;
                let square = constant.checked_mul(&constant).ok()?;
                return Some(
                    if square.cmp_real(&radius).ok()? == core::cmp::Ordering::Greater {
                        Ok(Confidence::Proved)
                    } else {
                        Err(VerifyFailure::NoSolutionUnproved)
                    },
                );
            }
            None
        }
        Expr::Rel(op, left, right) => {
            let (value, op) = match constant_func(left, right) {
                Some(value) => (value, *op),
                None => (constant_func(right, left)?, flip(*op)),
            };
            let order = value.cmp_real(&one()).ok()?;
            let empty = match op {
                RelOp::Gt | RelOp::Ge => order == core::cmp::Ordering::Greater,
                RelOp::Lt | RelOp::Le => order == core::cmp::Ordering::Less,
                RelOp::Eq | RelOp::Neq => false,
            };
            Some(if empty {
                Ok(Confidence::Proved)
            } else {
                Err(VerifyFailure::NoSolutionUnproved)
            })
        }
        _ => None,
    }
}

fn basic_value(left: &Expr, right: &Expr) -> Option<QuadSurd> {
    let (kind, _) = function(left)?;
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) || !right.free_symbols().is_empty() {
        return None;
    }
    surd(right)
}

fn constant_func(left: &Expr, right: &Expr) -> Option<QuadSurd> {
    let (kind, _) = function(left)?;
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) || !right.free_symbols().is_empty() {
        return None;
    }
    surd(right)
}

fn function(expr: &Expr) -> Option<(FuncKind, &Expr)> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    Some((*kind, argument))
}

fn residual_expr(problem: &Expr) -> Expr {
    match problem {
        Expr::Rel(op, left, right) if *op != RelOp::Eq => match op {
            RelOp::Lt | RelOp::Le => Expr::add(vec![
                right.as_ref().clone(),
                Expr::mul(vec![Expr::int(-1), left.as_ref().clone()]),
            ]),
            _ => Expr::add(vec![
                left.as_ref().clone(),
                Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
            ]),
        },
        Expr::Rel(_, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        other => other.clone(),
    }
}

fn sin_cos_terms(expr: &Expr) -> Option<(QuadSurd, QuadSurd, QuadSurd, Expr)> {
    let (mut sine, mut cosine, mut constant) = (zero(), zero(), zero());
    let mut argument = None;
    for term in flatten(expr) {
        let (coefficient, core) = split(term);
        if core.free_symbols().is_empty() {
            constant = constant.checked_add(&surd(term)?).ok()?;
            continue;
        }
        let Expr::Func(kind, args) = core else {
            return None;
        };
        let [arg] = args.as_slice() else {
            return None;
        };
        if argument.as_ref().is_some_and(|existing| existing != arg) {
            return None;
        }
        argument.get_or_insert_with(|| arg.clone());
        match kind {
            FuncKind::Sin => sine = sine.checked_add(&coefficient).ok()?,
            FuncKind::Cos => cosine = cosine.checked_add(&coefficient).ok()?,
            _ => return None,
        }
    }
    Some((sine, cosine, constant, argument?))
}

fn split(term: &Expr) -> (QuadSurd, Expr) {
    let Expr::Mul(items) = term else {
        return match surd(term) {
            Some(value) => (value, Expr::int(1)),
            None => (one(), term.clone()),
        };
    };
    let mut coefficient = one();
    let mut core = Vec::new();
    for item in items {
        match surd(item) {
            Some(value) => coefficient = coefficient.checked_mul(&value).unwrap_or(coefficient),
            None => core.push(item.clone()),
        }
    }
    let core = match core.len() {
        0 => Expr::int(1),
        1 => core.remove(0),
        _ => Expr::mul(core),
    };
    (coefficient, core)
}

fn flatten(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Add(items) => items.iter().flat_map(flatten).collect(),
        other => vec![other],
    }
}

fn surd(expr: &Expr) -> Option<QuadSurd> {
    super::exact_eval::constant_expr_value(expr)
        .or_else(|| QuadSurd::try_from_expr(expr).ok().flatten())
}

fn pi_parts(expr: &Expr) -> Option<(Rat, bool)> {
    match expr {
        Expr::Const(crate::ast::MathConst::Pi) => Some((Rat::one(), true)),
        Expr::Int(_) | Expr::Rat(_) => {
            let value = super::exact_eval::constant_rational(expr)?;
            Some((value.clone(), value.is_zero()))
        }
        Expr::Add(items) => {
            let mut total = Rat::zero();
            for item in items {
                let (value, pi) = pi_parts(item)?;
                if value.is_zero() {
                    continue;
                }
                if !pi {
                    return None;
                }
                total = total.checked_add(&value).ok()?;
            }
            Some((total, true))
        }
        Expr::Mul(items) => {
            let mut coefficient = Rat::one();
            let mut seen = false;
            for item in items {
                let (value, pi) = pi_parts(item)?;
                if value.is_zero() {
                    return Some((Rat::zero(), false));
                }
                if pi {
                    if seen {
                        return None;
                    }
                    seen = true;
                }
                coefficient = coefficient.checked_mul(&value).ok()?;
            }
            Some((coefficient, seen))
        }
        _ => None,
    }
}

fn pi_multiple(expr: &Expr) -> Option<Rat> {
    pi_parts(expr).filter(|(_, pi)| *pi).map(|(value, _)| value)
}

fn pi_expr(multiple: &Rat) -> Expr {
    if multiple.is_zero() {
        return Expr::int(0);
    }
    Expr::mul(vec![
        Expr::Rat(multiple.clone()),
        Expr::Const(crate::ast::MathConst::Pi),
    ])
}

fn simplify(expr: &Expr) -> Expr {
    if let Some(value) = pi_multiple(expr) {
        return pi_expr(&value);
    }
    match expr {
        Expr::Add(items) => Expr::add(items.iter().map(simplify).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(simplify).collect()),
        Expr::Pow(base, exponent) => Expr::pow(simplify(base), simplify(exponent)),
        Expr::Func(kind, args) => {
            let simplified: Vec<Expr> = args.iter().map(simplify).collect();
            if let [arg] = simplified.as_slice()
                && let Some(exact) = super::trig_equiv_angles::special_value(*kind, arg)
            {
                return exact;
            }
            Expr::func(*kind, simplified)
        }
        other => other.clone(),
    }
}

fn exact_zero(
    residual: &Expr,
    var: &SymbolId,
    point: &Expr,
    ctx: &VerificationContext<'_>,
) -> bool {
    let substituted = simplify(&substitute(residual, var, point));
    let zero = Expr::int(0);
    trig_equiv::equivalent(&substituted, &zero)
        || trig_equiv_radicals::equivalent_with_radicals(
            &substituted,
            &zero,
            ctx.active_domain,
            ctx.active_domain.base_set,
        )
}

fn numeric_zero(residual: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let Some(value) = numeric_eval::numeric_value(point) else {
        return false;
    };
    numeric_eval::eval_at(residual, var, value).is_some_and(|value| value.abs() <= TOLERANCE)
}

fn satisfies(problem: &Expr, var: &SymbolId, point: &Expr) -> Option<bool> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    let x = numeric_eval::numeric_value(point)?;
    let lhs = numeric_eval::eval_at(left, var, x)?;
    let rhs = numeric_eval::eval_at(right, var, x)?;
    Some(match op {
        RelOp::Lt => lhs < rhs - TOLERANCE,
        RelOp::Le => lhs <= rhs + TOLERANCE,
        RelOp::Gt => lhs > rhs + TOLERANCE,
        RelOp::Ge => lhs >= rhs - TOLERANCE,
        RelOp::Eq => (lhs - rhs).abs() <= TOLERANCE,
        RelOp::Neq => (lhs - rhs).abs() > TOLERANCE,
    })
}

fn midpoint(lower: &Expr, upper: &Expr, period: &Expr, k: i64) -> Expr {
    let middle = Expr::mul(vec![
        Expr::add(vec![lower.clone(), upper.clone()]),
        Expr::rat(1, 2),
    ]);
    Expr::add(vec![middle, Expr::mul(vec![period.clone(), Expr::int(k)])])
}

fn numeric_span(lower: &Expr, upper: &Expr) -> Option<f64> {
    let lower = numeric_eval::numeric_value(lower)?;
    let upper = numeric_eval::numeric_value(upper)?;
    Some((upper - lower).abs())
}

fn positive(expr: &Expr) -> bool {
    numeric_eval::numeric_value(expr).is_some_and(|value| value > 0.0)
}

fn outside_unit(value: &QuadSurd) -> bool {
    value.cmp_real(&one()).ok() == Some(core::cmp::Ordering::Greater)
        || value.cmp_real(&neg_one()).ok() == Some(core::cmp::Ordering::Less)
}

fn substitute(expr: &Expr, var: &SymbolId, value: &Expr) -> Expr {
    match expr {
        Expr::Symbol(name) if name == var => value.clone(),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, var, value))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, var, value))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, var, value),
            substitute(exponent, var, value),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|item| substitute(item, var, value))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute(left, var, value),
            substitute(right, var, value),
        ),
        other => other.clone(),
    }
}

fn flip(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

fn rat_of(value: f64) -> Option<Rat> {
    let scaled = (value * 1_000_000.0).round() as i64;
    Rat::new(
        crate::num::Int::from_i64(scaled),
        crate::num::Int::from_i64(1_000_000),
    )
    .ok()
}

fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

fn neg_one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(-1))
}
