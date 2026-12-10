//! Elementary trigonometric inequalities on a single principal period.

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::m3_trig_eq_forms::linear_argument;
use super::m3_trig_eq_values::principal_angle;

/// One normalized `f(u) op value` inequality.
pub(crate) struct TrigIneq {
    pub(crate) func: FuncKind,
    pub(crate) k: Rat,
    pub(crate) b: Expr,
    pub(crate) op: RelOp,
    pub(crate) value: QuadSurd,
}

/// One interval family in the raw argument `u`.
pub(crate) struct Bound {
    pub(crate) lower: Expr,
    pub(crate) upper: Expr,
    pub(crate) lower_closed: bool,
    pub(crate) upper_closed: bool,
    pub(crate) period: Expr,
}

/// Solution of one trigonometric inequality.
pub(crate) enum IneqSolution {
    Periodic(Vec<Bound>),
    NoSolution,
}

fn is_trig(kind: FuncKind) -> bool {
    matches!(kind, FuncKind::Sin | FuncKind::Cos | FuncKind::Tan)
}

/// Recognizes `a * f(k*x + b) + c op d` (including bare `f(k*x + b) op d`).
pub(crate) fn classify(problem: &Expr, var: &SymbolId) -> Option<TrigIneq> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if *op == RelOp::Eq {
        return None;
    }
    let (func, argument, value, eff_op) = extract_affine_trig(*op, left, right)?;
    let (k, b) = linear_argument(&argument, var)?;
    Some(TrigIneq {
        func,
        k,
        b,
        op: eff_op,
        value,
    })
}

fn extract_affine_trig(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, QuadSurd, RelOp)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let mut trig: Option<(FuncKind, Expr, QuadSurd)> = None;
    let mut const_sum = QuadSurd::from_rat(&Rat::zero());
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let val = QuadSurd::try_from_expr(&canon(term).ok()?).ok()??;
            let signed = if sign < 0 {
                val.checked_mul(&neg_one()).ok()?
            } else {
                val
            };
            const_sum = const_sum.checked_add(&signed).ok()?;
            continue;
        }
        let (coeff, kind, arg) = scaled_trig(term)?;
        let eff_coeff = if sign < 0 {
            coeff.checked_mul(&neg_one()).ok()?
        } else {
            coeff
        };
        match &mut trig {
            None => trig = Some((kind, arg, eff_coeff)),
            Some((ek, ea, ec)) if *ek == kind && *ea == arg => {
                *ec = ec.checked_add(&eff_coeff).ok()?;
            }
            _ => return None,
        }
    }
    let (func, arg, coeff) = trig?;
    let sign = coeff.sign_real().ok()?;
    if sign == core::cmp::Ordering::Equal {
        return None;
    }
    let rhs = const_sum
        .checked_mul(&neg_one())
        .ok()?
        .checked_div(&coeff)
        .ok()?;
    let eff_op = if sign == core::cmp::Ordering::Less {
        flip(op)
    } else {
        op
    };
    Some((func, arg, rhs, eff_op))
}

fn scaled_trig(expr: &Expr) -> Option<(QuadSurd, FuncKind, Expr)> {
    if let Expr::Func(kind, args) = expr
        && is_trig(*kind)
        && let [arg] = args.as_slice()
    {
        return Some((QuadSurd::from_rat(&Rat::one()), *kind, arg.clone()));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    let mut found = None;
    for item in items {
        if item.free_symbols().is_empty() {
            let val = QuadSurd::try_from_expr(&canon(item).ok()?).ok()??;
            coeff = coeff.checked_mul(&val).ok()?;
        } else if let Expr::Func(kind, args) = item
            && is_trig(*kind)
            && let [arg] = args.as_slice()
            && found.is_none()
        {
            found = Some((*kind, arg.clone()));
        } else {
            return None;
        }
    }
    let (kind, arg) = found?;
    Some((coeff, kind, arg))
}

fn flatten_add_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add_signed(item, sign, out);
            }
        }
        other => out.push((sign, other)),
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

/// Solves the inequality on one principal period.
pub(crate) fn solve(form: &TrigIneq) -> Option<IneqSolution> {
    let period = if matches!(form.func, FuncKind::Tan) {
        pi_times(1)
    } else {
        pi_times(2)
    };
    if matches!(form.func, FuncKind::Sin | FuncKind::Cos) {
        let one = QuadSurd::from_rat(&Rat::one());
        let order = form.value.cmp_real(&one).ok()?;
        if order == core::cmp::Ordering::Greater {
            return Some(if matches!(form.op, RelOp::Gt | RelOp::Ge) {
                IneqSolution::NoSolution
            } else {
                IneqSolution::Periodic(vec![full_period(&period)])
            });
        }
        if order == core::cmp::Ordering::Less
            && form.value.cmp_real(&neg_one()).ok()? == core::cmp::Ordering::Less
        {
            return Some(if matches!(form.op, RelOp::Lt | RelOp::Le) {
                IneqSolution::NoSolution
            } else {
                IneqSolution::Periodic(vec![full_period(&period)])
            });
        }
    }
    Some(match form.func {
        FuncKind::Sin => IneqSolution::Periodic(sine_interval(form, &period)?),
        FuncKind::Cos => IneqSolution::Periodic(cosine_interval(form, &period)?),
        _ => IneqSolution::Periodic(tangent_interval(form, &period)?),
    })
}

fn sine_interval(form: &TrigIneq, period: &Expr) -> Option<Vec<Bound>> {
    let alpha = principal_angle(FuncKind::Sin, &form.value);
    let pi = pi_times(1);
    let mirror = add(&pi, &neg(&alpha));
    let (lower, upper) = if matches!(form.op, RelOp::Gt | RelOp::Ge) {
        (alpha, mirror)
    } else {
        (mirror, add(&alpha, period))
    };
    finish(form.op, lower, upper, period)
}

fn cosine_interval(form: &TrigIneq, period: &Expr) -> Option<Vec<Bound>> {
    let alpha = principal_angle(FuncKind::Cos, &form.value);
    let (lower, upper) = if matches!(form.op, RelOp::Gt | RelOp::Ge) {
        (neg(&alpha), alpha)
    } else {
        let end = add(period, &neg(&alpha));
        (alpha, end)
    };
    finish(form.op, lower, upper, period)
}

fn tangent_interval(form: &TrigIneq, period: &Expr) -> Option<Vec<Bound>> {
    let alpha = principal_angle(FuncKind::Tan, &form.value);
    let half = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::constant(crate::ast::MathConst::Pi),
    ]);
    let neg_half = neg(&half);
    let (lower, upper, lower_closed, upper_closed) = match form.op {
        RelOp::Gt => (alpha, half, false, false),
        RelOp::Ge => (alpha, half, true, false),
        RelOp::Lt => (neg_half, alpha, false, false),
        RelOp::Le => (neg_half, alpha, false, true),
        RelOp::Eq | RelOp::Neq => return None,
    };
    Some(vec![Bound {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period: period.clone(),
    }])
}

fn finish(op: RelOp, lower: Expr, upper: Expr, period: &Expr) -> Option<Vec<Bound>> {
    let closed = matches!(op, RelOp::Ge | RelOp::Le);
    let lower = canon(&lower).ok()?;
    let upper = canon(&upper).ok()?;
    if lower == upper && !closed {
        return Some(Vec::new());
    }
    Some(vec![Bound {
        lower,
        upper,
        lower_closed: closed,
        upper_closed: closed,
        period: period.clone(),
    }])
}

fn full_period(period: &Expr) -> Bound {
    let start = pi_times(1);
    Bound {
        lower: start.clone(),
        upper: add(&start, period),
        lower_closed: true,
        upper_closed: true,
        period: period.clone(),
    }
}

fn pi_times(multiple: i64) -> Expr {
    Expr::mul(vec![
        crate::engine::poly_extract::rat_expr(&Rat::from_i64(multiple)),
        Expr::constant(crate::ast::MathConst::Pi),
    ])
}

fn add(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![left.clone(), right.clone()])
}

fn neg(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn neg_one() -> QuadSurd {
    QuadSurd::from_rat(
        &Rat::new(Int::from_i64(-1), Int::from_i64(1)).unwrap_or_else(|_| Rat::zero()),
    )
}
