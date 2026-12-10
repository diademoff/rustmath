//! Radical, exponential and logarithmic inequality kernels.

use core::cmp::Ordering;

use crate::ast::{
    Bound, Constraint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{finish, holds, intervals_from_checks, relation, roots_of, sorted_roots};
use super::kernels::KernelOutcome;
use super::transcendental_eq::is_valid_base;

fn sqrt_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => args.first(),
        _ => None,
    }
}
fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) => {
            args.first().map(|arg| (arg, Expr::constant(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, args) => args.first().map(|arg| (arg, Expr::int(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        _ => None,
    }
}
fn const_surd(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(&canon(expr).ok()?).ok().flatten()
}
pub(super) fn base_order(base: &Expr) -> Result<Option<Ordering>, Unsupported> {
    if matches!(base, Expr::Const(MathConst::E)) {
        return Ok(Some(Ordering::Greater));
    }
    let Some(radix) = const_surd(base) else {
        return Ok(None);
    };
    Ok(Some(
        radix
            .checked_sub(&QuadSurd::from_rat(&Rat::one()))?
            .sign_real()?,
    ))
}

enum Form {
    Radical {
        radicand: Expr,
        other: Expr,
    },
    ExpPowerBases {
        base_l: Expr,
        exp_l: Expr,
        base_r: Expr,
        exp_r: Expr,
    },
    Exponential {
        base: Expr,
        exponent: Expr,
        constant: Expr,
    },
    SameBaseLog {
        left_arg: Expr,
        right_arg: Expr,
        base: Expr,
    },
    Logarithmic {
        argument: Expr,
        base: Expr,
        constant: Expr,
    },
}
fn parse_form(problem: &Expr, var: &SymbolId) -> Option<(RelOp, Form)> {
    let (op, left, right) = relation(problem)?;
    if let Some(form) = left_form(left, right, var) {
        return Some((op, form));
    }
    if let Some(form) = left_form(right, left, var) {
        return Some((super::ineq_extra::flip_op(op), form));
    }
    super::ineq_trans_cmp::affine_single_log(op, left, right).map(|(eff_op, arg, base, rhs)| {
        (
            eff_op,
            Form::Logarithmic {
                argument: arg,
                base,
                constant: rhs,
            },
        )
    })
}
fn left_form(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Form> {
    if let Some(radicand) = sqrt_argument(left) {
        return Some(Form::Radical {
            radicand: radicand.clone(),
            other: right.clone(),
        });
    }
    if let (Expr::Pow(bl, el), Expr::Pow(br, er)) = (left, right)
        && (el.free_symbols().contains(var) || er.free_symbols().contains(var))
        && super::ineq_trans_cmp::common_gt_one_exponents(bl, br).is_some()
    {
        return Some(Form::ExpPowerBases {
            base_l: bl.as_ref().clone(),
            exp_l: el.as_ref().clone(),
            base_r: br.as_ref().clone(),
            exp_r: er.as_ref().clone(),
        });
    }
    if let Expr::Pow(base, exponent) = left
        && is_valid_base(base)
        && exponent.free_symbols().contains(var)
        && right.free_symbols().is_empty()
    {
        return Some(Form::Exponential {
            base: base.as_ref().clone(),
            exponent: exponent.as_ref().clone(),
            constant: right.clone(),
        });
    }
    if let (Some((arg_l, base_l)), Some((arg_r, base_r))) = (log_parts(left), log_parts(right))
        && is_valid_base(&base_l)
        && canon(&base_l).ok() == canon(&base_r).ok()
    {
        return Some(Form::SameBaseLog {
            left_arg: arg_l.clone(),
            right_arg: arg_r.clone(),
            base: base_l,
        });
    }
    log_parts(left).map(|(argument, base)| Form::Logarithmic {
        argument: argument.clone(),
        base,
        constant: right.clone(),
    })
}
fn exact_log(argument: &QuadSurd, base: &QuadSurd) -> Option<QuadSurd> {
    if !argument.b().is_zero() || !base.b().is_zero() {
        return None;
    }
    let target = argument.a();
    let radix = base.a();
    if !radix.is_positive() || radix.is_one() || !target.is_positive() {
        return None;
    }
    let mut power = Rat::one();
    for exponent in 0..=64i64 {
        if power == *target {
            return Some(QuadSurd::from_rat(&Rat::from_i64(exponent)));
        }
        power = power.checked_mul(radix).ok()?;
    }
    let mut power = Rat::one();
    for exponent in 1..=64i64 {
        power = power.checked_div(radix).ok()?;
        if power == *target {
            return Some(QuadSurd::from_rat(&Rat::from_i64(-exponent)));
        }
    }
    None
}
fn radical_holds(
    op: RelOp,
    radicand: &UniPoly,
    other: &UniPoly,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let value = radicand.eval_surd(point)?;
    let rhs = other.eval_surd(point)?;
    if value.sign_real()? == Ordering::Less {
        return Ok(false);
    }
    if rhs.sign_real()? == Ordering::Less {
        return Ok(holds(op, Ordering::Greater));
    }
    Ok(holds(
        op,
        value.checked_sub(&rhs.checked_pow(2)?)?.sign_real()?,
    ))
}
fn radical(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    original_op: RelOp,
    radicand: &Expr,
    other: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(inner) = UniPoly::from_expr(radicand, var)? else {
        return Ok(None);
    };
    let Some(rhs) = UniPoly::from_expr(other, var)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&inner)?;
    critical.extend(roots_of(&rhs)?);
    let squared = Expr::add(vec![
        radicand.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::pow(other.clone(), Expr::int(2))]),
    ]);
    let Some(shifted) = UniPoly::from_expr(&squared, var)? else {
        return Ok(None);
    };
    critical.extend(roots_of(&shifted)?);
    let critical = sorted_roots(critical)?;
    let intervals = intervals_from_checks(
        &critical,
        |point| radical_holds(op, &inner, &rhs, point),
        |point| radical_holds(op, &inner, &rhs, point),
    )?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let chart_guards = vec![Constraint::non_negative(radicand.clone())];
    let result = finish(current, var, intervals, chart_guards.clone())?;
    super::m2_sign_chart::attach(
        result,
        problem,
        var,
        original_op,
        chart_points,
        &chart_guards,
    )
}
fn exponential(
    current: &Expr,
    op: RelOp,
    base: &Expr,
    exponent: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !is_valid_base(base) {
        return Ok(None);
    }
    let Some(poly) = UniPoly::from_expr(exponent, var)? else {
        return Ok(None);
    };
    let Some(value) = const_surd(constant) else {
        return Ok(None);
    };
    // Positive exponential base is defined for all real exponents and strictly positive.
    if value.sign_real()? != Ordering::Greater {
        let intervals = if matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        };
        return finish(current, var, intervals, Vec::new());
    }
    let Some(radix) = const_surd(base) else {
        return Ok(None);
    };
    let Some(log) = exact_log(&value, &radix) else {
        return Ok(None);
    };
    if !log.b().is_zero() {
        return Ok(None);
    }
    let shifted = Expr::add(vec![
        exponent.clone(),
        Expr::mul(vec![Expr::int(-1), log.to_expr()]),
    ]);
    let Some(shifted) = UniPoly::from_expr(&shifted, var)? else {
        return Ok(None);
    };
    let critical = sorted_roots(roots_of(&shifted)?)?;
    let base_order = radix
        .checked_sub(&QuadSurd::from_rat(&Rat::one()))?
        .sign_real()?;
    let effective = if base_order == Ordering::Greater {
        op
    } else {
        super::ineq_extra::flip_op(op)
    };
    let check = |point: &QuadSurd| {
        Ok(holds(
            effective,
            poly.eval_surd(point)?.checked_sub(&log)?.sign_real()?,
        ))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    finish(current, var, intervals, Vec::new())
}
fn logarithmic(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    argument: &Expr,
    base: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((original_op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    if !is_valid_base(base) {
        return Ok(None);
    }
    if let Expr::Func(FuncKind::Abs, args) = argument
        && let [inner] = args.as_slice()
    {
        return super::ineq_trans_cmp::abs_log_ineq(
            current,
            problem,
            op,
            original_op,
            inner,
            base,
            constant,
            var,
        );
    }
    let Some(poly) = UniPoly::from_expr(argument, var)? else {
        return Ok(None);
    };
    let Some(bound) = const_surd(&canon(&Expr::pow(base.clone(), constant.clone()))?) else {
        return linear_symbolic_log(current, op, argument, base, constant, var);
    };
    if !bound.b().is_zero() {
        return Ok(None);
    }
    let Some(order) = base_order(base)? else {
        return Ok(None);
    };
    let shifted = Expr::add(vec![
        argument.clone(),
        Expr::mul(vec![Expr::int(-1), bound.to_expr()]),
    ]);
    let Some(shifted) = UniPoly::from_expr(&shifted, var)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&poly)?;
    critical.extend(roots_of(&shifted)?);
    let critical = sorted_roots(critical)?;
    let effective = if order == Ordering::Greater {
        op
    } else {
        super::ineq_extra::flip_op(op)
    };
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let value = poly.eval_surd(point)?;
        if value.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
        Ok(holds(effective, value.checked_sub(&bound)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let chart_guards = vec![Constraint::positive(argument.clone())];
    let result = finish(current, var, intervals, chart_guards.clone())?;
    super::m2_sign_chart::attach(
        result,
        problem,
        var,
        original_op,
        chart_points,
        &chart_guards,
    )
}

/// Solves `log_b(a*x + c) op k` when `b^k` is a positive non-surd constant (such as `e^(-2)`).
fn linear_symbolic_log(
    current: &Expr,
    op: RelOp,
    argument: &Expr,
    base: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(argument, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(1) {
        return Ok(None);
    }
    let Some(c_rat) = crate::canon::eval::as_rat(&canon(constant)?) else {
        return Ok(None);
    };
    let Some(order) = base_order(base)? else {
        return Ok(None);
    };
    let a = poly.coeff(1);
    let b = poly.coeff(0);
    if a.is_zero() {
        return Ok(None);
    }
    let target = canon(&Expr::pow(base.clone(), Expr::Rat(c_rat)))?;
    let x0 = canon(&Expr::Rat(
        b.neg_val()
            .checked_div(&a)
            .map_err(super::poly_extract::num_error)?,
    ))?;
    let x1 = canon(&Expr::mul(vec![
        Expr::add(vec![target, Expr::Rat(b.neg_val())]),
        Expr::Rat(
            Rat::one()
                .checked_div(&a)
                .map_err(super::poly_extract::num_error)?,
        ),
    ]))?;
    let effective = if order == Ordering::Greater {
        op
    } else {
        super::ineq_extra::flip_op(op)
    };
    let intervals = linear_log_intervals(a.is_positive(), effective, x0, x1)?;
    finish(
        current,
        var,
        intervals,
        vec![Constraint::positive(argument.clone())],
    )
}

fn linear_log_intervals(
    positive_slope: bool,
    op: RelOp,
    x0: Expr,
    x1: Expr,
) -> Result<Vec<Interval>, Unsupported> {
    if positive_slope {
        match op {
            RelOp::Lt => Ok(vec![Interval::new(Bound::open(x0), Bound::open(x1))?]),
            RelOp::Le => Ok(vec![Interval::new(Bound::open(x0), Bound::closed(x1))?]),
            RelOp::Gt => Ok(vec![Interval::new(Bound::open(x1), Bound::pos_inf())?]),
            RelOp::Ge => Ok(vec![Interval::new(Bound::closed(x1), Bound::pos_inf())?]),
            RelOp::Neq => Ok(vec![
                Interval::new(Bound::open(x0), Bound::open(x1.clone()))?,
                Interval::new(Bound::open(x1), Bound::pos_inf())?,
            ]),
            RelOp::Eq => Ok(Vec::new()),
        }
    } else {
        match op {
            RelOp::Lt => Ok(vec![Interval::new(Bound::open(x1), Bound::open(x0))?]),
            RelOp::Le => Ok(vec![Interval::new(Bound::closed(x1), Bound::open(x0))?]),
            RelOp::Gt => Ok(vec![Interval::new(Bound::neg_inf(), Bound::open(x1))?]),
            RelOp::Ge => Ok(vec![Interval::new(Bound::neg_inf(), Bound::closed(x1))?]),
            RelOp::Neq => Ok(vec![
                Interval::new(Bound::neg_inf(), Bound::open(x1.clone()))?,
                Interval::new(Bound::open(x1), Bound::open(x0))?,
            ]),
            RelOp::Eq => Ok(Vec::new()),
        }
    }
}

/// Solves single-step radical, exponential and logarithmic inequalities.
pub(crate) fn transcendental_solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((op, form)) = parse_form(problem, var) else {
        return super::ineq_trans_quad::quad_exp_ineq(current, problem, var);
    };
    let Some((original_op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    match form {
        Form::Radical { radicand, other } => {
            radical(current, problem, op, original_op, &radicand, &other, var)
        }
        Form::ExpPowerBases {
            base_l,
            exp_l,
            base_r,
            exp_r,
        } => super::ineq_trans_cmp::exp_power_bases(
            current, op, &base_l, &exp_l, &base_r, &exp_r, var,
        ),
        Form::Exponential {
            base,
            exponent,
            constant,
        } => exponential(current, op, &base, &exponent, &constant, var),
        Form::SameBaseLog {
            left_arg,
            right_arg,
            base,
        } => super::ineq_trans_cmp::same_base_log(
            current, problem, op, &left_arg, &right_arg, &base, var,
        ),
        Form::Logarithmic {
            argument,
            base,
            constant,
        } => logarithmic(current, problem, op, &argument, &base, &constant, var),
    }
}
