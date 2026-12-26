//! Radical, exponential and logarithmic inequality kernels.

use core::cmp::Ordering;

use crate::ast::{
    Bound, Constraint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{finish, relation, roots_of, sorted_roots};
use super::kernels::KernelOutcome;
use super::transcendental_eq::is_valid_base;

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
    if matches!(base, Expr::Const(MathConst::E | MathConst::Pi)) {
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
        degree: u32,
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
    if let Some((eff_op, degree, radicand, other)) =
        super::ineq_trans_rad::affine_single_radical(op, left, right)
    {
        return Some((
            eff_op,
            Form::Radical {
                degree,
                radicand,
                other,
            },
        ));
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
    if let Some((degree, radicand)) = super::ineq_steps::parse_radical_term(left) {
        return Some(Form::Radical {
            degree,
            radicand,
            other: right.clone(),
        });
    }
    if let (Expr::Pow(bl, el), Expr::Pow(br, er)) = (left, right)
        && (el.free_symbols().contains(var) || er.free_symbols().contains(var))
        && !super::ineq_trans_cmp::constant_power_bound(left, right)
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
pub(super) fn exact_log(argument: &QuadSurd, base: &QuadSurd) -> Option<QuadSurd> {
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
fn exponential(
    current: &Expr,
    problem: &Expr,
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
        return super::ineq_exp_prod::exp_product_or_factored(current, problem, var);
    };
    let Some(value) = const_surd(constant) else {
        return Ok(None);
    };
    // Positive exponential base is defined for all real exponents and strictly positive.
    if value.sign_real()? != Ordering::Greater {
        return super::ineq_trans_cmp::positive_power(current, problem, var, op);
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
    let intervals = super::ineq_steps::exponential_intervals(op, &radix, &log, &poly, &critical)?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let Some((original_op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let result = finish(current, var, intervals, Vec::new())?;
    let steps = super::ineq_steps::exponential_steps(current, var, base, constant, &log, &critical);
    super::ineq_steps::attach_chart(result, problem, var, original_op, chart_points, &[], steps)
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
    if let Some(poly) = UniPoly::from_expr(argument, var)? {
        let Some(bound) = const_surd(&canon(&Expr::pow(base.clone(), constant.clone()))?) else {
            return linear_symbolic_log(current, op, argument, base, constant, var);
        };
        let Some(order) = bound
            .b()
            .is_zero()
            .then(|| base_order(base))
            .transpose()?
            .flatten()
        else {
            return Ok(None);
        };
        let effective = if order == Ordering::Greater {
            op
        } else {
            super::ineq_extra::flip_op(op)
        };
        let result = super::ineq_trans_cmp::finish_log_poly(
            current,
            problem,
            original_op,
            effective,
            argument,
            &poly,
            &bound,
            var,
        )?;
        let Some(critical) = super::ineq_steps::log_critical(&poly, argument, &bound, var)? else {
            return Ok(result);
        };
        let steps = super::ineq_steps::log_steps(current, var, argument, &critical);
        return Ok(result.map(|outcome| super::ineq_steps::prepend(outcome, steps)));
    }
    super::ineq_trans_rat::non_poly_log_ineq(
        current,
        problem,
        op,
        original_op,
        argument,
        base,
        constant,
        var,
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
    let simplified =
        super::ineq_steps::simplified_linear_guard(argument, var, RelOp::Gt, RelOp::Lt);
    let result = finish(
        current,
        var,
        intervals,
        vec![Constraint::positive(argument.clone())],
    )?;
    let guard = super::ineq_steps::domain_guard(
        current,
        "ineq_log_domain",
        Constraint::positive(argument.clone()),
        simplified,
    );
    Ok(result.map(|outcome| super::ineq_steps::prepend(outcome, vec![guard])))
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
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(problem) {
        return Err(Unsupported::OutOfScope("inequality_zero_power_domain"));
    }
    if let Some(out) = super::ineq_chart::solve(current, problem, var) {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_varbase::solve_varbase(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some((op, form)) = parse_form(problem, var)
        && let Some((original_op, _, _)) = relation(problem)
        && let Some(out) = dispatch_form(current, problem, op, original_op, form, var)?
    {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_trans_rad::solve_rational_sqrt(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_trans_rat::log_sum_ineq(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_log_sum::solve_log_rationalized(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_log_atom::solve_log_atom(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_outer_log::solve_outer_log(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_exp_subst::solve_exp_subst(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_trans_quad::quad_exp_ineq(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_exp_v43::solve_exp_v43(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_exp_prod::exp_product_or_factored(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_surd_linear::solve_surd_ineq(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_rad_ext::solve_rad_ext(current, problem, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::ineq_rad_pair::solve_rad_pair(current, problem, var)? {
        return Ok(Some(out));
    }
    super::ineq_exp_log_ext::solve_exp_log_ext(current, problem, var)
}

fn dispatch_form(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    original_op: RelOp,
    form: Form,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match form {
        Form::Radical {
            degree,
            radicand,
            other,
        } => super::ineq_steps::solve_nth_radical(
            current,
            problem,
            op,
            original_op,
            degree,
            &radicand,
            &other,
            var,
        ),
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
        } => exponential(current, problem, op, &base, &exponent, &constant, var),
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
