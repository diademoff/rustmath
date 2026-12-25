//! Deterministic limit strategies: direct, algebraic, L'Hopital and Taylor.

use std::collections::BTreeSet;

use crate::ast::{
    Answer, DivergenceKind, Expr, FuncKind, MAX_EXPR_NODES, MathConst, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::rational;

use super::deriv_rules;
use super::kernels::KernelOutcome;
use super::limits_helpers::{self, LimitData, LimitValue};
use super::{limits_asym, taylor_series};

pub(super) use limits_helpers::{point_rat, value_parts};

/// Hard cap on L'Hopital derivative rounds.
pub(super) const MAX_LHOPITAL_STEPS: usize = 4;

#[path = "limits_mixed.rs"]
mod mixed;
#[path = "limits_complex.rs"]
mod sequence;
/// Dispatches one limit kernel by name.
pub(crate) fn solve(
    name: &str,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(data) = limits_helpers::extract(current, target) else {
        return Ok(None);
    };
    if name == "limit_algebraic"
        && super::limits_sum::contains_sum(&data.body)
        && let Some(out) = super::limits_sum::solve_sum_limit(current, &data)?
    {
        return Ok(Some(out));
    }
    if super::complex::contains_complex(&data.body) {
        return Ok(if name == "limit_algebraic" {
            sequence::solve(current, &data)
        } else {
            None
        });
    }
    if radical_outside_domain(&data.body, &data.var, &data.point, data.dir) {
        return Err(Unsupported::OutOfScope("limit_outside_real_domain"));
    }
    if let Some(out) = mixed::solve(name, &data)? {
        return Ok(Some(out));
    }
    if name != "limit_direct" && limits_helpers::has_var_abs(&data.body, &data.var) {
        if name != "limit_algebraic" {
            return Ok(None);
        }
        if let Some(out) = limits_helpers::solve_abs_limit(current, &data, evaluate)? {
            return Ok(Some(out));
        }
        return super::limits_nested_rad::solve_infinity_ext(current, &data);
    }
    let Some(value) = evaluate(name, &data)? else {
        return match name {
            "limit_algebraic" => super::limits_nested_rad::solve_infinity_ext(current, &data),
            "limit_lhopital" => match super::limits_param::solve_param_lhopital(current, &data)? {
                Some(out) => Ok(Some(out)),
                None => super::limits_log_pow::solve(&data),
            },
            _ => Ok(None),
        };
    };
    Ok(Some(super::m3_limit_steps::build(
        name, current, &data, value,
    )?))
}

fn evaluate(name: &str, data: &LimitData) -> Result<Option<LimitValue>, Unsupported> {
    match name {
        "limit_direct" => direct(data),
        "limit_algebraic" => algebraic(data),
        "limit_lhopital" => lhopital(data),
        "limit_taylor" => taylor_method(data),
        _ => Ok(None),
    }
}

fn direct(data: &LimitData) -> Result<Option<LimitValue>, Unsupported> {
    if !data.body.free_symbols().contains(&data.var) {
        if let Ok(value) = canon(&data.body)
            && is_defined_real_const(&value)
        {
            return Ok(Some(LimitValue::Finite(value)));
        }
        return Ok(None);
    }
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        return Ok(None);
    }
    let substituted_raw = limits_helpers::substitute(&data.body, &data.var, &data.point);
    if let Ok(substituted) = canon(&substituted_raw) {
        if let Some(value) = limits_helpers::constant_value(&substituted) {
            return Ok(Some(LimitValue::Finite(limits_helpers::rat_expr(&value))));
        }
        if is_defined_real_const(&substituted) {
            return Ok(Some(LimitValue::Finite(substituted)));
        }
    }
    let Some(x0) = point_rat(&data.point) else {
        return Ok(None);
    };
    if let Some(series) = taylor_series::limit_at_finite(&data.body, &data.var, &x0, data.dir) {
        let value = match series {
            taylor_series::SeriesLimit::Finite(_) => return Ok(None),
            taylor_series::SeriesLimit::PosInfinity => LimitValue::PosInfinity,
            taylor_series::SeriesLimit::NegInfinity => LimitValue::NegInfinity,
            taylor_series::SeriesLimit::DoesNotExist => LimitValue::DoesNotExist,
        };
        return Ok(Some(value));
    }
    if let Expr::Func(FuncKind::Ln, args) = &data.body
        && let Some(arg) = args.first()
        && let Some(slope) = limits_helpers::linear_zero_slope(arg, &data.var, &x0)
    {
        let valid_dir = if slope.is_positive() {
            crate::ast::LimitDir::Right
        } else {
            crate::ast::LimitDir::Left
        };
        return if data.dir == valid_dir {
            Ok(Some(LimitValue::NegInfinity))
        } else {
            Err(Unsupported::OutOfScope("log_outside_real_domain"))
        };
    }
    Ok(None)
}

/// True when a square/even root is negative on the approached side.
fn radical_outside_domain(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: crate::ast::LimitDir,
) -> bool {
    let Some(center) = point_rat(point) else {
        return false;
    };
    radical_violation(expr, var, &center, dir)
}

fn radical_violation(expr: &Expr, var: &SymbolId, center: &Rat, dir: crate::ast::LimitDir) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            side_negative(&args[0], var, center, dir)
                || radical_violation(&args[0], var, center, dir)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let even = super::steps_m1_arith::numeric(&args[0])
                .is_some_and(|v| v.is_integer() && limits_helpers::is_even_int(&v.numer()));
            (even && side_negative(&args[1], var, center, dir))
                || radical_violation(&args[1], var, center, dir)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => items
            .iter()
            .any(|item| radical_violation(item, var, center, dir)),
        Expr::Pow(base, exponent) => {
            let even_root = super::steps_m1_arith::numeric(exponent)
                .is_some_and(|v| limits_helpers::is_even_int(&v.denom()));
            (even_root && side_negative(base, var, center, dir))
                || radical_violation(base, var, center, dir)
                || radical_violation(exponent, var, center, dir)
        }
        Expr::Rel(_, left, right) => {
            radical_violation(left, var, center, dir) || radical_violation(right, var, center, dir)
        }
        _ => false,
    }
}

pub(super) fn side_negative(
    argument: &Expr,
    var: &SymbolId,
    center: &Rat,
    dir: crate::ast::LimitDir,
) -> bool {
    if let Some(neg) = limits_helpers::poly_side_negative(argument, var, center, dir) {
        return neg;
    }
    if matches!(
        super::functions_extrema::sign_at(argument, var, &limits_helpers::rat_expr(center)),
        Some(core::cmp::Ordering::Greater)
    ) {
        return false;
    }
    use crate::ast::LimitDir::{Both, Left, Right};
    let probes: &[i64] = match dir {
        Left => &[-1],
        Right => &[1],
        Both => &[-1, 1],
    };
    let Ok(epsilon) = Rat::new(
        crate::num::Int::from_i64(1),
        crate::num::Int::from_i64(1024),
    ) else {
        return false;
    };
    probes.iter().any(|sign| {
        let delta = epsilon.checked_mul(&Rat::from_i64(*sign)).ok();
        let Some(probe) = delta.and_then(|delta| center.checked_add(&delta).ok()) else {
            return false;
        };
        matches!(
            super::functions_extrema::sign_at(argument, var, &limits_helpers::rat_expr(&probe)),
            Some(core::cmp::Ordering::Less)
        )
    })
}

fn is_defined_real_const(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::E | MathConst::Pi) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(is_defined_real_const),
        Expr::Pow(base, exponent) => {
            if !is_defined_real_const(base) || !is_defined_real_const(exponent) {
                return false;
            }
            if let Some(base_rat) = as_rat(base) {
                if base_rat.is_zero() {
                    return as_rat(exponent).is_some_and(|exp| exp.is_positive());
                }
                if base_rat.is_negative() {
                    return as_rat(exponent).is_some_and(|exp| exp.is_integer());
                }
            }
            true
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Atan
            | FuncKind::Asinh
            | FuncKind::Erf
            | FuncKind::Si
            | FuncKind::FresnelS
            | FuncKind::FresnelC,
            args,
        ) => args.len() == 1 && is_defined_real_const(&args[0]),
        Expr::Func(FuncKind::Ln, args) => args.first().is_some_and(|arg| {
            as_rat(arg).is_some_and(|value| value.is_positive())
                || matches!(arg, Expr::Const(MathConst::E | MathConst::Pi))
        }),
        Expr::Func(FuncKind::Sqrt, args) => args.first().is_some_and(|arg| {
            as_rat(arg).is_some_and(|value| !value.is_negative())
                || matches!(arg, Expr::Const(MathConst::E | MathConst::Pi))
        }),
        _ => false,
    }
}

fn algebraic(data: &LimitData) -> Result<Option<LimitValue>, Unsupported> {
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        let positive = data.point.is_pos_infinity();
        let form = rational::extract_rational(&data.body, &data.var)
            .ok()
            .flatten();
        if form.is_none() && !has_radical(&data.body) {
            return Ok(None);
        }
        if let Some(val) = limits_asym::infinity_limit(&data.body, &data.var, positive) {
            return Ok(Some(val));
        }
        return Ok(form
            .as_ref()
            .and_then(|f| super::limits_nested_rad::rational_infinity_limit(f, positive)));
    }
    let Some(x0) = point_rat(&data.point) else {
        return Ok(None);
    };
    if let Some(form) = rational::extract_rational(&data.body, &data.var)?
        && let (Ok(numer), Ok(denom)) = (form.numer.eval_rat(&x0), form.denom.eval_rat(&x0))
        && !denom.is_zero()
    {
        let value = numer.checked_div(&denom).ok();
        return Ok(value.map(|value| LimitValue::Finite(limits_helpers::rat_expr(&value))));
    }
    if !has_radical(&data.body) {
        return Ok(None);
    }
    Ok(taylor_series::limit_at_finite(&data.body, &data.var, &x0, data.dir).map(series_value))
}

fn series_value(value: taylor_series::SeriesLimit) -> LimitValue {
    match value {
        taylor_series::SeriesLimit::Finite(value) => {
            LimitValue::Finite(limits_helpers::rat_expr(&value))
        }
        taylor_series::SeriesLimit::PosInfinity => LimitValue::PosInfinity,
        taylor_series::SeriesLimit::NegInfinity => LimitValue::NegInfinity,
        taylor_series::SeriesLimit::DoesNotExist => LimitValue::DoesNotExist,
    }
}

fn has_radical(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, _) => true,
        Expr::Pow(base, exponent) => has_radical(base) || has_radical(exponent),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => items.iter().any(has_radical),
        Expr::Func(_, args) => args.iter().any(has_radical),
        Expr::Rel(_, left, right) => has_radical(left) || has_radical(right),
        _ => false,
    }
}

fn lhopital(data: &LimitData) -> Result<Option<LimitValue>, Unsupported> {
    if let Some(x0) = point_rat(&data.point) {
        return finite_lhopital(data, &x0);
    }
    if !data.point.is_pos_infinity() && !data.point.is_neg_infinity() {
        return Ok(None);
    }
    let positive = data.point.is_pos_infinity();
    let (mut numer, mut denom) = taylor_series::fraction(&data.body);
    let mut seen = BTreeSet::new();
    let mut current = data.body.clone();
    for _ in 0..MAX_LHOPITAL_STEPS {
        if current.node_count() > MAX_EXPR_NODES || !seen.insert(current.clone()) {
            return Ok(None);
        }
        let top = limits_asym::infinity_limit(&numer, &data.var, positive);
        let bottom = limits_asym::infinity_limit(&denom, &data.var, positive);
        if !diverges(&top) || !diverges(&bottom) {
            return Ok(limits_asym::infinity_limit(&current, &data.var, positive));
        }
        let Some(next) = differentiate_ratio(&numer, &denom, &data.var)? else {
            return Ok(None);
        };
        (numer, denom, current) = next;
    }
    Ok(None)
}

fn finite_lhopital(data: &LimitData, x0: &Rat) -> Result<Option<LimitValue>, Unsupported> {
    let (mut numer, mut denom) = taylor_series::fraction(&data.body);
    let mut seen = BTreeSet::new();
    let mut current = data.body.clone();
    for round in 0..MAX_LHOPITAL_STEPS {
        if current.node_count() > MAX_EXPR_NODES || !seen.insert(current.clone()) {
            return Ok(None);
        }
        let top = limits_helpers::value_at(&numer, &data.var, x0);
        let bottom = limits_helpers::value_at(&denom, &data.var, x0);
        if let (Some(top), Some(bottom)) = (top, bottom) {
            if !bottom.is_zero() {
                if round == 0 {
                    return Ok(None);
                }
                let Some(value) = top.checked_div(&bottom).ok() else {
                    return Ok(None);
                };
                return Ok(Some(LimitValue::Finite(limits_helpers::rat_expr(&value))));
            }
            if !top.is_zero() {
                return Ok(None);
            }
        } else if round > 0 {
            return symbolic_lhopital_value(&numer, &denom, &data.var, x0);
        } else {
            return Ok(None);
        }
        let Some(next) = differentiate_ratio(&numer, &denom, &data.var)? else {
            return Ok(None);
        };
        (numer, denom, current) = next;
    }
    Ok(None)
}

fn symbolic_lhopital_value(
    numer: &Expr,
    denom: &Expr,
    var: &SymbolId,
    x0: &Rat,
) -> Result<Option<LimitValue>, Unsupported> {
    let pt = limits_helpers::rat_expr(x0);
    let Ok(top) = canon(&limits_helpers::substitute(numer, var, &pt)) else {
        return Ok(None);
    };
    let Ok(bot) = canon(&limits_helpers::substitute(denom, var, &pt)) else {
        return Ok(None);
    };
    if !is_defined_real_const(&top) || !is_nonzero_real_const(&bot) {
        return Ok(None);
    }
    let quotient = canon(&Expr::mul(vec![top, Expr::pow(bot, Expr::int(-1))]))?;
    Ok(Some(LimitValue::Finite(quotient)))
}

fn is_nonzero_real_const(expr: &Expr) -> bool {
    if as_rat(expr).is_some_and(|v| !v.is_zero()) {
        return true;
    }
    if matches!(expr, Expr::Const(MathConst::E | MathConst::Pi)) {
        return true;
    }
    if let Expr::Func(FuncKind::Ln, args) = expr
        && let [arg] = args.as_slice()
    {
        return as_rat(arg).is_some_and(|v| v.is_positive() && !v.is_one());
    }
    if let Expr::Mul(items) = expr {
        return !items.is_empty() && items.iter().all(is_nonzero_real_const);
    }
    false
}

pub(super) fn differentiate_ratio(
    numer: &Expr,
    denom: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Expr, Expr)>, Unsupported> {
    let (top, _) = deriv_rules::differentiate(numer, var)?;
    let (bottom, _) = deriv_rules::differentiate(denom, var)?;
    let top = canon(&top)?;
    let bottom = canon(&bottom)?;
    if matches!(&bottom, Expr::Int(v) if v.is_zero())
        || matches!(&bottom, Expr::Rat(v) if v.is_zero())
    {
        return Ok(None);
    }
    let ratio = canon(&Expr::mul(vec![
        top.clone(),
        Expr::pow(bottom.clone(), Expr::int(-1)),
    ]))?;
    Ok(Some((top, bottom, ratio)))
}

pub(super) fn diverges(value: &Option<LimitValue>) -> bool {
    matches!(
        value,
        Some(LimitValue::PosInfinity | LimitValue::NegInfinity)
    )
}

fn taylor_method(data: &LimitData) -> Result<Option<LimitValue>, Unsupported> {
    if let Some(x0) = point_rat(&data.point) {
        if let Some(value) = taylor_series::limit_at_finite(&data.body, &data.var, &x0, data.dir) {
            return Ok(Some(series_value(value)));
        }
        return Ok(super::m3_limit_laurent::laurent_limit(
            &data.body,
            &data.var,
            &data.point,
            data.dir,
        ));
    }
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        if let Some(value) =
            limits_helpers::power_infinity(&data.body, &data.var, data.point.is_pos_infinity())
        {
            return Ok(Some(value));
        }
        if rational::extract_rational(&data.body, &data.var)?.is_some() {
            return Ok(None);
        }
        return Ok(super::m3_limit_laurent::laurent_limit(
            &data.body,
            &data.var,
            &data.point,
            data.dir,
        ));
    }
    Ok(None)
}
