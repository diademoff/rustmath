//! Function domain collection and exact constraint evaluation.

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::functions::zeros;
use super::functions_asym::{const_interval, exact_sign_at};
use super::functions_extrema::value_at;

pub(super) fn minus_one(expr: Expr) -> Expr {
    Expr::add(vec![expr, Expr::int(-1)])
}

fn one_minus_square(expr: &Expr) -> Expr {
    Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(expr.clone(), Expr::int(2))]),
    ])
}

fn symbolic(expr: &Expr) -> bool {
    !expr.free_symbols().is_empty()
}

pub(super) fn collect_domain(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(base, exponent) => {
            power_guard(base, exponent, out);
            collect_domain(base, out);
            collect_domain(exponent, out);
        }
        Expr::Func(kind, args) => {
            function_guard(*kind, args, out);
            for arg in args {
                collect_domain(arg, out);
            }
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            for item in items {
                collect_domain(item, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_domain(left, out);
            collect_domain(right, out);
        }
        _ => {}
    }
}

pub(super) fn const_rat_exp(exponent: &Expr) -> Option<Rat> {
    match exponent {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ if !symbolic(exponent) => canon(exponent)
            .ok()
            .and_then(|c| crate::canon::eval::as_rat(&c)),
        _ => None,
    }
}

fn power_guard(base: &Expr, exponent: &Expr, out: &mut BTreeSet<Constraint>) {
    if let Some(value) = const_rat_exp(exponent) {
        if symbolic(base) {
            if value
                .denom()
                .checked_rem_euclid(&crate::num::Int::from_i64(2))
                .is_ok_and(|rem| rem.is_zero())
            {
                out.insert(Constraint::non_negative(base.clone()));
            }
            if value.is_negative() || value.is_zero() {
                out.insert(Constraint::non_zero(base.clone()));
            }
        }
        return;
    }
    if symbolic(base) {
        out.insert(Constraint::positive(base.clone()));
    }
}

fn function_guard(kind: FuncKind, args: &[Expr], out: &mut BTreeSet<Constraint>) {
    let Some(argument) = args.first() else {
        return;
    };
    match kind {
        FuncKind::Sqrt => {
            if symbolic(argument) {
                out.insert(Constraint::non_negative(argument.clone()));
            }
        }
        FuncKind::Root => {
            if let [degree, radicand] = args
                && symbolic(radicand)
                && match degree {
                    Expr::Int(value) => value
                        .to_i64()
                        .is_none_or(|value| value < 2 || value % 2 == 0),
                    _ => true,
                }
            {
                out.insert(Constraint::non_negative(radicand.clone()));
            }
        }
        FuncKind::Ln | FuncKind::Log10 => {
            out.insert(Constraint::positive(argument.clone()));
        }
        FuncKind::Log => {
            out.insert(Constraint::positive(argument.clone()));
            if let Some(base) = args.get(1)
                && symbolic(base)
            {
                out.insert(Constraint::positive(base.clone()));
                out.insert(Constraint::non_zero(minus_one(base.clone())));
            }
        }
        FuncKind::Tan | FuncKind::Sec => {
            out.insert(Constraint::non_zero(Expr::func(
                FuncKind::Cos,
                vec![argument.clone()],
            )));
        }
        FuncKind::Cot | FuncKind::Csc => {
            out.insert(Constraint::non_zero(Expr::func(
                FuncKind::Sin,
                vec![argument.clone()],
            )));
        }
        FuncKind::Asin | FuncKind::Acos => {
            out.insert(Constraint::non_negative(one_minus_square(argument)));
        }
        _ => {}
    }
}

fn constraint_holds(constraint: &Constraint, var: &SymbolId, point: &Expr) -> Option<bool> {
    let (expr, check): (&Expr, fn(core::cmp::Ordering) -> bool) = match constraint {
        Constraint::NonZero(expr) => (expr, |sign| sign != core::cmp::Ordering::Equal),
        Constraint::NonNegative(expr) => (expr, |sign| sign != core::cmp::Ordering::Less),
        Constraint::Positive(expr) => (expr, |sign| sign == core::cmp::Ordering::Greater),
        Constraint::Negative(expr) => (expr, |sign| sign == core::cmp::Ordering::Less),
        Constraint::Zero(expr) => (expr, |sign| sign == core::cmp::Ordering::Equal),
    };
    let sign = value_at(expr, var, point)
        .and_then(|value| value.sign_real().ok())
        .or_else(|| super::functions_asym::exact_sign_at(expr, var, point))?;
    Some(check(sign))
}

pub(super) fn in_domain(domain: &Domain, var: &SymbolId, point: &Expr) -> bool {
    domain
        .constraints
        .iter()
        .all(|item| constraint_holds(item, var, point) == Some(true))
}

/// Finds zeros of `ln(arg) = 0` (`arg - 1 = 0`), including exact linear or
/// reciprocal equations with `e`/`pi` power-monomial coefficients.
pub(super) fn log_zeros(arg: &Expr, var: &SymbolId) -> Result<Vec<Expr>, Unsupported> {
    let shifted = minus_one(arg.clone());
    let mut values = zeros(&shifted, var)?;
    if values.is_empty()
        && let Some(root) = linear_or_reciprocal_zero(&shifted, var)
    {
        values.push(root);
    }
    Ok(values)
}

fn linear_or_reciprocal_zero(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let canonical = canon(expr).ok()?;
    let terms = match &canonical {
        Expr::Add(items) => items.as_slice(),
        single => std::slice::from_ref(single),
    };
    let (mut c0, mut c1, mut cm1) = (Vec::new(), Vec::new(), Vec::new());
    for term in terms {
        match power_of_var(term, var, 0)? {
            (0, coeff) => c0.push(coeff),
            (1, coeff) => c1.push(coeff),
            (-1, coeff) => cm1.push(coeff),
            _ => return None,
        }
    }
    let a = canon(&if c0.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(c0)
    })
    .ok()?;
    if !c1.is_empty() && cm1.is_empty() {
        let b = canon(&Expr::add(c1)).ok()?;
        if b == Expr::int(0) || !is_const_power_monomial(&a) || !is_const_power_monomial(&b) {
            return None;
        }
        return canon(&Expr::mul(vec![
            Expr::int(-1),
            a,
            Expr::pow(b, Expr::int(-1)),
        ]))
        .ok();
    }
    if !cm1.is_empty() && c1.is_empty() {
        if a == Expr::int(0) || !is_const_power_monomial(&a) {
            return None;
        }
        let b = canon(&Expr::add(cm1)).ok()?;
        if b == Expr::int(0) || !is_const_power_monomial(&b) {
            return None;
        }
        return canon(&Expr::mul(vec![
            Expr::int(-1),
            b,
            Expr::pow(a, Expr::int(-1)),
        ]))
        .ok();
    }
    None
}

fn is_const_power_monomial(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::E | MathConst::Pi) => true,
        Expr::Mul(items) => !items.is_empty() && items.iter().all(is_const_power_monomial),
        Expr::Pow(base, exp) => {
            matches!(base.as_ref(), Expr::Const(MathConst::E | MathConst::Pi))
                && matches!(exp.as_ref(), Expr::Int(_) | Expr::Rat(_))
        }
        _ => false,
    }
}

fn power_of_var(expr: &Expr, var: &SymbolId, depth: usize) -> Option<(i32, Expr)> {
    if depth > 64 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return Some((0, expr.clone()));
    }
    match expr {
        Expr::Symbol(name) if name == var => Some((1, Expr::int(1))),
        Expr::Pow(base, exp)
            if matches!(base.as_ref(), Expr::Symbol(name) if name == var)
                && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1)) =>
        {
            Some((-1, Expr::int(1)))
        }
        Expr::Mul(items) => {
            let mut deg = 0i32;
            let mut coeffs = Vec::new();
            for item in items {
                let (d, c) = power_of_var(item, var, depth + 1)?;
                deg = deg.checked_add(d)?;
                if c != Expr::int(1) {
                    coeffs.push(c);
                }
            }
            let coeff = if coeffs.is_empty() {
                Expr::int(1)
            } else {
                Expr::mul(coeffs)
            };
            Some((deg, coeff))
        }
        _ => None,
    }
}

fn contains_abs_or_sign(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs | FuncKind::Sign, _))
        || expr.any_child(contains_abs_or_sign)
}

fn local_abs_branch_engine(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = local_abs_branch_engine(&args[0], var, point, right, next)?;
            let sign = local_expr_sign_engine(&inner, var, point, right)?;
            Some(if sign == Ordering::Less {
                Expr::mul(vec![Expr::int(-1), inner])
            } else {
                inner
            })
        }
        Expr::Add(items) => items
            .iter()
            .map(|i| local_abs_branch_engine(i, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(items) => items
            .iter()
            .map(|i| local_abs_branch_engine(i, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            local_abs_branch_engine(b, var, point, right, next)?,
            local_abs_branch_engine(e, var, point, right, next)?,
        )),
        Expr::Func(kind, args) => args
            .iter()
            .map(|a| local_abs_branch_engine(a, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(|a| Expr::func(*kind, a)),
        other => Some(other.clone()),
    }
}

fn local_expr_sign_engine(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<Ordering> {
    let mut current = expr.clone();
    for order in 0..=4usize {
        if contains_abs_or_sign(&current) {
            return None;
        }
        let sign = exact_sign_at(&current, var, point)?;
        if sign != Ordering::Equal {
            return Some(if !right && order % 2 == 1 {
                sign.reverse()
            } else {
                sign
            });
        }
        current = super::deriv_rules::differentiate(&current, var).ok()?.0;
    }
    None
}

pub(super) fn local_side_sign_engine(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<Ordering> {
    let branch = local_abs_branch_engine(expr, var, point, right, 0)?;
    local_expr_sign_engine(&branch, var, point, right)
}

fn trig_nonzero_on_side_engine(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let Expr::Func(kind @ (FuncKind::Cos | FuncKind::Sin), args) = expr else {
        return false;
    };
    let [arg] = args.as_slice() else {
        return false;
    };
    let arg_at = super::ode::substitute(arg, var, point);
    let Some((lo, hi)) = const_interval(&arg_at, 0) else {
        return false;
    };
    let Some((pi_lo, pi_hi)) = const_interval(&Expr::Const(MathConst::Pi), 0) else {
        return false;
    };
    let (Ok(q_lo), Ok(q_hi)) = (
        lo.checked_div(if lo.is_negative() { &pi_lo } else { &pi_hi }),
        hi.checked_div(if hi.is_negative() { &pi_hi } else { &pi_lo }),
    ) else {
        return false;
    };
    let (s_lo, s_hi) = if *kind == FuncKind::Cos {
        let Ok(half) = Rat::from_i64(1).checked_div(&Rat::from_i64(2)) else {
            return false;
        };
        let (Ok(a), Ok(b)) = (q_lo.checked_sub(&half), q_hi.checked_sub(&half)) else {
            return false;
        };
        (a, b)
    } else {
        (q_lo, q_hi)
    };
    if s_lo.is_integer() || s_hi.is_integer() {
        return false;
    }
    let (Ok(f_lo), Ok(f_hi)) = (
        s_lo.numer().checked_div_euclid(&s_lo.denom()),
        s_hi.numer().checked_div_euclid(&s_hi.denom()),
    ) else {
        return false;
    };
    f_lo == f_hi
}

pub(super) fn domain_compatible_on_side(
    domain: &Domain,
    var: &SymbolId,
    point: &Expr,
    side: bool,
) -> bool {
    domain.constraints.iter().all(|c| match c {
        Constraint::Positive(u) => {
            local_side_sign_engine(u, var, point, side) == Some(Ordering::Greater)
        }
        Constraint::NonNegative(u) => {
            local_side_sign_engine(u, var, point, side) == Some(Ordering::Greater)
                || (u.free_symbols().is_empty()
                    && exact_sign_at(u, var, point) == Some(Ordering::Equal))
        }
        Constraint::Negative(u) => {
            local_side_sign_engine(u, var, point, side) == Some(Ordering::Less)
        }
        Constraint::Zero(u) => {
            u.free_symbols().is_empty() && exact_sign_at(u, var, point) == Some(Ordering::Equal)
        }
        Constraint::NonZero(u) => {
            matches!(
                local_side_sign_engine(u, var, point, side),
                Some(Ordering::Greater | Ordering::Less)
            ) || trig_nonzero_on_side_engine(u, var, point)
        }
    })
}

/// True when `input` is an explicit single-variable function definition `y = f(x)`
/// with no target variable or method override in `opts`.
pub(super) fn is_implicit_y_function(input: &Expr, opts: &crate::ast::Opts) -> bool {
    if opts.target_var().is_some()
        || opts.method().is_some()
        || opts.area_mode()
        || opts.deriv_order().is_some()
    {
        return false;
    }
    let Expr::Rel(crate::ast::RelOp::Eq, left, right) = input else {
        return false;
    };
    let Expr::Symbol(lhs_sym) = left.as_ref() else {
        return false;
    };
    if lhs_sym.as_str() != "y" || matches!(right.as_ref(), Expr::Symbol(_)) {
        return false;
    }
    let syms = right.free_symbols();
    let Some(x_sym) = syms.iter().next() else {
        return false;
    };
    if syms.len() != 1 || x_sym == lhs_sym || has_abs_under_frac_pow(right) {
        return false;
    }
    // Keep degree <= 2 polynomials `y = ax^2 + bx + c` on NeedsAssumption so FFI action hints
    // still offer conic classification, function analysis, and solve-for-variable choices.
    crate::poly::unipoly::UniPoly::from_expr(right, x_sym)
        .ok()
        .flatten()
        .is_none_or(|p| p.degree().is_some_and(|d| d > 2))
}

fn has_abs_under_frac_pow(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exp)
            if const_rat_exp(exp).is_some_and(|r| !r.is_integer())
                && contains_abs_or_sign(base) =>
        {
            true
        }
        other => other.any_child(has_abs_under_frac_pow),
    }
}
