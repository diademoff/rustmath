//! Independent closed Laplace table used by the certificate checker.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;

use super::laplace_table_ext::{convolution_table, direct_table_linearized};
use super::tcb_gates_v3::{laplace_func_kind_allowed, laplace_power_shift_ok};
use super::{diff, eval};

pub(super) fn direct_table(time: &Expr, t: &SymbolId, s: &SymbolId) -> Option<Expr> {
    direct_table_with_depth(time, t, s, 0)
}

pub(super) fn direct_table_with_depth(
    time: &Expr,
    t: &SymbolId,
    s: &SymbolId,
    depth: usize,
) -> Option<Expr> {
    if let Expr::Add(items) = time {
        let terms = items
            .iter()
            .map(|item| direct_table_with_depth(item, t, s, depth))
            .collect::<Option<Vec<_>>>()?;
        return Some(Expr::add(terms));
    }
    if let Expr::Integral {
        body,
        var: Some(tau),
        bounds: Some((low, high)),
    } = time
        && eval::equivalent(low, &Expr::int(0))
        && high.as_ref() == &Expr::Symbol(t.clone())
    {
        return convolution_table(body, tau, t, s);
    }
    if let Expr::Mul(items) = time {
        if let Some(res) = product(items, t, s, depth) {
            return Some(res);
        }
        return direct_table_linearized(time, t, s, depth);
    }
    if !time.free_symbols().contains(t) {
        return Some(Expr::mul(vec![
            time.clone(),
            Expr::pow(Expr::Symbol(s.clone()), Expr::int(-1)),
        ]));
    }
    if let Some(power) = power(time, t) {
        return factorial(power, s);
    }
    if let Expr::Pow(base, exponent) = time
        && base.as_ref() == &Expr::constant(MathConst::E)
        && let Some((w, phi)) = linear_arg_parts(exponent, t)
    {
        let denominator = Expr::add(vec![
            Expr::Symbol(s.clone()),
            Expr::mul(vec![Expr::int(-1), w]),
        ]);
        let base_t = Expr::pow(denominator, Expr::int(-1));
        return Some(if eval::equivalent(&phi, &Expr::int(0)) {
            base_t
        } else {
            Expr::mul(vec![Expr::pow(Expr::constant(MathConst::E), phi), base_t])
        });
    }
    if let Expr::Func(kind, args) = time
        && let [argument] = args.as_slice()
        && let Some((w, phi)) = linear_arg(argument, t)
    {
        return partition_shifted(*kind, &w, &phi, s);
    }
    direct_table_linearized(time, t, s, depth)
}

fn flatten_mul_tcb(expr: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Mul(xs) = expr {
        for x in xs {
            flatten_mul_tcb(x, out);
        }
    } else {
        out.push(expr.clone());
    }
}

fn product(items: &[Expr], t: &SymbolId, s: &SymbolId, depth: usize) -> Option<Expr> {
    let mut flat = Vec::new();
    for item in items {
        flatten_mul_tcb(item, &mut flat);
    }
    let mut constants = Vec::new();
    let mut rates: Vec<Expr> = Vec::new();
    let mut power_value: u32 = 0;
    let mut core = Vec::new();
    for item in &flat {
        if !item.free_symbols().contains(t) {
            constants.push(item.clone());
        } else if let Expr::Pow(base, exponent) = item
            && base.as_ref() == &Expr::constant(MathConst::E)
        {
            let (w, phi) = linear_arg_parts(exponent, t)?;
            rates.push(w);
            if !eval::equivalent(&phi, &Expr::int(0)) {
                constants.push(Expr::pow(Expr::constant(MathConst::E), phi));
            }
        } else if let Some(value) = power(item, t) {
            power_value = power_value.checked_add(value)?;
            if !laplace_power_shift_ok(power_value) {
                return None;
            }
        } else {
            core.push(item.clone());
        }
    }
    let mut result = if core.is_empty() {
        factorial(power_value, s)?
    } else if core.len() == 1 {
        let base = direct_table_with_depth(&core[0], t, s, depth)?;
        power_shift(&base, power_value, s)?
    } else {
        return None;
    };
    if !rates.is_empty() {
        let rate_sum = Expr::add(rates);
        let shifted = Expr::add(vec![
            Expr::Symbol(s.clone()),
            Expr::mul(vec![Expr::int(-1), rate_sum]),
        ]);
        result = substitute(&result, &Expr::Symbol(s.clone()), &shifted);
    }
    Some(Expr::mul(vec![Expr::mul(constants), result]))
}

fn power_shift(expr: &Expr, power: u32, s: &SymbolId) -> Option<Expr> {
    let mut current = expr.clone();
    for _ in 0..power {
        current = diff::differentiate(&current, s).ok()?;
        current = Expr::mul(vec![Expr::int(-1), current]);
    }
    Some(current)
}

fn power(expr: &Expr, t: &SymbolId) -> Option<u32> {
    match expr {
        Expr::Symbol(name) if name == t => Some(1),
        Expr::Pow(base, exponent) if base.as_ref() == &Expr::Symbol(t.clone()) => {
            let Expr::Int(value) = exponent.as_ref() else {
                return None;
            };
            let integer = value.to_i64()?;
            (integer >= 0)
                .then(|| u32::try_from(integer).ok())
                .flatten()
        }
        _ => None,
    }
}

fn factorial(power: u32, s: &SymbolId) -> Option<Expr> {
    let mut value = Rat::one();
    for factor in 1..=power {
        value = value.checked_mul(&Rat::from_i64(i64::from(factor))).ok()?;
    }
    Some(Expr::mul(vec![
        number(&value),
        Expr::pow(
            Expr::pow(Expr::Symbol(s.clone()), Expr::int(i64::from(power) + 1)),
            Expr::int(-1),
        ),
    ]))
}

/// Splits `expr = w * t + phi` with `w`, `phi` free of `t` and `w` structurally non-zero.
fn linear_arg(expr: &Expr, t: &SymbolId) -> Option<(Expr, Expr)> {
    let (w, phi) = linear_arg_parts(expr, t)?;
    if eval::equivalent(&w, &Expr::int(0)) {
        return None;
    }
    Some((w, phi))
}

fn linear_arg_parts(expr: &Expr, t: &SymbolId) -> Option<(Expr, Expr)> {
    if !expr.free_symbols().contains(t) {
        return Some((Expr::int(0), expr.clone()));
    }
    if expr == &Expr::Symbol(t.clone()) {
        return Some((Expr::int(1), Expr::int(0)));
    }
    match expr {
        Expr::Add(items) => {
            let mut ws = Vec::new();
            let mut phis = Vec::new();
            for item in items {
                let (w, p) = linear_arg_parts(item, t)?;
                ws.push(w);
                phis.push(p);
            }
            Some((Expr::add(ws), Expr::add(phis)))
        }
        Expr::Mul(items) => {
            let mut dep = None;
            let mut rest = Vec::new();
            for item in items {
                if item.free_symbols().contains(t) {
                    if dep.is_some() {
                        return None;
                    }
                    dep = Some(item);
                } else {
                    rest.push(item.clone());
                }
            }
            let (w, p) = linear_arg_parts(dep?, t)?;
            if rest.is_empty() {
                Some((w, p))
            } else {
                let scale = Expr::mul(rest);
                Some((Expr::mul(vec![scale.clone(), w]), Expr::mul(vec![scale, p])))
            }
        }
        _ => None,
    }
}

fn partition_shifted(kind: FuncKind, w: &Expr, phi: &Expr, s: &SymbolId) -> Option<Expr> {
    if !laplace_func_kind_allowed(kind) {
        return None;
    }
    let s_expr = Expr::Symbol(s.clone());
    let square = Expr::pow(s_expr.clone(), Expr::int(2));
    let w_square = Expr::pow(w.clone(), Expr::int(2));
    let zero_phi = eval::equivalent(phi, &Expr::int(0));
    let (numerator, denominator) = match kind {
        FuncKind::Sin if zero_phi => (w.clone(), Expr::add(vec![square, w_square])),
        FuncKind::Cos if zero_phi => (s_expr, Expr::add(vec![square, w_square])),
        FuncKind::Sin => (
            Expr::add(vec![
                Expr::mul(vec![s_expr, Expr::func(FuncKind::Sin, vec![phi.clone()])]),
                Expr::mul(vec![
                    w.clone(),
                    Expr::func(FuncKind::Cos, vec![phi.clone()]),
                ]),
            ]),
            Expr::add(vec![square, w_square]),
        ),
        FuncKind::Cos => (
            Expr::add(vec![
                Expr::mul(vec![s_expr, Expr::func(FuncKind::Cos, vec![phi.clone()])]),
                Expr::mul(vec![
                    Expr::int(-1),
                    w.clone(),
                    Expr::func(FuncKind::Sin, vec![phi.clone()]),
                ]),
            ]),
            Expr::add(vec![square, w_square]),
        ),
        FuncKind::Sinh if zero_phi => (
            w.clone(),
            Expr::add(vec![square, Expr::mul(vec![Expr::int(-1), w_square])]),
        ),
        FuncKind::Cosh if zero_phi => (
            s_expr,
            Expr::add(vec![square, Expr::mul(vec![Expr::int(-1), w_square])]),
        ),
        _ => return None,
    };
    Some(Expr::mul(vec![
        numerator,
        Expr::pow(denominator, Expr::int(-1)),
    ]))
}

fn number(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

pub(super) fn substitute(expr: &Expr, target: &Expr, value: &Expr) -> Expr {
    if expr == target {
        return value.clone();
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, target, value))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, target, value))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, target, value),
            substitute(exponent, target, value),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute(arg, target, value))
                .collect(),
        ),
        other => other.clone(),
    }
}
