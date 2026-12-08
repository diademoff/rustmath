//! Direct and inverse Laplace transforms with an exact rational table.

use crate::ast::{
    Answer, Expr, FuncKind, MathConst, MethodId, Obligation, Opts, PhaseId, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::deriv_rules;
use super::kernels::{KernelOutcome, outcome};
use super::m4_laplace_inv::inverse_transform;
use super::ode;
use super::ode_ivp;

/// Extracts `(body, source, target)` from a transform call.
pub(super) fn parts(expr: &Expr) -> Option<(Expr, SymbolId, SymbolId, bool)> {
    let (kind, args) = match expr {
        Expr::Func(kind, args) => (*kind, args),
        _ => return None,
    };
    let [body, source, target] = args.as_slice() else {
        return None;
    };
    let Expr::Symbol(source) = source else {
        return None;
    };
    let Expr::Symbol(target) = target else {
        return None;
    };
    match kind {
        FuncKind::Laplace => Some((body.clone(), source.clone(), target.clone(), true)),
        FuncKind::InvLaplace => Some((body.clone(), source.clone(), target.clone(), false)),
        _ => None,
    }
}

/// Routes direct and inverse Laplace transforms.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let (_, source, target, direct) = parts(input)?;
    let method = if direct {
        MethodId::LaplaceTransform
    } else {
        MethodId::InverseLaplace
    };
    if opts.deriv_order().is_some() || opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    if let Some(forced) = opts.method()
        && forced != method
    {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    let target_vars = vec![if direct { target } else { source }];
    Some(Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(method),
        target: target_vars.first().cloned(),
        target_vars,
    }))
}

/// Phase plan of the Laplace methods.
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    match method {
        MethodId::LaplaceTransform => Some(&[PhaseId::LaplaceDirect, PhaseId::VerifyAnswer]),
        MethodId::InverseLaplace => Some(&[PhaseId::LaplaceInverse, PhaseId::VerifyAnswer]),
        _ => None,
    }
}

/// Solves one direct or inverse transform.
pub(super) fn solve(input: &Expr, direct: bool) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((body, source, target, actual)) = parts(input) else {
        return Ok(None);
    };
    if direct != actual {
        return Ok(None);
    }
    let value = if direct {
        direct_transform(&body, &source, &target)?
    } else {
        inverse_transform(&body, &source, &target)?
    };
    let value = canon(&value)?;
    let mut result = outcome(
        value.clone(),
        Obligation::LaplaceCheck,
        Some(Answer::Expr(value)),
        Vec::new(),
    );
    result.step.rule = Some(if direct {
        "laplace_direct"
    } else {
        "laplace_inverse"
    });
    Ok(Some(result))
}

fn direct_transform(body: &Expr, t: &SymbolId, s: &SymbolId) -> Result<Expr, Unsupported> {
    let s_expr = Expr::Symbol(s.clone());
    match body {
        Expr::Add(items) => {
            let terms = items
                .iter()
                .map(|item| direct_transform(item, t, s))
                .collect::<Result<Vec<_>, _>>()?;
            return canon(&Expr::add(terms));
        }
        Expr::Mul(items) => return direct_product(items, t, s),
        _ => {}
    }
    if !body.free_symbols().contains(t) {
        return canon(&Expr::mul(vec![
            body.clone(),
            Expr::pow(s_expr, Expr::int(-1)),
        ]));
    }
    if let Some(power) = power_of(body, t) {
        return n_factorial(power, s);
    }
    if let Expr::Func(kind, args) = body
        && args.len() == 1
        && let Some(coefficient) = linear_coefficient(&args[0], t)
    {
        return table(*kind, &coefficient, s_expr);
    }
    if let Some(coefficient) = exponential_rate(body, t) {
        return canon(&Expr::add(vec![
            s_expr,
            Expr::mul(vec![Expr::int(-1), ode::number(&coefficient)]),
        ]))
        .and_then(|denominator| canon(&Expr::pow(denominator, Expr::int(-1))));
    }
    if unknown_function(body, t) {
        return Err(Unsupported::OutOfScope("laplace_unknown_function"));
    }
    Err(Unsupported::OutOfScope("laplace_direct_form"))
}

fn direct_product(items: &[Expr], t: &SymbolId, s: &SymbolId) -> Result<Expr, Unsupported> {
    let mut constant = Vec::new();
    let mut shift = None;
    let mut power = 0u32;
    let mut core = Vec::new();
    for item in items {
        if !item.free_symbols().contains(t) {
            constant.push(item.clone());
        } else if let Some(rate) = exponential_rate(item, t) {
            shift = Some(rate);
        } else if let Some(value) = power_of(item, t) {
            power = value;
        } else {
            core.push(item.clone());
        }
    }
    if core.len() == items.len() {
        return Err(Unsupported::OutOfScope("laplace_direct_form"));
    }
    let base = if core.is_empty() {
        Expr::pow(Expr::Symbol(s.clone()), Expr::int(-1))
    } else if core.len() == 1 {
        direct_transform(&core[0], t, s)?
    } else {
        direct_transform(&Expr::mul(core), t, s)?
    };
    let mut value = if power > 0 {
        let mut current = base;
        for _ in 0..power {
            current = deriv_rules::differentiate(&current, s)?.0;
            current = canon(&Expr::mul(vec![Expr::int(-1), current]))?;
        }
        current
    } else {
        base
    };
    if let Some(rate) = shift {
        value = ode::substitute(
            &value,
            s,
            &Expr::add(vec![
                Expr::Symbol(s.clone()),
                Expr::mul(vec![Expr::int(-1), ode::number(&rate)]),
            ]),
        );
    }
    let coefficient = canon(&Expr::mul(constant))?;
    canon(&Expr::mul(vec![coefficient, value]))
}

fn power_of(expr: &Expr, t: &SymbolId) -> Option<u32> {
    let (coefficient, power) = ode_ivp::split_power(expr, t)?;
    if !ode::rat(&coefficient)?.is_one() || !power.is_integer() || power.is_negative() {
        return None;
    }
    u32::try_from(power.numer().to_i64()?).ok()
}

fn n_factorial(power: u32, s: &SymbolId) -> Result<Expr, Unsupported> {
    let mut factorial = Rat::one();
    for value in 1..=power {
        factorial = factorial
            .checked_mul(&Rat::from_i64(i64::from(value)))
            .map_err(num_error)?;
    }
    let denominator = Expr::pow(Expr::Symbol(s.clone()), Expr::int(i64::from(power) + 1));
    canon(&Expr::mul(vec![
        ode::number(&factorial),
        Expr::pow(denominator, Expr::int(-1)),
    ]))
}

fn exponential_rate(expr: &Expr, t: &SymbolId) -> Option<Rat> {
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    if base.as_ref() != &Expr::constant(MathConst::E) {
        return None;
    }
    linear_coefficient(exponent, t)
}

fn linear_coefficient(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let (coefficient, rest) = ode::split_linear(expr, &Expr::Symbol(var.clone()))?;
    ode::is_zero(&rest).then_some(())?;
    ode::rat(&coefficient)
}

fn table(kind: FuncKind, coefficient: &Rat, s: Expr) -> Result<Expr, Unsupported> {
    let w = ode::number(coefficient);
    let square = Expr::pow(s.clone(), Expr::int(2));
    let w_square = Expr::pow(w.clone(), Expr::int(2));
    let (numerator, denominator) = match kind {
        FuncKind::Sin => (w, Expr::add(vec![square, w_square])),
        FuncKind::Cos => (s, Expr::add(vec![square, w_square])),
        FuncKind::Sinh => (
            w,
            Expr::add(vec![square, Expr::mul(vec![Expr::int(-1), w_square])]),
        ),
        FuncKind::Cosh => (
            s,
            Expr::add(vec![square, Expr::mul(vec![Expr::int(-1), w_square])]),
        ),
        _ => return Err(Unsupported::OutOfScope("laplace_direct_form")),
    };
    canon(&Expr::mul(vec![
        numerator,
        Expr::pow(denominator, Expr::int(-1)),
    ]))
}

fn unknown_function(expr: &Expr, t: &SymbolId) -> bool {
    matches!(expr, Expr::FuncCall { args, .. } if args.iter().all(|arg| arg.free_symbols().contains(t)))
}

pub(super) fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
