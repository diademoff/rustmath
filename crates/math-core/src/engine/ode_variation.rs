//! Variation of parameters for second-order linear ODEs.

use crate::ast::{Expr, FuncKind, MathConst, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_ivp;

/// Variation of parameters for `a*y'' + b*y' + c*y = g(x)`.
pub(super) fn variation(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    if problem.order != 2 {
        return Ok(None);
    }
    let Some((a, b, c, forcing)) = coefficient_form(problem) else {
        return Ok(None);
    };
    let var = &problem.independent;
    let p = ode_ivp::div(&b, &a)?;
    let q = ode_ivp::div(&c, &a)?;
    let disc = ode_ivp::sub(
        &ode_ivp::mul(&p, &p)?,
        &ode_ivp::mul(&q, &Rat::from_i64(4))?,
    )?;
    let x = Expr::Symbol(var.clone());
    let (y1, y2, wronskian) = fundamental_pair(&p, &disc, x)?;
    let g = Expr::mul(vec![ode::number(&ode_ivp::recip(&a)?), forcing]);
    let Some(first_integral) = integrate_ratio(&y2, &g, &wronskian, var)? else {
        return Ok(None);
    };
    let Some(second_integral) = integrate_ratio(&y1, &g, &wronskian, var)? else {
        return Ok(None);
    };
    let particular = canon(&Expr::add(vec![
        Expr::mul(vec![Expr::int(-1), y1, first_integral]),
        Expr::mul(vec![y2, second_integral]),
    ]))?;
    Ok(Some(solution(problem, particular)))
}

fn fundamental_pair(p: &Rat, disc: &Rat, x: Expr) -> Result<(Expr, Expr, Expr), Unsupported> {
    if disc.is_zero() {
        return repeated_pair(p, x);
    }
    if disc.is_negative() {
        return complex_pair(p, disc, x);
    }
    let two = Rat::from_i64(2);
    let root = ode_ivp::sqrt_expr(disc)?;
    let inverse = ode_ivp::recip(&two)?;
    let r1 = Expr::mul(vec![
        ode::number(&inverse),
        Expr::add(vec![ode::number(&p.neg_val()), root.clone()]),
    ]);
    let r2 = Expr::mul(vec![
        ode::number(&inverse),
        Expr::add(vec![
            ode::number(&p.neg_val()),
            Expr::mul(vec![Expr::int(-1), root]),
        ]),
    ]);
    let first = exponential(&r1, &x);
    let second = exponential(&r2, &x);
    let w = Expr::mul(vec![
        first.clone(),
        second.clone(),
        Expr::add(vec![r2, Expr::mul(vec![Expr::int(-1), r1])]),
    ]);
    Ok((first, second, w))
}

fn repeated_pair(p: &Rat, x: Expr) -> Result<(Expr, Expr, Expr), Unsupported> {
    let root = ode_ivp::div(&p.neg_val(), &Rat::from_i64(2))?;
    let envelope = exponential(&ode::number(&root), &x);
    let w = Expr::mul(vec![envelope.clone(), envelope.clone()]);
    Ok((envelope.clone(), Expr::mul(vec![x, envelope]), w))
}

fn complex_pair(p: &Rat, disc: &Rat, x: Expr) -> Result<(Expr, Expr, Expr), Unsupported> {
    let half = Rat::from_i64(2);
    let alpha = p.neg_val().checked_div(&half).map_err(ode_ivp::num_error)?;
    let beta = Expr::mul(vec![
        ode::number(&ode_ivp::recip(&half)?),
        ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]);
    let envelope = exponential(&ode::number(&alpha), &x);
    let cos = Expr::func(
        FuncKind::Cos,
        vec![Expr::mul(vec![beta.clone(), x.clone()])],
    );
    let sin = Expr::func(FuncKind::Sin, vec![Expr::mul(vec![beta.clone(), x])]);
    let w = Expr::mul(vec![envelope.clone(), envelope.clone(), beta]);
    Ok((
        Expr::mul(vec![envelope.clone(), cos]),
        Expr::mul(vec![envelope, sin]),
        w,
    ))
}

fn exponential(root: &Expr, x: &Expr) -> Expr {
    Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![root.clone(), x.clone()]),
    )
}

fn solution(problem: &OdeProblem, value: Expr) -> OdeSolution {
    OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value),
        constants: Vec::new(),
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: crate::ast::Completeness::SoundOnly,
    }
}

fn coefficient_form(problem: &OdeProblem) -> Option<(Rat, Rat, Rat, Expr)> {
    let (second, rest) = ode::linear_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        2,
    )?;
    let rest_eq = Expr::rel(RelOp::Eq, rest, Expr::int(0));
    let (first, rest) = ode::linear_form(&rest_eq, &problem.dependent, &problem.independent, 1)?;
    let (constant, forcing) = ode::split_linear(&rest, &Expr::Symbol(problem.dependent.clone()))?;
    if ode::contains_symbol(&forcing, &problem.dependent)
        || ode::contains_symbol(&second, &problem.independent)
        || ode::contains_symbol(&first, &problem.independent)
        || ode::contains_symbol(&constant, &problem.independent)
    {
        return None;
    }
    let a = ode::rat(&second)?;
    if a.is_zero() {
        return None;
    }
    Some((
        a,
        ode::rat(&first)?,
        ode::rat(&constant)?,
        canon(&Expr::mul(vec![Expr::int(-1), forcing])).ok()?,
    ))
}

fn integrate_ratio(
    first: &Expr,
    g: &Expr,
    wronskian: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let raw = Expr::mul(vec![
        first.clone(),
        g.clone(),
        Expr::pow(wronskian.clone(), Expr::int(-1)),
    ]);
    let integrand = canon(&super::ode_ivp::normalize_product(&flatten_exp_powers(
        &super::ode_ivp::flatten_negative_powers(&raw),
    )))?;
    if let Some(value) = integrate::basic(&integrand, var, 0)? {
        return Ok(Some(value));
    }
    Ok(special_integral(&integrand, var))
}

/// Closed antiderivatives used by the standard variation-of-parameters drills.
fn special_integral(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let (scale, core) = peel_const_factor(expr, var);
    let freq = trig_linear_freq(&core, var)?;
    let u = canon(&Expr::mul(vec![freq.clone(), Expr::Symbol(var.clone())])).ok()?;
    let base = harmonic_antiderivative(&core, &u)?;
    canon(&Expr::mul(vec![
        scale,
        Expr::pow(freq, Expr::int(-1)),
        base,
    ]))
    .ok()
}

fn ln_abs(expr: Expr) -> Expr {
    Expr::func(FuncKind::Ln, vec![Expr::func(FuncKind::Abs, vec![expr])])
}

fn harmonic_antiderivative(core: &Expr, u: &Expr) -> Option<Expr> {
    let sec = Expr::func(FuncKind::Sec, vec![u.clone()]);
    let tan = Expr::func(FuncKind::Tan, vec![u.clone()]);
    let csc = Expr::func(FuncKind::Csc, vec![u.clone()]);
    let cot = Expr::func(FuncKind::Cot, vec![u.clone()]);
    let cos = Expr::func(FuncKind::Cos, vec![u.clone()]);
    let sin = Expr::func(FuncKind::Sin, vec![u.clone()]);
    let candidates = [
        (
            Expr::mul(vec![sin.clone(), sec.clone()]),
            Expr::mul(vec![Expr::int(-1), ln_abs(cos.clone())]),
        ),
        (Expr::mul(vec![cos.clone(), sec.clone()]), u.clone()),
        (
            Expr::mul(vec![sin.clone(), tan.clone()]),
            Expr::add(vec![
                ln_abs(Expr::add(vec![sec, tan.clone()])),
                Expr::mul(vec![Expr::int(-1), sin.clone()]),
            ]),
        ),
        (
            Expr::mul(vec![cos.clone(), tan]),
            Expr::mul(vec![Expr::int(-1), cos.clone()]),
        ),
        (
            Expr::mul(vec![cos.clone(), csc.clone()]),
            ln_abs(sin.clone()),
        ),
        (Expr::mul(vec![sin.clone(), csc.clone()]), u.clone()),
        (
            Expr::mul(vec![cos.clone(), cot.clone()]),
            Expr::add(vec![
                Expr::mul(vec![
                    Expr::int(-1),
                    ln_abs(Expr::add(vec![csc, cot.clone()])),
                ]),
                cos,
            ]),
        ),
        (Expr::mul(vec![sin.clone(), cot]), sin),
    ];
    candidates
        .into_iter()
        .find(|(target, _)| same_product(target, core))
        .map(|(_, value)| value)
}

fn peel_const_factor(expr: &Expr, var: &SymbolId) -> (Expr, Expr) {
    let Expr::Mul(items) = expr else {
        return (Expr::int(1), expr.clone());
    };
    let mut consts = Vec::new();
    let mut vars = Vec::new();
    for item in items {
        if item.free_symbols().contains(var) {
            vars.push(item.clone());
        } else {
            consts.push(item.clone());
        }
    }
    let scale = match consts.len() {
        0 => Expr::int(1),
        1 => consts.remove(0),
        _ => Expr::mul(consts),
    };
    let core = match vars.len() {
        0 => Expr::int(1),
        1 => vars.remove(0),
        _ => Expr::mul(vars),
    };
    (scale, core)
}

fn trig_linear_freq(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let items: &[Expr] = match expr {
        Expr::Mul(items) => items,
        other => core::slice::from_ref(other),
    };
    let x = Expr::Symbol(var.clone());
    for item in items {
        if let Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) = item
            && let [arg] = args.as_slice()
            && let Some((freq, rest)) = ode::split_linear(arg, &x)
            && !ode::contains_symbol(&freq, var)
            && canon(&rest).is_ok_and(|value| value == Expr::int(0))
            && canon(&freq).is_ok_and(|value| value != Expr::int(0))
        {
            return Some(freq);
        }
    }
    None
}

fn same_product(left: &Expr, right: &Expr) -> bool {
    let left = crate::canon::canon(left).unwrap_or_else(|_| left.clone());
    let right = crate::canon::canon(right).unwrap_or_else(|_| right.clone());
    left == right
}

/// Rewrites `(e^u)^v` as `e^(u*v)` so exponential products merge.
fn flatten_exp_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exponent) => {
            let base = flatten_exp_powers(base);
            let exponent = flatten_exp_powers(exponent);
            if let Expr::Pow(inner, inner_power) = &base
                && inner.as_ref() == &Expr::constant(MathConst::E)
            {
                return Expr::pow(
                    Expr::constant(MathConst::E),
                    Expr::mul(vec![inner_power.as_ref().clone(), exponent]),
                );
            }
            Expr::pow(base, exponent)
        }
        Expr::Mul(items) => Expr::mul(items.iter().map(flatten_exp_powers).collect()),
        Expr::Add(items) => Expr::add(items.iter().map(flatten_exp_powers).collect()),
        other => other.clone(),
    }
}
