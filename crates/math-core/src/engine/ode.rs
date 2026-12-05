//! ODE classification, dispatch, and shared exact-expression helpers.

use crate::ast::{
    Answer, Expr, MethodId, Obligation, OdeForm, Opts, PhaseId, SymbolId, Unsupported,
};
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, outcome};
use super::{ode_first, ode_ivp, ode_second};

pub(super) use super::ode_classify::{
    OdeProblem, analyze, derivative_form, is_zero, linear_form, split_linear,
};

fn is_ode_method(method: MethodId) -> bool {
    matches!(method, MethodId::OdeFirstOrder | MethodId::OdeSecondOrder)
}

/// Returns the ordered phases for the ODE methods.
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    is_ode_method(method).then_some(&[
        PhaseId::OdeSolveGeneral,
        PhaseId::OdeApplyIvp,
        PhaseId::VerifyAnswer,
    ])
}

/// Routes a detected ODE relation or system to its method.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let problem = match analyze(input) {
        Ok(Some(problem)) => problem,
        Ok(None) => return None,
        Err(error) => return Some(Err(error)),
    };
    if opts.deriv_order().is_some() {
        return Some(Err(Unsupported::OutOfScope("ode_deriv_order_conflict")));
    }
    if opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("area_m4_conflict")));
    }
    if let Some(method) = opts.method()
        && method != problem.method
    {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    Some(Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(problem.method),
        target_vars: Vec::new(),
        target: None,
    }))
}

/// Dispatches the ODE plan phases.
pub(super) fn phase(
    phase: PhaseId,
    method: MethodId,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::OdeSolveGeneral | PhaseId::OdeApplyIvp if is_ode_method(method) => {
            solve_kernel(problem)
        }
        _ => Ok(None),
    }
}

/// Dispatches the ODE YAML kernels by name.
pub(super) fn named_kernel(
    name: &str,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if name.starts_with("ode_") {
        solve_kernel(problem)
    } else {
        Ok(None)
    }
}

fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(parsed) = analyze(problem)? else {
        return Ok(None);
    };
    let general = match parsed.order {
        1 => ode_first::solve(&parsed)?,
        2 => ode_second::solve(&parsed)?,
        _ => None,
    };
    let Some(mut solution) = general else {
        return Ok(None);
    };
    if !parsed.conditions.is_empty() {
        if solution.form == OdeForm::Implicit {
            return Err(Unsupported::OutOfScope("ode_implicit_ivp"));
        }
        let Some(particular) = ode_ivp::apply(&solution, &parsed) else {
            return Ok(None);
        };
        solution = particular;
    }
    let relation = solution.relation.clone();
    let obligation = Obligation::OdeCheck {
        form: solution.form,
    };
    let mut args = match parsed.order {
        1 => super::steps_m4_series::ode_first_shapes(&parsed),
        _ => super::steps_m4_series::ode_second_shapes(&parsed),
    };
    args.extend(super::steps_m4_series::ode_forcing_shapes(&parsed));
    if args.contains(&relation) {
        args.retain(|item| *item != relation);
    }
    Ok(Some(outcome(
        relation,
        obligation,
        Some(Answer::Ode(solution)),
        args,
    )))
}

/// Splits `expr = k * symbol^n + rest` for a rational `n`.
/// Solves `expr = 0` for `symbol` when it is linear or a single power.
pub(super) fn solve_for_symbol(expr: &Expr, symbol: &SymbolId) -> Option<Expr> {
    let marker = Expr::Symbol(symbol.clone());
    if let Some((a, b)) = split_linear(expr, &marker)
        && !is_zero(&a)
        && !contains_symbol(&a, symbol)
        && let Some(value) = as_rat(&a)
    {
        if is_zero(&b) {
            return Some(Expr::int(0));
        }
        let numerator = Expr::mul(vec![Expr::int(-1), b]);
        let inverse = value.checked_recip().ok()?;
        return Some(Expr::mul(vec![rat_to_expr(&inverse), numerator]));
    }
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    for (index, item) in items.iter().enumerate() {
        let Some((coefficient, power)) = ode_ivp::split_power(item, symbol) else {
            continue;
        };
        if power.is_zero() || is_zero(&coefficient) {
            continue;
        }
        let rest = Expr::add(
            items
                .iter()
                .enumerate()
                .filter(|(other, _)| *other != index)
                .map(|(_, value)| value.clone())
                .collect(),
        );
        let rhs = Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(coefficient, Expr::int(-1)),
            rest,
        ]);
        return Some(Expr::pow(rhs, number(&power.checked_recip().ok()?)));
    }
    None
}

/// Replaces every exact occurrence of `target` with `replacement`.
pub(super) fn replace(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if expr == target {
        return replacement.clone();
    }
    match expr {
        Expr::Pow(base, exponent) => Expr::pow(
            replace(base, target, replacement),
            replace(exponent, target, replacement),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace(arg, target, replacement))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            replace(left, target, replacement),
            replace(right, target, replacement),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Replaces one symbol with an expression.
pub(super) fn substitute(expr: &Expr, symbol: &SymbolId, value: &Expr) -> Expr {
    replace(expr, &Expr::Symbol(symbol.clone()), value)
}

pub(super) fn contains_symbol(expr: &Expr, symbol: &SymbolId) -> bool {
    expr.free_symbols().contains(symbol)
}

pub(super) fn rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr)
}

pub(super) fn number(value: &Rat) -> Expr {
    rat_to_expr(value)
}
