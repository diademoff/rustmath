//! ODE classification, dispatch, and shared exact-expression helpers.

use crate::ast::{
    Answer, Constraint, Expr, MethodId, Obligation, OdeForm, OdeSolution, OdeStepKind, Opts,
    PhaseId, StepDetail, SymbolId, Unsupported,
};
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, KernelStep, outcome};
use super::{
    m4_ode_second_steps, m4_ode_steps, m4_ode_support, ode_cauchy_euler, ode_first, ode_higher,
    ode_ivp, ode_second, ode_variation,
};

pub(super) use super::ode_classify::{
    OdeProblem, analyze, derivative_form, is_zero, linear_form, residual, split_linear,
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
    if !is_ode_method(method) {
        return Ok(None);
    }
    let Some(parsed) = analyze(problem)? else {
        return Ok(None);
    };
    match phase {
        PhaseId::OdeSolveGeneral => general_auto(&parsed),
        PhaseId::OdeApplyIvp => apply_ivp(&parsed),
        _ => Ok(None),
    }
}

/// Dispatches one named YAML ODE kernel to its exact textbook class.
pub(super) fn named_kernel(
    name: &str,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !name.starts_with("ode_") {
        return Ok(None);
    }
    if name == "ode_system_2x2" {
        return super::ode_system::solve(problem);
    }
    let Some(parsed) = analyze(problem)? else {
        return Ok(None);
    };
    match name {
        "ode_apply_ivp" => apply_ivp(&parsed),
        "ode_second_const_coeff" => second_general(&parsed),
        "ode_cauchy_euler" => {
            if parsed.order == 2 {
                extended_general(&parsed)
            } else {
                Ok(None)
            }
        }
        "ode_higher_order" => {
            if parsed.order >= 3 {
                extended_general(&parsed)
            } else {
                Ok(None)
            }
        }
        "ode_first_separable" => first_named(&parsed, ode_first::FirstClass::Separable),
        "ode_first_linear" => first_named(&parsed, ode_first::FirstClass::Linear),
        "ode_first_bernoulli" => first_named(&parsed, ode_first::FirstClass::Bernoulli),
        "ode_first_homogeneous" => first_named(&parsed, ode_first::FirstClass::Homogeneous),
        "ode_first_exact" => first_named(&parsed, ode_first::FirstClass::Exact),
        _ => Ok(None),
    }
}

fn first_named(
    parsed: &OdeProblem,
    class: ode_first::FirstClass,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.order != 1 {
        return Ok(None);
    }
    let Some(solution) = ode_first::solve_class(class, parsed)? else {
        return Ok(None);
    };
    first_outcome(parsed, class, solution)
}

fn first_outcome(
    parsed: &OdeProblem,
    class: ode_first::FirstClass,
    solution: OdeSolution,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let steps = match m4_ode_steps::first_trace(class, parsed, &solution) {
        Ok(Some(steps)) => steps,
        Ok(None) | Err(Unsupported::OutOfScope("ode_step_trace")) => {
            return Ok(single_check(parsed, solution));
        }
        Err(error) => return Err(error),
    };
    Ok(assemble(steps, parsed, solution))
}

/// Falls back to one verified terminal step when a trace cannot be built.
fn single_check(parsed: &OdeProblem, solution: OdeSolution) -> Option<KernelOutcome> {
    if !parsed.conditions.is_empty() {
        return None;
    }
    let relation = solution.relation.clone();
    let form = solution.form;
    Some(outcome(
        relation,
        Obligation::OdeCheck { form },
        Some(Answer::Ode(solution)),
        Vec::new(),
    ))
}

fn second_general(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.order != 2 {
        return Ok(None);
    }
    let Some(solution) = ode_second::solve(parsed)? else {
        return Ok(None);
    };
    let steps = match m4_ode_second_steps::second_trace(parsed, &solution)? {
        Some(steps) => steps,
        None => return Ok(single_check(parsed, solution)),
    };
    Ok(assemble(steps, parsed, solution))
}

fn general_auto(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    match parsed.order {
        1 => {
            let Some((class, solution)) = ode_first::solve(parsed)? else {
                return Ok(None);
            };
            first_outcome(parsed, class, solution)
        }
        2 => match second_general(parsed)? {
            Some(outcome) => Ok(Some(outcome)),
            None => extended_general(parsed),
        },
        3..=4 => extended_general(parsed),
        _ => Ok(None),
    }
}

fn extended_general(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.order >= 3 {
        let Some(solution) = ode_higher::solve_higher(parsed)? else {
            return Ok(None);
        };
        return Ok(single_check(parsed, solution));
    }
    if let Some(solution) = ode_cauchy_euler::solve(parsed)? {
        return Ok(single_check(parsed, solution));
    }
    if let Some(solution) = ode_variation::variation(parsed)? {
        return Ok(single_check(parsed, solution));
    }
    Ok(None)
}

fn assemble(
    steps: Vec<KernelStep>,
    parsed: &OdeProblem,
    solution: OdeSolution,
) -> Option<KernelOutcome> {
    let mut steps = steps;
    if steps.is_empty() {
        return None;
    }
    let mut guards = steps.iter().filter_map(separator_guard).collect::<Vec<_>>();
    if let Some(sep) = &parsed.separated_integrals {
        guards.extend(super::ode_integral::guards(sep));
    }
    let answer = parsed
        .conditions
        .is_empty()
        .then_some(Answer::Ode(solution));
    let mut iter = steps.drain(..);
    let step = iter.next()?;
    let extra_steps = iter.map(|step| (step.rule, step)).collect();
    Some(KernelOutcome {
        step,
        answer,
        guards,
        extra_steps,
    })
}

fn separator_guard(step: &KernelStep) -> Option<Constraint> {
    match &step.obligation {
        Obligation::OdeStep {
            kind: OdeStepKind::Separate { divisor },
            ..
        } => m4_ode_support::separator_guard(divisor),
        _ => None,
    }
}

fn apply_ivp(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.conditions.is_empty() {
        return Ok(None);
    }
    let Some(solution) = general_solution(parsed)? else {
        return Ok(None);
    };
    if solution.form == OdeForm::Implicit {
        return Err(Unsupported::OutOfScope("ode_implicit_ivp"));
    }
    let Some(particular) = ode_ivp::apply(&solution, parsed) else {
        return Ok(None);
    };
    let proof = m4_ode_support::ivp_proof(parsed, &particular);
    let mut result = outcome(
        particular.relation.clone(),
        Obligation::OdeCheck {
            form: OdeForm::Particular,
        },
        Some(Answer::Ode(particular)),
        Vec::new(),
    );
    result.step.rule = Some("ode_apply_ivp");
    result.step.detail = Some(StepDetail::SubProof(Box::new(proof)));
    Ok(Some(result))
}

fn general_solution(parsed: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    match parsed.order {
        1 => Ok(ode_first::solve(parsed)?.map(|(_, solution)| solution)),
        2 => match ode_second::solve(parsed)? {
            Some(solution) => Ok(Some(solution)),
            None => ode_cauchy_euler::solve(parsed),
        },
        3..=4 => ode_higher::solve_higher(parsed),
        _ => Ok(None),
    }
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
        let rest_terms = items
            .iter()
            .enumerate()
            .filter(|(other, _)| *other != index)
            .map(|(_, value)| value.clone())
            .collect::<Vec<_>>();
        let rest = if rest_terms.is_empty() {
            Expr::int(0)
        } else {
            Expr::add(rest_terms)
        };
        if is_zero(&rest) {
            return Some(Expr::int(0));
        }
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
    as_rat(expr).or_else(|| crate::canon::canon(expr).ok().and_then(|c| as_rat(&c)))
}

pub(super) fn number(value: &Rat) -> Expr {
    rat_to_expr(value)
}
