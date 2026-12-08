//! 2x2 first-order linear constant-coefficient ODE systems.

use crate::ast::{Answer, Completeness, Expr, MethodId, Opts, RelOp, SymbolId, Unsupported};
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, outcome};
use super::ode;

/// Parsed `x' = a*x + b*y`, `y' = c*x + d*y` system.
#[derive(Clone, Debug)]
pub(super) struct SystemProblem {
    pub(super) matrix: [Rat; 4],
    pub(super) dependent: [SymbolId; 2],
    pub(super) independent: SymbolId,
    pub(super) initial: Vec<(usize, Expr)>,
}

/// Detects a 2x2 first-order linear ODE system.
pub(super) fn parse(input: &Expr) -> Option<SystemProblem> {
    let Expr::System(items) = input else {
        return None;
    };
    let mut rows: Vec<(SymbolId, Expr)> = Vec::new();
    let mut initial = Vec::new();
    let mut independent = None;
    for item in items {
        let Expr::Rel(RelOp::Eq, left, right) = item else {
            return None;
        };
        if let Some((dependent, var)) = derivative_row(left) {
            if independent.as_ref().is_some_and(|current| current != &var)
                || rows.iter().any(|(name, _)| *name == dependent)
            {
                return None;
            }
            independent = Some(var);
            rows.push((dependent, right.as_ref().clone()));
            continue;
        }
        if let Some((dependent, value)) = initial_row(left, right) {
            initial.push((dependent, value));
            continue;
        }
        return None;
    }
    if rows.len() != 2 {
        return None;
    }
    let independent = independent?;
    let mut dependent = [rows[0].0.clone(), rows[1].0.clone()];
    let mut rhs = [rows[0].1.clone(), rows[1].1.clone()];
    if dependent[1] < dependent[0] {
        dependent.swap(0, 1);
        rhs.swap(0, 1);
    }
    let matrix = matrix_coefficients(&rhs, &dependent)?;
    let initial = initial
        .into_iter()
        .filter_map(|(name, value)| {
            dependent
                .iter()
                .position(|item| *item == name)
                .map(|index| (index, value))
        })
        .collect();
    Some(SystemProblem {
        matrix,
        dependent,
        independent,
        initial,
    })
}

fn var_default() -> SymbolId {
    SymbolId::new("t")
}

fn derivative_row(left: &Expr) -> Option<(SymbolId, SymbolId)> {
    let Expr::Deriv { body, var, order } = left else {
        return None;
    };
    if *order != 1 {
        return None;
    }
    let Expr::Symbol(dependent) = body.as_ref() else {
        return None;
    };
    let independent = var.clone().unwrap_or_else(var_default);
    Some((dependent.clone(), independent))
}

fn initial_row(call: &Expr, value: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::FuncCall { name, order, args } = call else {
        return None;
    };
    if *order != 0 || args.len() != 1 || !ode::rat(&args[0])?.is_zero() {
        return None;
    }
    Some((name.clone(), value.clone()))
}

fn matrix_coefficients(rhs: &[Expr; 2], dependent: &[SymbolId; 2]) -> Option<[Rat; 4]> {
    let mut matrix = [Rat::zero(), Rat::zero(), Rat::zero(), Rat::zero()];
    for (row, expr) in rhs.iter().enumerate() {
        let (first, rest) = ode::split_linear(expr, &Expr::Symbol(dependent[0].clone()))?;
        let (second, rest) = ode::split_linear(&rest, &Expr::Symbol(dependent[1].clone()))?;
        if !ode::is_zero(&rest) {
            return None;
        }
        matrix[row * 2] = ode::rat(&first)?;
        matrix[row * 2 + 1] = ode::rat(&second)?;
    }
    Some(matrix)
}

/// Phase plan for the 2x2 system method.
pub(super) fn phases(method: MethodId) -> Option<&'static [crate::ast::PhaseId]> {
    (method == MethodId::OdeSystem).then_some(&[
        crate::ast::PhaseId::OdeSystemSolve,
        crate::ast::PhaseId::VerifyAnswer,
    ])
}

/// Routes a 2x2 system to its method.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let problem = parse(input)?;
    if opts.deriv_order().is_some() || opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    if let Some(method) = opts.method()
        && method != MethodId::OdeSystem
    {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    Some(Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(MethodId::OdeSystem),
        target_vars: problem.dependent.to_vec(),
        target: Some(problem.dependent[0].clone()),
    }))
}

/// Solves the system and returns its terminal certificate.
pub(super) fn solve(input: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(problem) = parse(input) else {
        return Ok(None);
    };
    let (assignments, constants) = super::ode_system_eigen::eigen_solution(&problem)?;
    let assignments = super::ode_system_ivp::solve_initial(&problem, assignments, &constants)?;
    let free_vars = if problem.initial.len() == 2 {
        Vec::new()
    } else {
        constants
    };
    let answer = Answer::SystemSolution {
        assignments: assignments.clone(),
        free_vars,
        completeness: Completeness::Complete,
    };
    let mut items = Vec::new();
    for name in &problem.dependent {
        items.push(Expr::rel(
            RelOp::Eq,
            Expr::Symbol(name.clone()),
            assignments
                .get(name)
                .ok_or(Unsupported::OutOfScope("ode_system_form"))?
                .clone(),
        ));
    }
    let mut result = outcome(
        Expr::system(items),
        crate::ast::Obligation::OdeSystemCheck,
        Some(answer),
        Vec::new(),
    );
    result.step.rule = Some("ode_system_2x2");
    Ok(Some(result))
}
