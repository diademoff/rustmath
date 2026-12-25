//! Single-parameter 2x2/3x3 systems: rational det roots split into exact RREF branches; generic Cramer otherwise.
use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{case_split_detail, substitute_parameters};
use super::systems::{Rref, rref, solution_answer};
use super::systems_param_helpers::{det_matrix, ratio, replaced, root_guard, split_rational_roots};
use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Confidence, Constraint, Domain, Expr,
    MAX_CONDITIONAL_BRANCHES, Obligation, RelOp, RuleId, Step, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::poly::unipoly::{MAX_POLY_DEGREE, UniPoly};
use std::collections::BTreeMap;
type Matrix = Vec<Vec<UniPoly>>;
#[path = "systems_rank.rs"]
mod rank;
/// Solves a single-parameter linear system by exact case analysis.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let params = problem
        .free_symbols()
        .into_iter()
        .filter(|symbol| !vars.contains(symbol))
        .collect::<Vec<_>>();
    if params.len() > 1
        && let Some(branches) = rank::split(problem, vars)
    {
        return Ok(Some(cases(current, branches)));
    }
    if params.len() > 1 || super::systems_param_cramer::trig_linear(problem, vars) {
        return super::systems_param_cramer::solve(problem, vars);
    }
    let [param] = params.as_slice() else {
        return Ok(None);
    };
    let Some((matrix, rhs)) = extract(problem, vars, param)? else {
        return Ok(None);
    };
    if matrix.len() != vars.len() {
        return Ok(None);
    }
    let determinant =
        det_matrix(&matrix).map_err(|_| Unsupported::OutOfScope("det_irreducible_over_q"))?;
    if determinant.is_zero() {
        if let Some(outcome) =
            super::systems_param_singular::solve(current, problem, vars, &matrix, &rhs, param)?
        {
            return Ok(Some(outcome));
        }
        return Err(Unsupported::OutOfScope("det_irreducible_over_q"));
    }
    let roots = if determinant.degree() == Some(0) {
        Vec::new()
    } else {
        split_rational_roots(&determinant)?
    };
    if roots.is_empty() {
        return Ok(Some(symbolic_outcome(
            current,
            vars,
            &matrix,
            &rhs,
            &determinant,
            param,
        )?));
    }
    let branches = build_branches(problem, vars, &matrix, &rhs, &determinant, param, &roots)?;
    Ok(Some(cases(current, branches)))
}
pub(super) fn cases(current: &Expr, branches: Vec<crate::ast::ConditionalBranch>) -> KernelOutcome {
    let entries = branches
        .iter()
        .enumerate()
        .map(|(index, branch)| (branch.condition.clone(), index))
        .collect();
    KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation: Obligation::ParametricCaseSplit,
            args: Vec::new(),
            kind: Step::default_kind_for(&Obligation::ParametricCaseSplit),
            rule: None,
            detail: Some(case_split_detail(entries)),
            substeps: Vec::new(),
        },
        answer: Some(Answer::Conditional { branches }),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }
}
fn symbolic_outcome(
    current: &Expr,
    vars: &[SymbolId],
    matrix: &Matrix,
    rhs: &[UniPoly],
    determinant: &UniPoly,
    param: &SymbolId,
) -> Result<KernelOutcome, Unsupported> {
    let answer = symbolic_answer(vars, matrix, rhs, determinant, param)?;
    let after = answer_system(&answer).unwrap_or_else(|| current.clone());
    Ok(KernelOutcome {
        step: KernelStep {
            after,
            obligation: Obligation::SystemSubstitution,
            args: Vec::new(),
            kind: Step::default_kind_for(&Obligation::SystemSubstitution),
            rule: None,
            detail: None,
            substeps: Vec::new(),
        },
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    })
}
pub(super) fn answer_system(answer: &Answer) -> Option<Expr> {
    let Answer::SystemSolution { assignments, .. } = answer else {
        return None;
    };
    Some(Expr::system(
        assignments
            .iter()
            .map(|(var, value)| Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), value.clone()))
            .collect(),
    ))
}
fn build_branches(
    problem: &Expr,
    vars: &[SymbolId],
    matrix: &Matrix,
    rhs: &[UniPoly],
    determinant: &UniPoly,
    param: &SymbolId,
    roots: &[Rat],
) -> Result<Vec<crate::ast::ConditionalBranch>, Unsupported> {
    if roots.len().saturating_add(1) > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    let mut branches = Vec::with_capacity(roots.len().saturating_add(1));
    for root in roots {
        branches.push(exceptional_branch(problem, vars, matrix, rhs, param, root)?);
    }
    branches.push(generic_branch(
        problem,
        vars,
        matrix,
        rhs,
        determinant,
        param,
        roots,
    )?);
    branches.sort_by(|left, right| left.condition.cmp(&right.condition));
    Ok(branches)
}
fn extract(
    problem: &Expr,
    vars: &[SymbolId],
    param: &SymbolId,
) -> Result<Option<(Matrix, Vec<UniPoly>)>, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(None);
    };
    let mut matrix = vec![vec![UniPoly::zero(); vars.len()]; equations.len()];
    let mut rhs = Vec::with_capacity(equations.len());
    for (row, equation) in equations.iter().enumerate() {
        let Expr::Rel(RelOp::Eq, left, right) = equation else {
            return Ok(None);
        };
        let residual = Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]);
        let Some(poly) = MultiPoly::from_expr(&residual)? else {
            return Ok(None);
        };
        let mut constant = UniPoly::zero();
        for (monomial, coefficient) in poly.terms() {
            let mut selected = None;
            for (var, exponent) in monomial {
                let Some(index) = vars.iter().position(|candidate| candidate == var) else {
                    continue;
                };
                if *exponent != 1 || selected.replace(index).is_some() {
                    return Ok(None);
                }
            }
            let mut reduced = monomial.clone();
            let term = match selected {
                Some(index) => {
                    reduced.remove(&vars[index]);
                    &mut matrix[row][index]
                }
                None => &mut constant,
            };
            *term = term.checked_add(&monomial_unipoly(&reduced, coefficient, param)?)?;
        }
        rhs.push(constant.checked_neg()?);
    }
    Ok(Some((matrix, rhs)))
}
fn monomial_unipoly(
    monomial: &Monomial,
    coefficient: &Rat,
    param: &SymbolId,
) -> Result<UniPoly, Unsupported> {
    let exponent = monomial.get(param).copied().unwrap_or(0);
    if monomial.keys().any(|var| var != param) {
        return Err(Unsupported::OutOfScope("multi_param_system"));
    }
    let degree = usize::try_from(exponent)
        .map_err(|_| Unsupported::OutOfScope("poly_degree_budget_exceeded"))?;
    if degree > MAX_POLY_DEGREE {
        return Err(Unsupported::OutOfScope("poly_degree_budget_exceeded"));
    }
    let mut coeffs = vec![Rat::zero(); degree + 1];
    coeffs[degree] = coefficient.clone();
    UniPoly::from_coeffs(coeffs)
}
fn symbolic_answer(
    vars: &[SymbolId],
    matrix: &Matrix,
    rhs: &[UniPoly],
    determinant: &UniPoly,
    param: &SymbolId,
) -> Result<Answer, Unsupported> {
    let mut assignments = BTreeMap::new();
    for (column, var) in vars.iter().enumerate() {
        let numerator = det_matrix(&replaced(matrix, rhs, column))?;
        assignments.insert(var.clone(), ratio(&numerator, determinant, param)?);
    }
    Ok(Answer::SystemSolution {
        assignments,
        free_vars: Vec::new(),
        completeness: Completeness::Complete,
    })
}
pub(super) fn exceptional_branch(
    problem: &Expr,
    vars: &[SymbolId],
    matrix: &Matrix,
    rhs: &[UniPoly],
    param: &SymbolId,
    root: &Rat,
) -> Result<crate::ast::ConditionalBranch, Unsupported> {
    let count = vars.len();
    let mut rows = Vec::with_capacity(count);
    for row in 0..count {
        let mut values = Vec::with_capacity(count + 1);
        for entry in &matrix[row] {
            values.push(entry.eval_rat(root)?);
        }
        values.push(rhs[row].eval_rat(root)?);
        rows.push(values);
    }
    let reduced: Rref = rref(rows, count)?;
    let (answer, obligation) = if reduced.inconsistent {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            solution_answer(vars, &reduced)?,
            Obligation::SystemSubstitution,
        )
    };
    let guard = root_guard(RelOp::Eq, param, root)?;
    let condition = Condition::from_guards([guard.clone()]);
    let mut domain = Domain::real();
    domain.insert(Constraint::zero(guard.lhs().clone()));
    Ok(branch(problem, condition, answer, obligation, domain))
}
fn generic_branch(
    problem: &Expr,
    vars: &[SymbolId],
    matrix: &Matrix,
    rhs: &[UniPoly],
    determinant: &UniPoly,
    param: &SymbolId,
    roots: &[Rat],
) -> Result<crate::ast::ConditionalBranch, Unsupported> {
    let answer = symbolic_answer(vars, matrix, rhs, determinant, param)?;
    let mut guards = Vec::with_capacity(roots.len());
    let mut domain = Domain::real();
    for root in roots {
        let guard = root_guard(RelOp::Neq, param, root)?;
        domain.insert(Constraint::non_zero(guard.lhs().clone()));
        guards.push(guard);
    }
    let condition = Condition::from_guards(guards);
    Ok(branch(
        problem,
        condition,
        answer,
        Obligation::SystemSubstitution,
        domain,
    ))
}
pub(super) fn branch(
    problem: &Expr,
    condition: Condition,
    answer: Answer,
    obligation: Obligation,
    domain: Domain,
) -> crate::ast::ConditionalBranch {
    let kind = Step::default_kind_for(&obligation);
    let substituted = substitute_parameters(problem, &condition);
    let after = if matches!(obligation, Obligation::NoSolutionProof) {
        substituted.clone()
    } else {
        answer_system(&answer).unwrap_or_else(|| substituted.clone())
    };
    let step = Step {
        rule: RuleId::new("system_parametric_split"),
        before: substituted,
        after,
        obligation,
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind,
        detail: None,
        substeps: Vec::new(),
    };
    crate::ast::ConditionalBranch::new(condition, vec![step], answer, domain, Confidence::Proved)
}
