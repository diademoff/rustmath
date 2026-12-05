//! Single-parameter 2x2/3x3 systems: rational det roots split into exact RREF branches; generic Cramer otherwise.
use super::kernels::{KernelOutcome, KernelStep};
use super::poly_extract::rat_expr;
use super::systems::{Rref, rref, solution_answer};
use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Confidence, Constraint, Domain, Expr, Guard,
    MAX_CONDITIONAL_BRANCHES, MAX_EXPR_NODES, Obligation, RelOp, RuleId, Step, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::factor::{factor_unipoly, rational_roots};
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::{MAX_POLY_DEGREE, UniPoly};
use std::collections::BTreeMap;
type Matrix = Vec<Vec<UniPoly>>;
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
        // Identically singular symbolic matrix falls outside rational-root splitting.
        return Err(Unsupported::OutOfScope("det_irreducible_over_q"));
    }
    let roots = if determinant.degree() == Some(0) {
        Vec::new()
    } else {
        split_rational_roots(&determinant)?
    };
    if roots.is_empty() {
        return Ok(Some(KernelOutcome {
            step: KernelStep {
                after: current.clone(),
                obligation: Obligation::SystemSubstitution,
                args: Vec::new(),
            },
            answer: Some(symbolic_answer(vars, &matrix, &rhs, &determinant, param)?),
            guards: Vec::new(),
        }));
    }
    let branches = build_branches(problem, vars, &matrix, &rhs, &determinant, param, &roots)?;
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation: Obligation::ParametricCaseSplit,
            args: Vec::new(),
        },
        answer: Some(Answer::Conditional { branches }),
        guards: Vec::new(),
    }))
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
fn det_matrix(matrix: &[Vec<UniPoly>]) -> Result<UniPoly, Unsupported> {
    let size = matrix.len();
    if size == 0 {
        return Ok(UniPoly::one());
    }
    if matrix.iter().any(|row| row.len() != size) {
        return Err(Unsupported::OutOfScope("invalid_system_matrix"));
    }
    if size == 1 {
        return Ok(matrix[0][0].clone());
    }
    let mut total = UniPoly::zero();
    for column in 0..size {
        let minor = matrix[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(index, _)| *index != column)
                    .map(|(_, value)| value.clone())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let sign = if column.is_multiple_of(2) { 1 } else { -1 };
        let term = matrix[0][column]
            .checked_mul(&det_matrix(&minor)?)?
            .checked_scale(&Rat::from_i64(sign))?;
        total = total.checked_add(&term)?;
    }
    Ok(total)
}
/// Extracts sorted distinct rational roots and verifies the remaining factor has no real roots.
fn split_rational_roots(determinant: &UniPoly) -> Result<Vec<Rat>, Unsupported> {
    let rational = rational_roots(determinant)?;
    let mut residual = determinant.clone();
    let mut roots = Vec::with_capacity(rational.len());
    for (root, mult) in rational {
        let linear = UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()])?;
        for _ in 0..mult {
            let (quotient, remainder) = residual.checked_div_rem(&linear)?;
            if !remainder.is_zero() {
                return Err(Unsupported::OutOfScope("det_irreducible_over_q"));
            }
            residual = quotient;
        }
        roots.push(root);
    }
    if residual.degree().is_some_and(|degree| degree >= 1)
        && crate::verify::sturm_real_root_count(&residual)? > 0
    {
        return Err(Unsupported::OutOfScope("det_irreducible_over_q"));
    }
    roots.sort();
    roots.dedup();
    Ok(roots)
}
fn replaced(matrix: &[Vec<UniPoly>], rhs: &[UniPoly], column: usize) -> Matrix {
    let mut replaced = matrix.to_vec();
    for (row, value) in rhs.iter().enumerate() {
        replaced[row][column] = value.clone();
    }
    replaced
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
fn ratio(
    numerator: &UniPoly,
    denominator: &UniPoly,
    param: &SymbolId,
) -> Result<Expr, Unsupported> {
    let raw = Expr::mul(vec![
        numerator.to_expr(param),
        Expr::pow(denominator.to_expr(param), Expr::int(-1)),
    ]);
    let Some(form) = extract_rational(&raw, param)? else {
        return canon(&raw);
    };
    let reduced = if form.denom == UniPoly::one() {
        canon(&form.numer.to_expr(param))?
    } else {
        canon(&Expr::mul(vec![
            form.numer.to_expr(param),
            factored_denominator(&form.denom, param)?,
        ]))?
    };
    if reduced.node_count() > MAX_EXPR_NODES {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    Ok(reduced)
}
/// Splits an uncancelled denominator into its factors so every `p - r`
/// becomes its own negative power and matches the branch `NonZero` guards.
fn factored_denominator(denominator: &UniPoly, param: &SymbolId) -> Result<Expr, Unsupported> {
    let factorization = factor_unipoly(denominator)?;
    let mut factors = Vec::with_capacity(factorization.factors.len() + 1);
    if !factorization.content.is_one() {
        let inv = factorization
            .content
            .checked_recip()
            .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
        factors.push(rat_expr(&inv));
    }
    for factor in factorization.factors {
        factors.push(Expr::pow(
            factor.poly.to_expr(param),
            Expr::int(-i64::from(factor.multiplicity)),
        ));
    }
    Ok(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}
/// Builds the canonical `p - r` guard, keeping non-integer roots readable.
fn root_guard(op: RelOp, param: &SymbolId, root: &Rat) -> Result<Guard, Unsupported> {
    if root.is_integer() {
        return canonical_guard(op, Expr::Symbol(param.clone()), rat_expr(root));
    }
    let lhs = canon(&Expr::add(vec![
        Expr::Symbol(param.clone()),
        rat_expr(&root.neg_val()),
    ]))?;
    Ok(Guard::new(op, lhs))
}
fn exceptional_branch(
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
fn branch(
    problem: &Expr,
    condition: Condition,
    answer: Answer,
    obligation: Obligation,
    domain: Domain,
) -> crate::ast::ConditionalBranch {
    let step = Step {
        rule: RuleId::new("system_parametric_split"),
        before: problem.clone(),
        after: problem.clone(),
        obligation,
        confidence: Confidence::Proved,
        args: Vec::new(),
    };
    crate::ast::ConditionalBranch::new(condition, vec![step], answer, domain, Confidence::Proved)
}
