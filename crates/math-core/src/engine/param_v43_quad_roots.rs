//! Distinct real roots and multiplicities on a complete parameter partition.
use super::{ineq_param, ineq_param_quad, kernels, parametric_helpers, quantifier_v43};
use crate::ast::{
    Answer, Completeness, ConditionalBranch, Confidence, Domain, Expr, Obligation, RelOp, SymbolId,
    Unsupported,
};
use crate::verify::param_v43_quad_roots::{Cell, cells, conclusion};
use core::cmp::Ordering::Equal;

#[cfg(test)]
#[path = "param_v43_quad_roots_tests.rs"]
mod tests;

fn equation(cell: &Cell) -> Answer {
    if cell.right == Equal {
        Answer::Identity(Domain::real())
    } else if cell.roots.is_empty() {
        ineq_param_quad::no_solution()
    } else {
        Answer::RootSet {
            roots: cell.roots.clone(),
            completeness: Completeness::Complete,
        }
    }
}

pub(super) fn solve(
    current: &Expr,
    problem: &Expr,
    x: &SymbolId,
) -> Result<Option<kernels::KernelOutcome>, Unsupported> {
    let Some((op, cells)) = cells(problem, x) else {
        return Ok(None);
    };
    let mut branches = Vec::with_capacity(cells.len());
    let mut entries = Vec::with_capacity(cells.len());
    for cell in cells {
        let answer = if op == RelOp::Eq {
            equation(&cell)
        } else {
            quantifier_v43::answer(&cell, op, x)?
        };
        let domain = ineq_param::domain_of(&cell.condition);
        entries.push((cell.condition.clone(), branches.len()));
        branches.push(ConditionalBranch::new(
            cell.condition,
            vec![conclusion(problem, &answer)],
            answer,
            domain,
            Confidence::Proved,
        ));
    }
    let answer = Answer::Conditional { branches };
    let split = Obligation::ParametricCaseSplit;
    let mut result = kernels::outcome(current.clone(), split, Some(answer), vec![]);
    result.step.detail = Some(parametric_helpers::case_split_detail(entries));
    Ok(Some(result))
}
