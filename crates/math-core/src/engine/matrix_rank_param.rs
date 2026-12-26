//! Piecewise conditional rank analysis for single-parameter matrices.
//!
//! Splits on the exact real roots of a maximal-size non-vanishing minor `M(p)`
//! so that on the generic branch (`M(p) != 0`) the rank is certified by that
//! exact minor, and on each equality branch (`p = c_k`) the concrete substituted
//! matrix is solved and certified directly.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Condition, ConditionalBranch, Confidence, Domain, Expr, Guard, MatrixCheckKind,
    Obligation, RuleId, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::poly::unipoly::UniPoly;

use super::ineq_roots::roots_of;
use super::kernels::{KernelOutcome, KernelStep};
use super::matrix_ops::{self, Matrix};

/// Solves parametric matrix rank for a single-symbol matrix via `Answer::Conditional`.
pub(super) fn parametric_rank(
    problem: &Expr,
    matrix: &Matrix,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let symbols = problem.free_symbols();
    if symbols.len() != 1 {
        return Ok(None);
    }
    let Some(param) = symbols.into_iter().next() else {
        return Ok(None);
    };
    let max_dim = matrix.len().min(matrix.first().map_or(0, Vec::len));
    if max_dim == 0 || max_dim > 5 {
        return Ok(None);
    }
    let Some((generic_rank, witness_minor)) = find_generic_rank_minor(matrix, &param, max_dim)?
    else {
        return Ok(None);
    };
    if witness_minor.degree().is_none_or(|d| d == 0) {
        return Ok(None);
    }
    let Some(crit_values) = rational_critical_values(&witness_minor)? else {
        return Ok(None);
    };
    let branches = build_rank_branches(problem, matrix, &param, &crit_values, generic_rank)?;
    let step = KernelStep {
        after: problem.clone(),
        obligation: Obligation::ParametricCaseSplit,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: None,
        detail: Some(super::parametric_helpers::split_detail(&branches)),
        substeps: Vec::new(),
    };
    Ok(Some(KernelOutcome {
        step,
        answer: Some(Answer::Conditional { branches }),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn rational_critical_values(minor: &UniPoly) -> Result<Option<Vec<Expr>>, Unsupported> {
    let mut crit_values = Vec::new();
    for root in roots_of(minor)? {
        if !root.b().is_zero() {
            return Ok(None);
        }
        let expr = root.to_expr();
        if !crit_values.contains(&expr) {
            crit_values.push(expr);
        }
    }
    Ok((!crit_values.is_empty() && crit_values.len() <= 4).then_some(crit_values))
}

fn build_rank_branches(
    problem: &Expr,
    matrix: &Matrix,
    param: &SymbolId,
    crit_values: &[Expr],
    generic_rank: usize,
) -> Result<Vec<ConditionalBranch>, Unsupported> {
    let mut branches = Vec::with_capacity(crit_values.len() + 1);
    let mut generic_guards = Vec::with_capacity(crit_values.len());
    let mut generic_domain = Domain::real();
    for val in crit_values {
        let factor = canon(&Expr::add(vec![
            Expr::Symbol(param.clone()),
            Expr::mul(vec![Expr::int(-1), val.clone()]),
        ]))?;
        generic_guards.push(Guard::non_zero(factor.clone()));
        generic_domain.insert(crate::ast::Constraint::non_zero(factor.clone()));
        let mut bindings = BTreeMap::new();
        bindings.insert(param.clone(), val.clone());
        let sub_matrix = substitute_matrix(matrix, &bindings)?;
        let sub_expr = Expr::matrix(sub_matrix.clone());
        let sub_rank = matrix_ops::rank(&sub_matrix)?;
        let sub_rank_i64 = i64::try_from(sub_rank)
            .map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?;
        let mut eq_domain = Domain::real();
        eq_domain.insert(crate::ast::Constraint::zero(factor.clone()));
        let branch_steps = concrete_branch_steps(&sub_expr, &sub_matrix, sub_rank, sub_rank_i64)?;
        branches.push(ConditionalBranch::new(
            Condition::from_guards(vec![Guard::zero(factor)]),
            branch_steps,
            Answer::Expr(Expr::int(sub_rank_i64)),
            eq_domain,
            Confidence::Proved,
        ));
    }
    let generic_rank_i64 = i64::try_from(generic_rank)
        .map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?;
    let generic_step = Step::conclusion(
        RuleId::new("matrix_rank_eval"),
        problem.clone(),
        Expr::int(generic_rank_i64),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
        Confidence::Proved,
        Vec::new(),
    );
    branches.push(ConditionalBranch::new(
        Condition::from_guards(generic_guards),
        vec![generic_step],
        Answer::Expr(Expr::int(generic_rank_i64)),
        generic_domain,
        Confidence::Proved,
    ));
    Ok(branches)
}

fn concrete_branch_steps(
    sub_expr: &Expr,
    sub_matrix: &Matrix,
    rank: usize,
    rank_i64: i64,
) -> Result<Vec<Step>, Unsupported> {
    let ksteps = super::m4_matrix_steps::rank_steps(sub_matrix, rank)?;
    let mut cur = sub_expr.clone();
    let mut out = Vec::with_capacity(ksteps.len());
    for ks in ksteps {
        let step = Step {
            rule: RuleId::new(ks.rule.unwrap_or("matrix_rank_eval")),
            before: cur.clone(),
            after: ks.after.clone(),
            kind: ks.kind,
            obligation: ks.obligation,
            confidence: Confidence::Proved,
            args: ks.args,
            detail: ks.detail,
            substeps: ks.substeps,
        };
        cur = ks.after;
        out.push(step);
    }
    if out.is_empty() {
        out.push(Step::conclusion(
            RuleId::new("matrix_rank_eval"),
            sub_expr.clone(),
            Expr::int(rank_i64),
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Rank,
            },
            Confidence::Proved,
            Vec::new(),
        ));
    }
    Ok(out)
}

fn find_generic_rank_minor(
    matrix: &Matrix,
    param: &SymbolId,
    max_dim: usize,
) -> Result<Option<(usize, UniPoly)>, Unsupported> {
    for size in (1..=max_dim).rev() {
        let mut best: Option<UniPoly> = None;
        for minor in submatrices(matrix, size) {
            let det = matrix_ops::determinant(&minor)?;
            let Ok(Some(poly)) = UniPoly::from_expr(&det, param) else {
                continue;
            };
            if poly.is_zero() {
                continue;
            }
            let better = match &best {
                None => true,
                Some(prev) => {
                    poly.degree().unwrap_or(usize::MAX) < prev.degree().unwrap_or(usize::MAX)
                }
            };
            if better {
                best = Some(poly);
            }
        }
        if let Some(poly) = best {
            return Ok(Some((size, poly)));
        }
    }
    Ok(None)
}

fn substitute_matrix(
    matrix: &Matrix,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Result<Matrix, Unsupported> {
    matrix
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| canon(&super::parametric_helpers::substitute_into(cell, bindings)))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect()
}

fn submatrices(matrix: &Matrix, size: usize) -> Vec<Matrix> {
    let cols = matrix.first().map_or(0, Vec::len);
    let rsets = combos(matrix.len(), size);
    let csets = combos(cols, size);
    let mut out = Vec::new();
    for rs in &rsets {
        for cs in &csets {
            out.push(
                rs.iter()
                    .map(|&r| cs.iter().map(|&c| matrix[r][c].clone()).collect())
                    .collect(),
            );
        }
    }
    out
}

fn combos(total: usize, size: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(size);
    collect_combos(total, size, 0, &mut cur, &mut out);
    out
}

fn collect_combos(
    total: usize,
    size: usize,
    start: usize,
    cur: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) {
    if cur.len() == size {
        out.push(cur.clone());
        return;
    }
    let rem = size - cur.len();
    for i in start..=total.saturating_sub(rem) {
        cur.push(i);
        collect_combos(total, size, i + 1, cur, out);
        cur.pop();
    }
}
