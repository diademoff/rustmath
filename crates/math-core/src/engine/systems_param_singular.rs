//! Singular single-parameter linear systems (`det(A) == 0` identically, up to 4x4)
//! solved via fraction-free `UniPoly` Gauss-Jordan RREF over `Q(param)`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Constraint, Domain, Expr, MAX_CONDITIONAL_BRANCHES,
    Obligation, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::KernelOutcome;
use super::systems_param::{branch, cases, exceptional_branch};
use super::systems_param_helpers::{ratio, root_guard, split_rational_roots};

type PolyMatrix = Vec<Vec<UniPoly>>;

/// Solves an identically-singular 1-parameter square system (`n <= 4`) by exact case split.
pub(super) fn solve(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
    matrix: &PolyMatrix,
    rhs: &[UniPoly],
    param: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let n = vars.len();
    if n == 0 || n > 4 || matrix.len() != n || rhs.len() != n {
        return Ok(None);
    }
    let mut rows: PolyMatrix = matrix
        .iter()
        .zip(rhs)
        .map(|(row, b)| {
            let mut ext = row.clone();
            ext.push(b.clone());
            ext
        })
        .collect();
    let (pivots, pivot_polys) = rref_unipoly(&mut rows, n)?;
    let rank = pivots.len();
    let inconsistent_rhs: Vec<UniPoly> = rows[rank..]
        .iter()
        .filter(|row| !row[n].is_zero())
        .map(|row| row[n].clone())
        .collect();
    let roots = collect_critical_roots(&pivot_polys, &inconsistent_rhs)?;
    if roots.is_empty() {
        return Ok(None);
    }
    if roots.len().saturating_add(1) > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    let mut branches = Vec::with_capacity(roots.len() + 1);
    for root in &roots {
        branches.push(exceptional_branch(problem, vars, matrix, rhs, param, root)?);
    }
    let generic = build_generic_branch(
        problem,
        vars,
        &rows,
        &pivots,
        !inconsistent_rhs.is_empty(),
        param,
        &roots,
    )?;
    branches.push(generic);
    branches.sort_by(|left, right| left.condition.cmp(&right.condition));
    Ok(Some(cases(current, branches)))
}

fn rref_unipoly(
    rows: &mut PolyMatrix,
    cols: usize,
) -> Result<(Vec<usize>, Vec<UniPoly>), Unsupported> {
    let m = rows.len();
    let mut pivots = Vec::new();
    let mut critical_polys = Vec::new();
    let mut rank = 0;
    for col in 0..cols {
        let Some(pivot) = pick_pivot_row(rows, rank, col) else {
            continue;
        };
        rows.swap(rank, pivot);
        simplify_row(&mut rows[rank], &mut critical_polys)?;
        critical_polys.push(rows[rank][col].clone());
        for r in 0..m {
            if r == rank || rows[r][col].is_zero() {
                continue;
            }
            eliminate_row(rows, rank, r, col, &mut critical_polys)?;
        }
        pivots.push(col);
        rank += 1;
    }
    for row in rows.iter_mut() {
        simplify_row(row, &mut critical_polys)?;
    }
    Ok((pivots, critical_polys))
}

fn pick_pivot_row(rows: &PolyMatrix, start: usize, col: usize) -> Option<usize> {
    (start..rows.len())
        .find(|&r| rows[r][col].degree() == Some(0))
        .or_else(|| (start..rows.len()).find(|&r| !rows[r][col].is_zero()))
}

fn eliminate_row(
    rows: &mut PolyMatrix,
    piv: usize,
    row: usize,
    col: usize,
    critical_polys: &mut Vec<UniPoly>,
) -> Result<(), Unsupported> {
    let pv = rows[piv][col].clone();
    let f = rows[row][col].clone();
    let g = poly_gcd(&pv, &f)?;
    let (pv_red, _) = pv.checked_div_rem(&g)?;
    let (f_red, _) = f.checked_div_rem(&g)?;
    let width = rows[row].len();
    for c in 0..width {
        let left = rows[row][c].checked_mul(&pv_red)?;
        let right = rows[piv][c].checked_mul(&f_red)?;
        rows[row][c] = left.checked_sub(&right)?;
    }
    simplify_row(&mut rows[row], critical_polys)
}

fn poly_gcd(a: &UniPoly, b: &UniPoly) -> Result<UniPoly, Unsupported> {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        let (_, rem) = x.checked_div_rem(&y)?;
        x = y;
        y = rem;
    }
    make_monic(&x)
}

fn make_monic(p: &UniPoly) -> Result<UniPoly, Unsupported> {
    let Some(lead) = p.leading_coeff() else {
        return Ok(UniPoly::zero());
    };
    let inv = lead
        .checked_recip()
        .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
    p.checked_scale(&inv)
}

fn simplify_row(row: &mut [UniPoly], critical_polys: &mut Vec<UniPoly>) -> Result<(), Unsupported> {
    if row.iter().filter(|cell| !cell.is_zero()).count() < 2 {
        return Ok(());
    }
    let mut g = UniPoly::zero();
    for cell in row.iter() {
        if !cell.is_zero() {
            g = if g.is_zero() {
                make_monic(cell)?
            } else {
                poly_gcd(&g, cell)?
            };
            if g.degree() == Some(0) {
                break;
            }
        }
    }
    if g.degree().is_some_and(|d| d >= 1) {
        critical_polys.push(g.clone());
        for cell in row.iter_mut() {
            if !cell.is_zero() {
                let (q, _) = cell.checked_div_rem(&g)?;
                *cell = q;
            }
        }
    }
    Ok(())
}

fn collect_critical_roots(
    pivot_polys: &[UniPoly],
    inconsistent_rhs: &[UniPoly],
) -> Result<Vec<Rat>, Unsupported> {
    let mut roots = Vec::new();
    for poly in pivot_polys.iter().chain(inconsistent_rhs.iter()) {
        if poly.degree().is_some_and(|d| d >= 1) {
            roots.extend(split_rational_roots(poly)?);
        }
    }
    roots.sort();
    roots.dedup();
    Ok(roots)
}

fn build_generic_branch(
    problem: &Expr,
    vars: &[SymbolId],
    rows: &PolyMatrix,
    pivots: &[usize],
    inconsistent: bool,
    param: &SymbolId,
    roots: &[Rat],
) -> Result<crate::ast::ConditionalBranch, Unsupported> {
    let mut guards = Vec::with_capacity(roots.len());
    let mut domain = Domain::real();
    for root in roots {
        let guard = root_guard(RelOp::Neq, param, root)?;
        domain.insert(Constraint::non_zero(guard.lhs().clone()));
        guards.push(guard);
    }
    let condition = Condition::from_guards(guards);
    let (answer, obligation) = if inconsistent {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            parametric_rref_answer(vars, rows, pivots, param)?,
            Obligation::SystemSubstitution,
        )
    };
    Ok(branch(problem, condition, answer, obligation, domain))
}

fn parametric_rref_answer(
    vars: &[SymbolId],
    rows: &PolyMatrix,
    pivots: &[usize],
    param: &SymbolId,
) -> Result<Answer, Unsupported> {
    let n = vars.len();
    let free_indices: Vec<usize> = (0..n).filter(|c| !pivots.contains(c)).collect();
    let free_vars = free_indices.iter().map(|&c| vars[c].clone()).collect();
    let mut assignments = BTreeMap::new();
    for (r, &piv_col) in pivots.iter().enumerate() {
        let diag = &rows[r][piv_col];
        let mut terms = Vec::new();
        if !rows[r][n].is_zero() {
            terms.push(ratio(&rows[r][n], diag, param)?);
        }
        for &fc in &free_indices {
            if !rows[r][fc].is_zero() {
                let coeff = ratio(&rows[r][fc].checked_neg()?, diag, param)?;
                terms.push(canon(&Expr::mul(vec![
                    coeff,
                    Expr::Symbol(vars[fc].clone()),
                ]))?);
            }
        }
        let value = match terms.len() {
            0 => Expr::int(0),
            1 => terms.remove(0),
            _ => canon(&Expr::add(terms))?,
        };
        assignments.insert(vars[piv_col].clone(), value);
    }
    Ok(Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
    })
}
