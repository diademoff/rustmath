//! 2x2 piecewise-absolute-value linear system solver (`gal_9_98_a/b`, `gal_9_99_a/b`).
//!
//! Enumerates all `2^k` (`k <= 2`) sign quadrants of linear `Abs(a*x + b*y + c)` atoms,
//! solves each quadrant's 2x2 rational linear system by Cramer's rule, and filters
//! solutions by quadrant sign consistency.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Expr, FuncKind, Obligation, RelOp, StepDetail, StepKind,
    SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_ext2::Tuple;
use super::m2_sys_nonlinear_steps::{BACK_SUB, tuple_lines};
use super::poly_extract::rat_expr;

/// Attempts to solve a 2x2 linear system with 1-2 linear `Abs(...)` atoms.
pub(super) fn solve(problem: &Expr, rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let atoms = collect_abs_atoms(rows, vars)?;
    if atoms.is_empty() || atoms.len() > 2 {
        return None;
    }
    let tuples = solve_quadrants(rows, vars, &atoms)?;
    if tuples.len() > 8 {
        return None;
    }
    let answer = if tuples.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples: tuples.clone(),
            completeness: Completeness::Complete,
        }
    };
    let mut res = outcome(
        problem.clone(),
        Obligation::NonlinearSystemProof,
        Some(answer),
        Vec::new(),
    );
    res.step.kind = StepKind::Conclusion;
    res.step.rule = Some(BACK_SUB);
    if !tuples.is_empty() {
        res.step.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
    }
    Some(res)
}

fn solve_quadrants(rows: &[Expr], vars: &[SymbolId; 2], atoms: &[Expr]) -> Option<Vec<Tuple>> {
    let k = atoms.len();
    let atom_lin: Vec<(Rat, Rat, Rat)> = atoms
        .iter()
        .map(|a| affine_xy(a, vars))
        .collect::<Option<Vec<_>>>()?;
    let mut found: BTreeSet<Tuple> = BTreeSet::new();
    for mask in 0..(1usize << k) {
        let signs: Vec<i64> = (0..k)
            .map(|i| if (mask >> i) & 1 == 0 { 1 } else { -1 })
            .collect();
        let r0 = replace_abs(&rows[0], atoms, &signs);
        let r1 = replace_abs(&rows[1], atoms, &signs);
        let (a1, b1, c1) = linear_eq_xy(&r0, vars)?;
        let (a2, b2, c2) = linear_eq_xy(&r1, vars)?;
        let det = a1
            .checked_mul(&b2)
            .ok()?
            .checked_sub(&a2.checked_mul(&b1).ok()?)
            .ok()?;
        if det.is_zero() {
            // Check whether the singular system is definitely inconsistent; otherwise bail out.
            if is_singular_inconsistent(&a1, &b1, &c1, &a2, &b2, &c2) {
                continue;
            }
            return None;
        }
        let dx = c1
            .checked_mul(&b2)
            .ok()?
            .checked_sub(&c2.checked_mul(&b1).ok()?)
            .ok()?;
        let dy = a1
            .checked_mul(&c2)
            .ok()?
            .checked_sub(&a2.checked_mul(&c1).ok()?)
            .ok()?;
        let xv = dx.checked_div(&det).ok()?;
        let yv = dy.checked_div(&det).ok()?;
        let in_quad = atom_lin.iter().zip(&signs).all(|((pa, pb, pc), &s)| {
            let Ok(v) = pa
                .checked_mul(&xv)
                .and_then(|t| pb.checked_mul(&yv).and_then(|u| t.checked_add(&u)))
                .and_then(|t| t.checked_add(pc))
            else {
                return false;
            };
            if s > 0 {
                !v.is_negative()
            } else {
                !v.is_positive()
            }
        });
        if in_quad {
            let mut tuple = Tuple::new();
            tuple.insert(vars[0].clone(), rat_expr(&xv));
            tuple.insert(vars[1].clone(), rat_expr(&yv));
            found.insert(tuple);
        }
    }
    Some(found.into_iter().collect())
}

fn is_singular_inconsistent(a1: &Rat, b1: &Rat, c1: &Rat, a2: &Rat, b2: &Rat, c2: &Rat) -> bool {
    let Ok(dx) = c1
        .checked_mul(b2)
        .and_then(|x| c2.checked_mul(b1).and_then(|y| x.checked_sub(&y)))
    else {
        return false;
    };
    let Ok(dy) = a1
        .checked_mul(c2)
        .and_then(|x| a2.checked_mul(c1).and_then(|y| x.checked_sub(&y)))
    else {
        return false;
    };
    !dx.is_zero() || !dy.is_zero()
}

fn collect_abs_atoms(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for r in rows {
        walk_abs(r, vars, &mut out)?;
    }
    Some(out)
}

fn walk_abs(e: &Expr, vars: &[SymbolId; 2], out: &mut Vec<Expr>) -> Option<()> {
    if let Expr::Func(FuncKind::Abs, args) = e {
        let [inner] = args.as_slice() else {
            return None;
        };
        // Reject nested Abs or nonlinear inner expression.
        let _ = affine_xy(inner, vars)?;
        if !out.contains(inner) {
            out.push(inner.clone());
        }
        return Some(());
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().try_for_each(|x| walk_abs(x, vars, out)),
        Expr::Rel(RelOp::Eq, l, r) => {
            walk_abs(l, vars, out)?;
            walk_abs(r, vars, out)
        }
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => Some(()),
        _ => None,
    }
}

fn replace_abs(e: &Expr, atoms: &[Expr], signs: &[i64]) -> Expr {
    if let Expr::Func(FuncKind::Abs, args) = e
        && let [inner] = args.as_slice()
        && let Some(pos) = atoms.iter().position(|a| a == inner)
    {
        return if signs[pos] > 0 {
            inner.clone()
        } else {
            Expr::mul(vec![Expr::int(-1), inner.clone()])
        };
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_abs(x, atoms, signs)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_abs(x, atoms, signs)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_abs(l, atoms, signs),
            replace_abs(r, atoms, signs),
        ),
        other => other.clone(),
    }
}

fn affine_xy(e: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat)> {
    let p = MultiPoly::from_expr(e).ok()??;
    if p.degree_in(&vars[0]) > 1 || p.degree_in(&vars[1]) > 1 {
        return None;
    }
    let xt = p.coeffs_in(&vars[0]);
    let a = xt
        .get(&1)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .as_constant()?
        .clone();
    let rem = xt.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let yt = rem.coeffs_in(&vars[1]);
    let b = yt
        .get(&1)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .as_constant()?
        .clone();
    let c = yt
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .as_constant()?
        .clone();
    Some((a, b, c))
}

fn linear_eq_xy(eq: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (a, b, c) = affine_xy(&diff, vars)?;
    Some((a, b, c.neg_val()))
}
