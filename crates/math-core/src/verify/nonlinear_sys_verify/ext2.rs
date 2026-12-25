//! Independent TCB verification for extended 2x2 nonlinear systems:
//! 1. Nonsingular 2x2 linear systems with `QuadSurd` coefficients.
//! 2. Isolated-variable substitution backed by a proved univariate `SubProof`.
//! 3. Bijective 2-atom maps (delegated to `ext2_atoms`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, Step, StepDetail, SubProofRole,
    SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::{chain_equiv, domain_check, eval, exact_eval};

use super::ext2_atoms::check_two_atom;
use super::{
    VerificationContext, check_tuple_lines, check_tuples, equations, residual, satisfies,
    substitute_one, tuples_equivalent,
};

pub(super) type Tuple = BTreeMap<SymbolId, Expr>;

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let vars: &[SymbolId; 2] = ctx.target_vars.try_into().ok()?;
    let rows = equations(ctx.original_problem).ok()?;
    if ctx.active_domain.base_set != BaseSet::Real
        || ctx.original_problem.depth() > 24
        || ctx.original_problem.node_count() > 160
    {
        return None;
    }
    if step.after == *ctx.original_problem {
        return check_surd_linear(ctx, step, rows, vars)
            .or_else(|| super::abs_linear::check(ctx, step, rows, vars));
    }
    if let Expr::System(uv_rows) = &step.after {
        return check_two_atom(ctx, step, rows, uv_rows, vars)
            .or_else(|| super::trans::check_trans(ctx, step, rows, uv_rows, vars));
    }
    check_isolated_subst(ctx, step, rows, vars)
        .or_else(|| super::homog::check(ctx, step, rows, vars))
        .or_else(|| super::resultant::check(ctx, step, rows, vars))
}

fn check_surd_linear(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    if step.rule.as_str() != "system_nonlinear_back_sub" || !step.args.is_empty() {
        return None;
    }
    let (a1, b1, c1) = parse_surd_row(&rows[0], vars)?;
    let (a2, b2, c2) = parse_surd_row(&rows[1], vars)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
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
    let xv = dx.checked_div(&det).ok()?.to_expr();
    let yv = dy.checked_div(&det).ok()?.to_expr();
    let mut expected = Tuple::new();
    expected.insert(vars[0].clone(), xv);
    expected.insert(vars[1].clone(), yv);
    match ctx.answer {
        None => Some(()),
        Some(Answer::SolutionTuples {
            vars: out_vars,
            tuples,
            completeness: Completeness::Complete,
        }) if out_vars == vars && tuples.len() == 1 => {
            check_tuples(ctx, vars, tuples, Completeness::Complete).ok()?;
            tuples_equivalent(&tuples[0], &expected, vars).then_some(())?;
            check_tuple_lines(step, tuples, None)
        }
        _ => None,
    }
}

fn check_isolated_subst(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    let free = step.after.free_symbols();
    let (pivot, other, g, replaced) = find_isolation(rows, vars, &free, &step.after)?;
    // Purely rational/polynomial substitutions are governed strictly by `substitution::check`.
    if let crate::ast::Expr::Rel(crate::ast::RelOp::Eq, rl, rr) = &replaced
        && crate::verify::rational_eval::univariate_fraction(rl, rr, &other).is_some()
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, &replaced, &step.after).ok()?;
    match step.rule.as_str() {
        "sys_nonlinear_subst" => {
            if !crate::verify::is_no_op(&step.before, ctx.original_problem)
                || !step.args.is_empty()
                || step.detail.is_some()
            {
                return None;
            }
            eq_equiv(&step.after, &replaced).then_some(())?;
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(other.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::ReducedEquation
                || proof.target_vars != std::slice::from_ref(&other)
                || proof.confidence != Confidence::Proved
                || !domain_check::intrinsic_only(&proof.domain, &proof.problem)
            {
                return None;
            }
            let expected = expected_isolated_tuples(&proof.answer, &pivot, &other, &g, rows)?;
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

fn find_isolation(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    free: &BTreeSet<SymbolId>,
    reduced: &Expr,
) -> Option<(SymbolId, SymbolId, Expr, Expr)> {
    for (idx, row) in rows.iter().enumerate() {
        for &(p_idx, o_idx) in &[(0, 1), (1, 0)] {
            let pivot = &vars[p_idx];
            let other = &vars[o_idx];
            if free.contains(pivot) {
                continue;
            }
            let Some(g) = isolate_linear(row, pivot) else {
                continue;
            };
            let replaced = substitute_one(&rows[1 - idx], pivot, &g);
            if eq_equiv(reduced, &replaced) {
                return Some((pivot.clone(), other.clone(), g, replaced));
            }
        }
    }
    None
}

pub(super) fn verify_back_sub_gate(
    ctx: &VerificationContext<'_>,
    step: &Step,
    vars: &[SymbolId; 2],
) -> Option<()> {
    let tag = SymbolId::new("__subproof_verified");
    if step.before != step.after
        || !step.args.is_empty()
        || ctx.prior_bindings.get(&tag) != Some(&step.before)
    {
        return None;
    }
    let Some(Answer::SolutionTuples {
        vars: out_vars,
        tuples,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    if out_vars != vars {
        return None;
    }
    check_tuples(ctx, vars, tuples, Completeness::Complete).ok()?;
    check_tuple_lines(step, tuples, None)
}

pub(super) fn verify_answer_soundness(
    ctx: &VerificationContext<'_>,
    vars: &[SymbolId; 2],
) -> Option<()> {
    match ctx.answer {
        None
        | Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => Some(()),
        Some(Answer::SolutionTuples {
            vars: out_vars,
            tuples,
            completeness: Completeness::Complete,
        }) if out_vars == vars => check_tuples(ctx, vars, tuples, Completeness::Complete).ok(),
        _ => None,
    }
}

pub(super) fn verify_answer_exact(
    ctx: &VerificationContext<'_>,
    vars: &[SymbolId; 2],
    expected: &[Tuple],
) -> Option<()> {
    match ctx.answer {
        None => Some(()),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) if expected.is_empty() => Some(()),
        Some(Answer::SolutionTuples {
            vars: out_vars,
            tuples,
            completeness: Completeness::Complete,
        }) if out_vars == vars && tuples.len() == expected.len() => {
            check_tuples(ctx, vars, tuples, Completeness::Complete).ok()?;
            expected
                .iter()
                .all(|exp| tuples.iter().any(|t| tuples_equivalent(t, exp, vars)))
                .then_some(())
        }
        _ => None,
    }
}

pub(super) fn eq_equiv(a: &Expr, b: &Expr) -> bool {
    let ra = residual(a);
    let rb = residual(b);
    eval::eval_diff_is_zero(&ra, &rb)
        || chain_equiv::chain_equiv(&ra, &rb)
        || crate::verify::calc_deriv_equiv::equivalent_in_domain(&ra, &rb, &Domain::real())
}

fn parse_surd_row(row: &Expr, vars: &[SymbolId; 2]) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let (a, b, c) = parse_surd_expr(&residual(row), vars)?;
    Some((a, b, QuadSurd::from_rat(&Rat::zero()).checked_sub(&c).ok()?))
}

fn parse_surd_expr(expr: &Expr, vars: &[SymbolId; 2]) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let z = || QuadSurd::from_rat(&Rat::zero());
    let o = || QuadSurd::from_rat(&Rat::one());
    if expr.free_symbols().is_empty() {
        return Some((z(), z(), exact_eval::constant_expr_value(expr)?));
    }
    match expr {
        Expr::Symbol(s) if s == &vars[0] => Some((o(), z(), z())),
        Expr::Symbol(s) if s == &vars[1] => Some((z(), o(), z())),
        Expr::Add(xs) => {
            let (mut a, mut b, mut c) = (z(), z(), z());
            for x in xs {
                let (ia, ib, ic) = parse_surd_expr(x, vars)?;
                a = a.checked_add(&ia).ok()?;
                b = b.checked_add(&ib).ok()?;
                c = c.checked_add(&ic).ok()?;
            }
            Some((a, b, c))
        }
        Expr::Mul(xs) => {
            let mut coeff = o();
            let mut lin = None;
            for x in xs {
                if x.free_symbols().is_empty() {
                    coeff = coeff
                        .checked_mul(&exact_eval::constant_expr_value(x)?)
                        .ok()?;
                } else if lin.is_none() {
                    lin = Some(parse_surd_expr(x, vars)?);
                } else {
                    return None;
                }
            }
            let (a, b, c) = lin?;
            Some((
                a.checked_mul(&coeff).ok()?,
                b.checked_mul(&coeff).ok()?,
                c.checked_mul(&coeff).ok()?,
            ))
        }
        _ => None,
    }
}

fn isolate_linear(row: &Expr, pivot: &SymbolId) -> Option<Expr> {
    let (coeff, rest) = split_linear_in(&residual(row), pivot)?;
    if coeff.is_zero() || rest.free_symbols().contains(pivot) {
        return None;
    }
    let scale = Rat::zero()
        .checked_sub(&Rat::one())
        .ok()?
        .checked_div(&coeff)
        .ok()?;
    Some(Expr::mul(vec![Expr::Rat(scale), rest]))
}

fn split_linear_in(expr: &Expr, pivot: &SymbolId) -> Option<(Rat, Expr)> {
    if !expr.free_symbols().contains(pivot) {
        return Some((Rat::zero(), expr.clone()));
    }
    match expr {
        Expr::Symbol(s) if s == pivot => Some((Rat::one(), Expr::int(0))),
        Expr::Add(xs) => {
            let mut c = Rat::zero();
            let mut rest = Vec::new();
            for x in xs {
                let (ic, ir) = split_linear_in(x, pivot)?;
                c = c.checked_add(&ic).ok()?;
                if ir != Expr::int(0) {
                    rest.push(ir);
                }
            }
            Some((
                c,
                if rest.is_empty() {
                    Expr::int(0)
                } else {
                    Expr::add(rest)
                },
            ))
        }
        Expr::Mul(xs) => {
            let mut rat = Rat::one();
            let mut lin = None;
            for x in xs {
                if !x.free_symbols().contains(pivot) {
                    rat = rat.checked_mul(&exact_eval::constant_rational(x)?).ok()?;
                } else if lin.is_none() {
                    lin = Some(split_linear_in(x, pivot)?);
                } else {
                    return None;
                }
            }
            let (c, r) = lin?;
            Some((
                c.checked_mul(&rat).ok()?,
                Expr::mul(vec![Expr::Rat(rat), r]),
            ))
        }
        _ => None,
    }
}

fn expected_isolated_tuples(
    answer: &Answer,
    pivot: &SymbolId,
    other: &SymbolId,
    g: &Expr,
    rows: &[Expr],
) -> Option<Vec<Tuple>> {
    let roots = match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => return Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots,
        _ => return None,
    };
    let mut out: Vec<Tuple> = Vec::new();
    for root in roots {
        let p_val = substitute_one(g, other, &root.expr);
        let p_eval = exact_eval::constant_expr_value(&p_val)?.to_expr();
        let mut tuple = Tuple::new();
        tuple.insert(pivot.clone(), p_eval);
        tuple.insert(other.clone(), root.expr.clone());
        if rows.iter().all(|r| satisfies(r, &tuple))
            && !out
                .iter()
                .any(|prev| tuples_equivalent(prev, &tuple, &[pivot.clone(), other.clone()]))
        {
            out.push(tuple);
        }
    }
    Some(out)
}
