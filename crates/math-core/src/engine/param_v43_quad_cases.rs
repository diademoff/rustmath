//! Part B parametric case-split solver for factored polynomial, split-quadratic,
//! and rational equations and inequalities (`target_var = x`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Condition, Expr, Guard, MAX_CONDITIONAL_BRANCHES, Obligation, Opts, RelOp,
    Report, Solution, SymbolId,
};
use crate::canon::interval::canonical_guard;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::alg::{certified_poly_roots, outer_samples};
use super::cases_build::{
    RawBranch, RootGroup, answer_from_sign_chart, finalize_conditional, symbolic_root_expr,
};
use super::cases_extract::extract_factored;

#[derive(Clone, Debug)]
pub(super) struct LinFactor {
    pub(super) c1: MultiPoly,
    pub(super) c0: MultiPoly,
    pub(super) mult: i32,
}

#[derive(Clone, Debug)]
pub(super) struct FactoredParam {
    pub(super) op: RelOp,
    pub(super) var: SymbolId,
    pub(super) lead_scale: Rat,
    pub(super) lead_factors: Vec<(MultiPoly, i32)>,
    pub(super) factors: Vec<LinFactor>,
}

/// Attempts Part B parametric case-split solving for `input` with target `x`.
pub(super) fn try_solve_parametric(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
    let Expr::Rel(op, lhs, rhs) = input else {
        return None;
    };
    let syms = input.free_symbols();
    let var = match opts.target_var() {
        Some(v) => v.clone(),
        None => {
            let x = SymbolId::new("x");
            if !syms.contains(&x) || syms.iter().any(|s| matches!(s.as_str(), "y" | "z" | "w")) {
                return None;
            }
            x
        }
    };
    if !syms.contains(&var) || syms.len() < 2 || syms.len() > 4 {
        return None;
    }
    let fp = extract_factored(*op, lhs, rhs, &var)?;
    if fp.factors.is_empty() {
        return None;
    }
    let params: Vec<SymbolId> = syms.into_iter().filter(|s| s != &var).collect();
    if params.len() == 1 {
        return solve_single_param(input, &fp, &params[0]);
    }
    super::cases_multi::solve_multi_param(input, &fp)
}

fn solve_single_param(
    problem: &Expr,
    fp: &FactoredParam,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let crit_polys = collect_case_crit_polys(fp, param)?;
    let mut crit_surds = Vec::new();
    for p in &crit_polys {
        crit_surds.extend(certified_poly_roots(p)?);
    }
    let crit_surds = super::super::ineq_extra::sorted_roots(crit_surds).ok()?;
    if crit_surds.iter().all(|s| s.b().is_zero()) {
        let rats: Vec<Rat> = crit_surds.iter().map(|s| s.a().clone()).collect();
        return solve_1d_rational_cells(problem, fp, param, &rats);
    }
    if crit_polys.len() == 1 && crit_polys[0].degree() == Some(2) {
        return solve_single_quad_split(problem, fp, param, &crit_polys[0], &crit_surds);
    }
    None
}

fn collect_case_crit_polys(fp: &FactoredParam, param: &SymbolId) -> Option<Vec<UniPoly>> {
    let mut out = Vec::new();
    let mut push = |mp: &MultiPoly| -> Option<()> {
        let u = UniPoly::from_expr(&mp.to_expr(), param).ok()??;
        if u.degree().is_some_and(|d| d >= 1) {
            let mon = u.monic().ok()?;
            if !out.contains(&mon) {
                out.push(mon);
            }
        }
        Some(())
    };
    for (p, _) in &fp.lead_factors {
        push(p)?;
    }
    for f in &fp.factors {
        push(&f.c1)?;
        if f.c1.as_constant().is_none() {
            push(&f.c0)?;
        }
    }
    for i in 0..fp.factors.len() {
        for j in (i + 1)..fp.factors.len() {
            let cross = fp.factors[i]
                .c0
                .checked_mul(&fp.factors[j].c1)
                .ok()?
                .checked_sub(&fp.factors[j].c0.checked_mul(&fp.factors[i].c1).ok()?)
                .ok()?;
            push(&cross)?;
        }
    }
    Some(out)
}

fn solve_1d_rational_cells(
    problem: &Expr,
    fp: &FactoredParam,
    param: &SymbolId,
    crit: &[Rat],
) -> Option<(Solution, Report)> {
    if 2 * crit.len() + 1 > MAX_CONDITIONAL_BRANCHES {
        return None;
    }
    let crit_surds: Vec<QuadSurd> = crit.iter().map(QuadSurd::from_rat).collect();
    let witnesses = outer_samples(&crit_surds)?;
    let mut branches = Vec::with_capacity(2 * crit.len() + 1);
    for idx in 0..=crit.len() {
        let mut guards = Vec::new();
        if idx > 0 {
            guards.push(param_guard(RelOp::Gt, param, &crit[idx - 1])?);
        }
        if idx < crit.len() {
            guards.push(param_guard(RelOp::Lt, param, &crit[idx])?);
        }
        let cond = Condition::from_guards(guards);
        let (ans, obl) = build_cell_answer(fp, param, witnesses[idx].a(), false)?;
        branches.push(RawBranch {
            condition: cond,
            answer: ans,
            obligation: obl,
        });
        if idx < crit.len() {
            let eq_cond = Condition::from_guards([param_guard(RelOp::Eq, param, &crit[idx])?]);
            let (pt_ans, pt_obl) = build_cell_answer(fp, param, &crit[idx], true)?;
            branches.push(RawBranch {
                condition: eq_cond,
                answer: pt_ans,
                obligation: pt_obl,
            });
        }
    }
    finalize_conditional(problem, &fp.var, fp.op, branches)
}

fn solve_single_quad_split(
    problem: &Expr,
    fp: &FactoredParam,
    param: &SymbolId,
    quad: &UniPoly,
    roots: &[QuadSurd],
) -> Option<(Solution, Report)> {
    if roots.len() != 2 {
        return None;
    }
    let samples = outer_samples(roots)?;
    let expr = quad.to_expr(param);
    let g_lt = canonical_guard(RelOp::Lt, expr.clone(), Expr::int(0)).ok()?;
    let g_eq = canonical_guard(RelOp::Eq, expr.clone(), Expr::int(0)).ok()?;
    let g_gt = canonical_guard(RelOp::Gt, expr, Expr::int(0)).ok()?;
    let (w_neg, w_pos) = if quad.leading_coeff()?.is_positive() {
        (&samples[1], &samples[2])
    } else {
        (&samples[2], &samples[1])
    };
    let (ans_lt, obl_lt) = build_cell_answer(fp, param, w_neg.a(), false)?;
    let (ans_gt, obl_gt) = build_cell_answer(fp, param, w_pos.a(), false)?;
    let (ans_eq, obl_eq) = build_cell_answer_at(fp, param, &roots[0], false)?;
    let branches = vec![
        RawBranch {
            condition: Condition::from_guards([g_lt]),
            answer: ans_lt,
            obligation: obl_lt,
        },
        RawBranch {
            condition: Condition::from_guards([g_eq]),
            answer: ans_eq,
            obligation: obl_eq,
        },
        RawBranch {
            condition: Condition::from_guards([g_gt]),
            answer: ans_gt,
            obligation: obl_gt,
        },
    ];
    finalize_conditional(problem, &fp.var, fp.op, branches)
}

fn build_cell_answer(
    fp: &FactoredParam,
    param: &SymbolId,
    witness: &Rat,
    at_point: bool,
) -> Option<(Answer, Obligation)> {
    build_cell_answer_at(fp, param, &QuadSurd::from_rat(witness), at_point)
}

fn eval_lead_at(
    fp: &FactoredParam,
    param: &SymbolId,
    witness: &QuadSurd,
) -> Option<Option<Ordering>> {
    let mut lead_sign = fp.lead_scale.cmp(&Rat::zero());
    for (p, mult) in &fp.lead_factors {
        let val = UniPoly::from_expr(&p.to_expr(), param)
            .ok()??
            .eval_surd(witness)
            .ok()?;
        let s = val.sign_real().ok()?;
        if s == Ordering::Equal {
            if *mult < 0 {
                return Some(None);
            }
            lead_sign = Ordering::Equal;
        } else if s == Ordering::Less && mult.unsigned_abs() % 2 == 1 {
            lead_sign = lead_sign.reverse();
        }
    }
    Some(Some(lead_sign))
}

#[allow(clippy::large_enum_variant)]
enum FactorEval {
    Root(QuadSurd, Expr, i32),
    ConstApplied,
    ZeroDen,
}

fn build_cell_answer_at(
    fp: &FactoredParam,
    param: &SymbolId,
    witness: &QuadSurd,
    at_point: bool,
) -> Option<(Answer, Obligation)> {
    let Some(mut lead_sign) = eval_lead_at(fp, param, witness)? else {
        return Some(no_sol_branch());
    };
    let mut items: Vec<(QuadSurd, Expr, i32)> = Vec::new();
    for f in &fp.factors {
        match eval_lin_factor(f, param, witness, at_point, &mut lead_sign)? {
            FactorEval::Root(v, e, m) => items.push((v, e, m)),
            FactorEval::ConstApplied => {}
            FactorEval::ZeroDen => return Some(no_sol_branch()),
        }
    }
    let groups = merge_sorted_roots(items)?;
    answer_from_sign_chart(fp.op, &fp.var, lead_sign, &groups)
}

fn eval_lin_factor(
    f: &LinFactor,
    param: &SymbolId,
    witness: &QuadSurd,
    at_point: bool,
    lead_sign: &mut Ordering,
) -> Option<FactorEval> {
    let c1_val = UniPoly::from_expr(&f.c1.to_expr(), param)
        .ok()??
        .eval_surd(witness)
        .ok()?;
    let c0_val = UniPoly::from_expr(&f.c0.to_expr(), param)
        .ok()??
        .eval_surd(witness)
        .ok()?;
    let s1 = c1_val.sign_real().ok()?;
    if s1 == Ordering::Equal {
        let s0 = c0_val.sign_real().ok()?;
        if s0 == Ordering::Equal {
            if f.mult < 0 {
                return Some(FactorEval::ZeroDen);
            }
            *lead_sign = Ordering::Equal;
        } else if s0 == Ordering::Less && f.mult.unsigned_abs() % 2 == 1 {
            *lead_sign = lead_sign.reverse();
        }
        return Some(FactorEval::ConstApplied);
    }
    if s1 == Ordering::Less && f.mult.unsigned_abs() % 2 == 1 {
        *lead_sign = lead_sign.reverse();
    }
    let neg = QuadSurd::from_rat(&Rat::from_i64(-1));
    let r_val = c0_val.checked_mul(&neg).ok()?.checked_div(&c1_val).ok()?;
    let r_expr = if at_point {
        r_val.to_expr()
    } else {
        symbolic_root_expr(&f.c1, &f.c0)?
    };
    Some(FactorEval::Root(r_val, r_expr, f.mult))
}

fn no_sol_branch() -> (Answer, Obligation) {
    (
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Obligation::NoSolutionProof,
    )
}

fn merge_sorted_roots(mut items: Vec<(QuadSurd, Expr, i32)>) -> Option<Vec<RootGroup>> {
    for i in 1..items.len() {
        let mut j = i;
        while j > 0 && items[j - 1].0.cmp_real(&items[j].0).ok()? == Ordering::Greater {
            items.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut groups: Vec<(QuadSurd, RootGroup)> = Vec::new();
    for (val, expr, mult) in items {
        let (nm, dm) = if mult > 0 {
            (mult.unsigned_abs(), 0)
        } else {
            (0, mult.unsigned_abs())
        };
        if let Some((prev_v, prev_g)) = groups.last_mut()
            && prev_v.cmp_real(&val).ok()? == Ordering::Equal
        {
            prev_g.num_mult += nm;
            prev_g.den_mult += dm;
            if expr.node_count() < prev_g.expr.node_count() {
                prev_g.expr = expr;
            }
            continue;
        }
        groups.push((
            val,
            RootGroup {
                expr,
                num_mult: nm,
                den_mult: dm,
            },
        ));
    }
    Some(groups.into_iter().map(|(_, g)| g).collect())
}

fn param_guard(op: RelOp, param: &SymbolId, val: &Rat) -> Option<Guard> {
    let val_e = if val.is_integer() {
        Expr::Int(val.numer())
    } else {
        Expr::Rat(val.clone())
    };
    canonical_guard(op, Expr::Symbol(param.clone()), val_e).ok()
}
