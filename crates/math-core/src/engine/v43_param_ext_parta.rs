//! Family D4 Part 1: Part A parametric dispatch, contract guard, and sum of nonnegative terms = 0.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Expr, FuncKind, Guard, MethodId, Opts, RelOp, Report,
    Root, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{RawBranch, finalize_conditional, finalize_uniform, linear_guard};
use super::v43_param_ext_parta_exp::try_exp_quad_irrat_disc;
use super::v43_param_ext_parta_misc::try_parta_misc;
use super::v43_param_ext_util::{as_i64, exact_poly_sqrt, rat_expr};

pub(super) fn try_solve_parta(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, param)) = detect_var_and_param(input, opts.target_var()) else {
        return Ok(None);
    };
    if let Some(res) = try_sum_nonneg_eq_zero(input, &var, &param)
        .or_else(|| try_exp_quad_irrat_disc(input, &var, &param))
        .or_else(|| try_parta_misc(input, &var, &param))
    {
        return Ok(Some(res));
    }
    Ok(None)
}

/// STRICT contract guard: when `target_var == None`, defaulting to `x` is ONLY
/// allowed when `syms.len() == 2`, `syms.contains("x")`, and the other symbol
/// is NOT `y`, `z`, or `w`.
fn detect_var_and_param(
    input: &Expr,
    target_var: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId)> {
    if !matches!(input, Expr::Rel(..)) {
        return None;
    }
    let syms = input.free_symbols();
    if syms.len() != 2 {
        return None;
    }
    let var = match target_var {
        Some(v) if syms.contains(v) => v.clone(),
        Some(_) => return None,
        None => {
            let x = SymbolId::new("x");
            if syms.contains(&x) && !syms.iter().any(|s| matches!(s.as_str(), "y" | "z" | "w")) {
                x
            } else {
                return None;
            }
        }
    };
    let param = syms.into_iter().find(|s| s != &var)?;
    Some((var, param))
}

struct NonnegTerm {
    coeff_zero_at: Option<Rat>,
    is_sqrt: bool,
    lin_a: Rat,
    lin_b: Rat,
}

fn try_sum_nonneg_eq_zero(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (t0, t1, crit) = parse_sum_nonneg(problem, var, param)?;
    let gen_ans = solve_nonneg_active(&t0, &t1, true, true)?;
    let pt_answers: Vec<(Rat, Answer)> = crit
        .iter()
        .map(|c| {
            let a0 = t0.coeff_zero_at.as_ref() != Some(c);
            let a1 = t1.coeff_zero_at.as_ref() != Some(c);
            Some((c.clone(), solve_nonneg_active(&t0, &t1, a0, a1)?))
        })
        .collect::<Option<Vec<_>>>()?;
    if pt_answers.iter().all(|(_, ans)| ans == &gen_ans) {
        return finalize_uniform(
            problem,
            vec![var.clone()],
            gen_ans,
            MethodId::ParametricStandard,
        );
    }
    let mut branches = Vec::with_capacity(crit.len() + 1);
    let neqs: Vec<Guard> = crit
        .iter()
        .map(|c| linear_guard(param, RelOp::Neq, c))
        .collect();
    branches.push(RawBranch {
        condition: Condition::from_guards(neqs),
        answer: gen_ans,
        rule: "param_v43_quad_case",
    });
    for (c, ans) in pt_answers {
        branches.push(RawBranch {
            condition: Condition::from_guards([linear_guard(param, RelOp::Eq, &c)]),
            answer: ans,
            rule: "param_v43_quad_case",
        });
    }
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::ParametricStandard,
        branches,
    )
}

fn parse_sum_nonneg(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(NonnegTerm, NonnegTerm, Vec<Rat>)> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    let sum_e = if as_i64(r) == Some(0) {
        l.as_ref()
    } else if as_i64(l) == Some(0) {
        r.as_ref()
    } else {
        return None;
    };
    let Expr::Add(terms) = sum_e else { return None };
    if terms.len() != 2 {
        return None;
    }
    let t0 = parse_nonneg_term(&terms[0], var, param)?;
    let t1 = parse_nonneg_term(&terms[1], var, param)?;
    let mut crit: Vec<Rat> = [t0.coeff_zero_at.clone(), t1.coeff_zero_at.clone()]
        .into_iter()
        .flatten()
        .collect();
    crit.sort();
    crit.dedup();
    (!crit.is_empty() && crit.len() <= 2).then_some((t0, t1, crit))
}

fn solve_nonneg_active(t0: &NonnegTerm, t1: &NonnegTerm, a0: bool, a1: bool) -> Option<Answer> {
    let mut req_root: Option<Rat> = None;
    for (act, t) in [(a0, t0), (a1, t1)] {
        if act {
            let r = t.lin_b.neg_val().checked_div(&t.lin_a).ok()?;
            if req_root.as_ref().is_some_and(|prev| prev != &r) {
                return Some(Answer::NoSolution {
                    base_set: BaseSet::Real,
                });
            }
            req_root = Some(r);
        }
    }
    let r = req_root?;
    for t in [t0, t1] {
        if t.is_sqrt
            && t.lin_a
                .checked_mul(&r)
                .ok()?
                .checked_add(&t.lin_b)
                .ok()?
                .is_negative()
        {
            return Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            });
        }
    }
    Some(Answer::RootSet {
        roots: vec![Root {
            expr: rat_expr(&r),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    })
}

fn parse_nonneg_term(term: &Expr, var: &SymbolId, param: &SymbolId) -> Option<NonnegTerm> {
    let (coeff_e, atom_e) = match term {
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _) => (None, term),
        Expr::Mul(fs) if fs.len() == 2 => {
            if matches!(&fs[1], Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _)) {
                (Some(&fs[0]), &fs[1])
            } else if matches!(&fs[0], Expr::Func(FuncKind::Sqrt | FuncKind::Abs, _)) {
                (Some(&fs[1]), &fs[0])
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let coeff_zero_at = match coeff_e {
        None => None,
        Some(ce) => {
            let u = UniPoly::from_expr(ce, param).ok()??;
            if u.degree() == Some(0) && u.coeff(0).is_positive() {
                None
            } else if u.degree() == Some(2) && u.leading_coeff()?.is_positive() {
                let q = exact_poly_sqrt(&u)?;
                (q.degree() == Some(1))
                    .then(|| q.coeff(0).neg_val().checked_div(&q.coeff(1)).ok())
                    .flatten()
            } else {
                return None;
            }
        }
    };
    let (is_sqrt, inner) = match atom_e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (true, &a[0]),
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (false, &a[0]),
        _ => return None,
    };
    let u = UniPoly::from_expr(inner, var).ok()??;
    (u.degree() == Some(1)).then(|| NonnegTerm {
        coeff_zero_at,
        is_sqrt,
        lin_a: u.coeff(1),
        lin_b: u.coeff(0),
    })
}
