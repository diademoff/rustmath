//! Post-expansion exact 2x2 constant-coefficient linear and triangular system
//! solvers for systems whose derivatives have been expanded by `deriv_eval_v43`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, RelOp, Report,
    RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::rational::extract_multivar_rational;
use crate::verify::{domain_check_const, verify};

use super::super::eval_point::substitute_many;
use super::super::eval_where_v43::collect_intrinsic_domain;
use super::super::limits_helpers::substitute;
use super::super::poly_extract::rat_expr;
use super::eval_closed_with_abs;

/// Solves a 2x2 linear system with exact constant (possibly `pi`/`sqrt`) coefficients.
pub(super) fn try_solve_const_linear_2x2(
    input: &Expr,
    expanded: &Expr,
    eqs: &[Expr],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if eqs.len() != 2 || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _))) {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = eqs
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    let (v0, v1) = (&vars[0], &vars[1]);
    let Some((a1, b1, c1)) = extract_linear_2var(&eqs[0], v0, v1)? else {
        return Ok(None);
    };
    let Some((a2, b2, c2)) = extract_linear_2var(&eqs[1], v0, v1)? else {
        return Ok(None);
    };
    let det = canon(&sub_expr(mul2(&a1, &b2), mul2(&a2, &b1)))?;
    if !is_const_nonzero(&det)? {
        return Ok(None);
    }
    let x_num = canon(&sub_expr(mul2(&c1, &b2), mul2(&c2, &b1)))?;
    let y_num = canon(&sub_expr(mul2(&a1, &c2), mul2(&a2, &c1)))?;
    let x_val = canon(&div_expr(x_num, det.clone()))?;
    let y_val = canon(&div_expr(y_num, det))?;
    let mut tuple = BTreeMap::new();
    tuple.insert(v0.clone(), x_val);
    tuple.insert(v1.clone(), y_val);
    Ok(finalize_tuples(input, expanded, vars, vec![tuple]))
}

/// Solves an `n`-equation triangular system by peeling 1-unknown equations iteratively.
pub(super) fn try_solve_triangular(
    input: &Expr,
    expanded: &Expr,
    eqs: &[Expr],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !(2..=5).contains(&eqs.len()) || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = eqs
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != eqs.len() {
        return Ok(None);
    }
    let mut tuples = vec![BTreeMap::new()];
    let mut used = vec![false; eqs.len()];
    for _ in 0..eqs.len() {
        let Some((eq_idx, var)) = pick_univariate_eq(eqs, &used, &tuples[0]) else {
            return Ok(None);
        };
        used[eq_idx] = true;
        let mut next_tuples = Vec::new();
        for env in &tuples {
            let sub_eq = substitute_many(&eqs[eq_idx], env);
            let Some(roots) = solve_univar_eq(&sub_eq, &var)? else {
                return Ok(None);
            };
            for r in roots {
                let mut next = env.clone();
                next.insert(var.clone(), r);
                next_tuples.push(next);
            }
            if next_tuples.len() > 16 {
                return Ok(None);
            }
        }
        tuples = next_tuples;
        if tuples.is_empty() {
            return Ok(None);
        }
    }
    tuples.sort();
    tuples.dedup();
    Ok(finalize_tuples(input, expanded, vars, tuples))
}

fn pick_univariate_eq(
    eqs: &[Expr],
    used: &[bool],
    sample_env: &BTreeMap<SymbolId, Expr>,
) -> Option<(usize, SymbolId)> {
    for (idx, eq) in eqs.iter().enumerate() {
        if used[idx] {
            continue;
        }
        let rem: Vec<SymbolId> = eq
            .free_symbols()
            .into_iter()
            .filter(|s| !sample_env.contains_key(s))
            .collect();
        if rem.len() == 1 {
            return Some((idx, rem[0].clone()));
        }
    }
    None
}

fn solve_univar_eq(eq: &Expr, var: &SymbolId) -> Result<Option<Vec<Expr>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let nl = eval_closed_with_abs(l)?;
    let nr = eval_closed_with_abs(r)?;
    if let Some(val) = direct_linear_solve(&nl, &nr, var)? {
        return Ok(Some(vec![val]));
    }
    let diff = canon(&sub_expr(nl.clone(), nr.clone()))?;
    let Some((num, den)) = extract_multivar_rational(&diff)? else {
        return Ok(None);
    };
    let deg = num.degree_in(var);
    if deg == 0 || deg > 2 {
        return Ok(None);
    }
    let coeffs = num.coeffs_in(var);
    let c0 = poly_const(coeffs.get(&0))?;
    let c1 = poly_const(coeffs.get(&1))?;
    let c2 = poly_const(coeffs.get(&2))?;
    let cands = if deg == 1 {
        let root = c0.neg_val().checked_div(&c1).ok();
        root.map(|v| vec![rat_expr(&v)]).unwrap_or_default()
    } else {
        quad_real_roots(&c2, &c1, &c0)?
    };
    let mut kept = Vec::new();
    for cand in cands {
        let den_at = substitute(&den.to_expr(), var, &cand);
        let den_val = eval_closed_with_abs(&den_at)?;
        if is_const_nonzero(&den_val)?
            && domain_check_const::reject_unsatisfiable_const(&cand, BaseSet::Real).is_ok()
        {
            kept.push(cand);
        }
    }
    Ok(Some(kept))
}

fn direct_linear_solve(l: &Expr, r: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let diff = canon_expand(&sub_expr(l.clone(), r.clone()))?;
    let Some((a, b)) = split_affine_1var(&diff, var)? else {
        return Ok(None);
    };
    if !is_const_nonzero(&a)? {
        return Ok(None);
    }
    let raw = div_expr(Expr::mul(vec![Expr::int(-1), b]), a);
    let val = eval_closed_with_abs(&raw)?;
    Ok(
        domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real)
            .is_ok()
            .then_some(val),
    )
}

fn split_affine_1var(expr: &Expr, var: &SymbolId) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut a_terms = Vec::new();
    let mut b_terms = Vec::new();
    for t in terms {
        if !t.free_symbols().contains(var) {
            b_terms.push(t.clone());
        } else if let Some(coeff) = linear_coeff(t, var) {
            a_terms.push(coeff);
        } else {
            return Ok(None);
        }
    }
    Ok(Some((sum_canon(a_terms)?, sum_canon(b_terms)?)))
}

fn extract_linear_2var(
    eq: &Expr,
    v0: &SymbolId,
    v1: &SymbolId,
) -> Result<Option<(Expr, Expr, Expr)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let diff = canon_expand(&sub_expr(canon(l)?, canon(r)?))?;
    let terms = match &diff {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut a0, mut a1, mut c) = (Vec::new(), Vec::new(), Vec::new());
    for t in terms {
        let syms = t.free_symbols();
        if syms.is_empty() {
            c.push(Expr::mul(vec![Expr::int(-1), t.clone()]));
        } else if syms.len() == 1 && syms.contains(v0) {
            let Some(k) = linear_coeff(t, v0) else {
                return Ok(None);
            };
            a0.push(k);
        } else if syms.len() == 1 && syms.contains(v1) {
            let Some(k) = linear_coeff(t, v1) else {
                return Ok(None);
            };
            a1.push(k);
        } else {
            return Ok(None);
        }
    }
    Ok(Some((sum_canon(a0)?, sum_canon(a1)?, sum_canon(c)?)))
}

fn linear_coeff(term: &Expr, var: &SymbolId) -> Option<Expr> {
    if matches!(term, Expr::Symbol(s) if s == var) {
        return Some(Expr::int(1));
    }
    let Expr::Mul(factors) = term else {
        return None;
    };
    let mut seen = 0usize;
    let mut rest = Vec::with_capacity(factors.len());
    for f in factors {
        if matches!(f, Expr::Symbol(s) if s == var) {
            seen += 1;
        } else if f.free_symbols().contains(var) {
            return None;
        } else {
            rest.push(f.clone());
        }
    }
    if seen != 1 {
        return None;
    }
    Some(if rest.is_empty() {
        Expr::int(1)
    } else if rest.len() == 1 {
        rest.into_iter().next().unwrap_or_else(|| Expr::int(1))
    } else {
        Expr::mul(rest)
    })
}

fn poly_const(poly: Option<&crate::poly::MultiPoly>) -> Result<Rat, Unsupported> {
    let Some(p) = poly else {
        return Ok(Rat::zero());
    };
    if p.is_zero() {
        return Ok(Rat::zero());
    }
    p.as_constant()
        .cloned()
        .ok_or(Unsupported::OutOfScope("non_constant_poly_coeff"))
}

fn quad_real_roots(a: &Rat, b: &Rat, c: &Rat) -> Result<Vec<Expr>, Unsupported> {
    let b2 = b
        .checked_mul(b)
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let ac4 = a
        .checked_mul(c)
        .and_then(|v| v.checked_mul(&Rat::from_i64(4)))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let disc = b2
        .checked_sub(&ac4)
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    if disc.is_negative() {
        return Ok(Vec::new());
    }
    let two_a = a
        .checked_mul(&Rat::from_i64(2))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let neg_b = QuadSurd::from_rat(&b.neg_val());
    let den = QuadSurd::from_rat(&two_a);
    let sd = QuadSurd::from_sqrt_rat(&disc)?;
    if sd.is_zero() {
        return Ok(vec![neg_b.checked_div(&den)?.to_expr()]);
    }
    let r1 = neg_b.checked_sub(&sd)?.checked_div(&den)?.to_expr();
    let r2 = neg_b.checked_add(&sd)?.checked_div(&den)?.to_expr();
    Ok(vec![r1, r2])
}

fn is_const_nonzero(expr: &Expr) -> Result<bool, Unsupported> {
    if !expr.free_symbols().is_empty() {
        return Ok(false);
    }
    if let Some(s) = QuadSurd::try_from_expr(expr)? {
        return Ok(!s.is_zero());
    }
    match expr {
        Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => Ok(true),
        Expr::Mul(xs) => {
            for x in xs {
                if !is_const_nonzero(x)? {
                    return Ok(false);
                }
            }
            Ok(!xs.is_empty())
        }
        _ => Ok(false),
    }
}

fn finalize_tuples(
    input: &Expr,
    expanded: &Expr,
    vars: Vec<SymbolId>,
    tuples: Vec<BTreeMap<SymbolId, Expr>>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    collect_intrinsic_domain(input, &mut domain);
    collect_intrinsic_domain(expanded, &mut domain);
    let step0 = Step::transform(
        RuleId::new("deriv_eval_terms"),
        input.clone(),
        expanded.clone(),
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    let step1 = Step::conclusion(
        RuleId::new("sys_nonlinear_subst"),
        expanded.clone(),
        expanded.clone(),
        Obligation::NonlinearSystemProof,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vars.clone(),
        steps: vec![step0, step1],
        answer: Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn sum_canon(terms: Vec<Expr>) -> Result<Expr, Unsupported> {
    if terms.is_empty() {
        Ok(Expr::int(0))
    } else {
        canon(&Expr::add(terms))
    }
}

fn sub_expr(a: Expr, b: Expr) -> Expr {
    Expr::add(vec![a, Expr::mul(vec![Expr::int(-1), b])])
}

fn mul2(a: &Expr, b: &Expr) -> Expr {
    Expr::mul(vec![a.clone(), b.clone()])
}

fn div_expr(a: Expr, b: Expr) -> Expr {
    Expr::mul(vec![a, Expr::pow(b, Expr::int(-1))])
}
