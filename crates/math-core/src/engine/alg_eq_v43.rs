//! Exact v4.3.0 univariate equation fallback routes:
//! 1. Negative / high-power quadratic trinomials (`a*x^(2k) + b*x^k + c = 0`).
//! 2. Square-root quotient and nested square-root equations (via `alg_eq_v43_rad`).
//! 3. Isolated real constant linear equations (`x = C`, `C` ground real expr).
//!
//! Independently verified by `verify::alg_eq_v43_verify`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, CalcKind, CalcLine, Completeness, Confidence, Constraint, Domain, Expr,
    MethodId, Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, StepDetail, StepKind,
    SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::verify::verify;

use super::alg_eq::difference;
use super::alg_eq_v43_rad::{try_nested_sqrt, try_sqrt_quotient};
use super::eval_point::exact_rat_nth_root;
use super::poly_extract::rat_expr;

/// Attempts all v4.3.0 univariate equation fallback routes.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return Ok(None);
    };
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if let Some(target) = opts.target_var()
        && target != &var
    {
        return Ok(None);
    }
    let candidate = try_power_trinomial(input, left, right, &var)?
        .or(try_sqrt_quotient(input, left, right, &var)?)
        .or(try_nested_sqrt(input, left, right, &var)?)
        .or(try_isolated_const_linear(input, left, right, &var)?);
    let Some(solution) = candidate else {
        return Ok(None);
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn try_power_trinomial(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let diff = canon(&difference(left, right))?;
    let Some((a, b, c, k)) = parse_power_trinomial(&diff, var) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    if k < 0 {
        domain.insert(Constraint::non_zero(Expr::Symbol(var.clone())));
    }
    let Some(t_roots) = solve_quad_rat(&a, &b, &c)? else {
        return Ok(None);
    };
    let Some(x_roots) = solve_t_roots(&t_roots, k)? else {
        return Ok(None);
    };
    let (answer, obligation) = if x_roots.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        let roots = x_roots
            .into_iter()
            .map(|expr| Root {
                expr,
                multiplicity: 1,
            })
            .collect();
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation { degree: 2 },
        )
    };
    Ok(Some(build_eq_solution(
        input, var, answer, obligation, domain, None,
    )))
}

fn solve_quad_rat(a: &Rat, b: &Rat, c: &Rat) -> Result<Option<Vec<Rat>>, Unsupported> {
    let disc = b
        .checked_mul(b)
        .and_then(|bb| {
            let four_ac = a.checked_mul(c)?.checked_mul(&Rat::from_i64(4))?;
            bb.checked_sub(&four_ac)
        })
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    if disc.is_negative() {
        return Ok(Some(Vec::new()));
    }
    let Some(sqrt_d) = disc.checked_exact_sqrt().ok().flatten() else {
        return Ok(None);
    };
    let two_a = a
        .checked_mul(&Rat::from_i64(2))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let mut out = vec![
        b.neg_val()
            .checked_sub(&sqrt_d)
            .and_then(|n| n.checked_div(&two_a))
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?,
    ];
    if !sqrt_d.is_zero() {
        out.push(
            b.neg_val()
                .checked_add(&sqrt_d)
                .and_then(|n| n.checked_div(&two_a))
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?,
        );
    }
    Ok(Some(out))
}

fn solve_t_roots(t_roots: &[Rat], k: i64) -> Result<Option<BTreeSet<Expr>>, Unsupported> {
    let abs_k = u32::try_from(k.unsigned_abs()).unwrap_or(1);
    let mut x_roots = BTreeSet::new();
    for t in t_roots {
        if t.is_zero() {
            if k > 0 {
                x_roots.insert(Expr::int(0));
            }
            continue;
        }
        let target = if k < 0 {
            t.checked_recip()
                .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?
        } else {
            t.clone()
        };
        if abs_k.is_multiple_of(2) && target.is_negative() {
            continue;
        }
        let Some(r) = exact_rat_nth_root(&target, abs_k) else {
            return Ok(None);
        };
        x_roots.insert(rat_expr(&r));
        if abs_k.is_multiple_of(2) {
            x_roots.insert(rat_expr(&r.neg_val()));
        }
    }
    Ok(Some(x_roots))
}

fn parse_power_trinomial(diff: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat, i64)> {
    let terms = match diff {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut by_exp: std::collections::BTreeMap<i64, Rat> = std::collections::BTreeMap::new();
    for term in terms {
        let (c, e) = monomial_int_pow(term, var)?;
        let next = by_exp
            .get(&e)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(&c)
            .ok()?;
        if next.is_zero() {
            by_exp.remove(&e);
        } else {
            by_exp.insert(e, next);
        }
    }
    let nonzero_exps: Vec<i64> = by_exp.keys().copied().filter(|&e| e != 0).collect();
    if nonzero_exps.len() != 2 {
        return None;
    }
    let (e1, e2) = (nonzero_exps[0], nonzero_exps[1]);
    let k = if e1 == 2 * e2 {
        e2
    } else if e2 == 2 * e1 {
        e1
    } else {
        return None;
    };
    if !(2..=12).contains(&k.unsigned_abs()) {
        return None;
    }
    Some((
        by_exp.get(&(2 * k))?.clone(),
        by_exp.get(&k)?.clone(),
        by_exp.get(&0).cloned().unwrap_or_else(Rat::zero),
        k,
    ))
}

fn monomial_int_pow(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    if let Some(r) = as_rat(expr) {
        return Some((r, 0));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            let er = as_rat(e).filter(Rat::is_integer)?;
            Some((Rat::one(), er.numer().to_i64()?))
        }
        Expr::Mul(xs) => {
            let (mut coeff, mut exp) = (Rat::one(), 0_i64);
            for x in xs {
                let (c, e) = monomial_int_pow(x, var)?;
                coeff = coeff.checked_mul(&c).ok()?;
                exp = exp.checked_add(e)?;
            }
            Some((coeff, exp))
        }
        _ => None,
    }
}

fn try_isolated_const_linear(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let rhs = if matches!(left, Expr::Symbol(s) if s == var) && right.free_symbols().is_empty() {
        right
    } else if matches!(right, Expr::Symbol(s) if s == var) && left.free_symbols().is_empty() {
        left
    } else {
        return Ok(None);
    };
    if crate::verify::domain_check_const::reject_unsatisfiable_const(rhs, BaseSet::Real).is_err() {
        return Ok(None);
    }
    let val = canon(rhs)?;
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: val.clone(),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    let detail = Some(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(var.clone())),
        var: None,
        formula: None,
        chain: vec![rhs.clone(), val],
        confidence: Confidence::Proved,
    }]));
    Ok(Some(build_eq_solution(
        input,
        var,
        answer,
        Obligation::RootIsolation { degree: 1 },
        Domain::real(),
        detail,
    )))
}

pub(super) fn build_eq_solution(
    input: &Expr,
    var: &SymbolId,
    answer: Answer,
    obligation: Obligation,
    domain: Domain,
    detail: Option<StepDetail>,
) -> Solution {
    let after = match &answer {
        Answer::RootSet { roots, .. } if roots.len() == 1 => {
            Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), roots[0].expr.clone())
        }
        _ => input.clone(),
    };
    let (rule, args) = match &answer {
        Answer::NoSolution { .. } => {
            let pair = match input {
                Expr::Rel(_, lhs, rhs) => vec![(**lhs).clone(), (**rhs).clone()],
                _ => vec![Expr::int(0), Expr::int(1)],
            };
            (RuleId::new("rel_linear_no_solution"), pair)
        }
        Answer::RootSet { roots, .. } if roots.len() == 1 => {
            (RuleId::new("linear_isolate"), vec![roots[0].expr.clone()])
        }
        _ => (RuleId::new("kernel_solve_linear_factors"), Vec::new()),
    };
    let step = Step {
        rule,
        before: input.clone(),
        after,
        kind: StepKind::Conclusion,
        obligation,
        confidence: Confidence::Proved,
        args,
        detail,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::LinearStandard,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    }
}
