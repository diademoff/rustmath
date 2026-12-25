//! Exact algebraic system routes for v4.3.0 school & competition algebra:
//! 1. Geometric-means chained equalities (`x_1/a = x_2/x_1 = ... = b/x_k`).
//! 2. Reciprocal linear systems (`sum c_{i,j}/x_j = d_i`, 2x2 and 3x3 numeric/parametric).
//! 3. Geometric-progression monomial systems (`a * r^p = c_1, a * r^q = c_2`).
//!
//! Every route is verified independently by `verify::alg_systems_v43_verify`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, MethodId, Obligation,
    Opts, RelOp, Report, RuleId, Solution, Step, StepKind, SymbolId, Unsupported, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::MultiPoly;
use crate::verify::verify;

use super::alg_systems_v43_recip;
use super::eval_point::exact_rat_nth_root;
use super::poly_extract::rat_expr;

/// True when `input` is a reciprocal 2x2/3x3 system or a geometric-progression
/// monomial 2x2 system (`a * r^p = c_1, a * r^q = c_2`).
pub(crate) fn is_v43_system(input: &Expr, opts: &Opts) -> bool {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
    {
        return false;
    }
    let Expr::System(eqs) = input else {
        return false;
    };
    if !(2..=3).contains(&eqs.len()) || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return false;
    }
    alg_systems_v43_recip::has_reciprocal_plan(eqs)
        || alg_systems_v43_recip::has_vieta_sym_2x2(eqs)
        || extract_gp_pair(eqs).is_some()
}

/// Solves a reciprocal linear system or geometric-progression monomial pair.
pub(crate) fn solve_v43_system(
    input: &Expr,
    _opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let Expr::System(eqs) = input else {
        return Err(Unsupported::OutOfScope("invalid_v43_system"));
    };
    let solution = if let Some(sol) = alg_systems_v43_recip::try_solve_reciprocal(input, eqs)? {
        sol
    } else if let Some(sol) = alg_systems_v43_recip::try_solve_vieta_sym_2x2(input, eqs)? {
        sol
    } else if let Some(sol) = try_solve_gp_pair(input, eqs)? {
        sol
    } else {
        return Err(Unsupported::OutOfScope("not_v43_system"));
    };
    verify_or_err(solution)
}

/// Solves geometric-means `chain_eq(x_1/a, x_2/x_1, ..., b/x_k)`.
pub(crate) fn try_solve_geom_chain(
    input: &Expr,
    args: &[Expr],
) -> Result<Option<Solution>, Unsupported> {
    if !(3..=11).contains(&args.len()) {
        return Ok(None);
    }
    let Some((vars, start_val, end_val)) = parse_geom_chain(args) else {
        return Ok(None);
    };
    let n = u32::try_from(args.len()).unwrap_or(0);
    if start_val.is_zero() || end_val.is_zero() {
        return Ok(None);
    }
    let ratio_pow = end_val
        .checked_div(&start_val)
        .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
    let Some(ratios) = real_nth_roots(&ratio_pow, n) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    for v in &vars {
        domain.insert(Constraint::non_zero(Expr::Symbol(v.clone())));
    }
    let answer = build_geom_chain_answer(&vars, &start_val, &ratios)?;
    let detail = build_geom_chain_detail(n, &start_val, &end_val, &ratios);
    Ok(Some(wrap_tuple_solution(
        input, vars, answer, domain, detail,
    )))
}

fn real_nth_roots(val: &Rat, n: u32) -> Option<Vec<Rat>> {
    if let Some(r) = exact_rat_nth_root(val, n) {
        if r.is_zero() {
            return None;
        }
        if n.is_multiple_of(2) {
            let neg = r.clone().neg_val();
            return Some(if neg < r { vec![neg, r] } else { vec![r, neg] });
        }
        return Some(vec![r]);
    }
    if n.is_multiple_of(2) && val.is_negative() {
        return Some(Vec::new());
    }
    None
}

fn build_geom_chain_answer(
    vars: &[SymbolId],
    start_val: &Rat,
    ratios: &[Rat],
) -> Result<Answer, Unsupported> {
    if ratios.is_empty() {
        return Ok(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    let mut tuples = Vec::with_capacity(ratios.len());
    for r in ratios {
        let mut cur = start_val.clone();
        let mut tuple = BTreeMap::new();
        for v in vars {
            cur = cur
                .checked_mul(r)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            tuple.insert(v.clone(), rat_expr(&cur));
        }
        tuples.push(tuple);
    }
    Ok(Answer::SolutionTuples {
        vars: vars.to_vec(),
        tuples,
        completeness: Completeness::Complete,
    })
}

fn parse_geom_chain(args: &[Expr]) -> Option<(Vec<SymbolId>, Rat, Rat)> {
    let k = args.len() - 1;
    let (v1, a_inv) = parse_var_times_rat(&args[0])?;
    if a_inv.is_zero() {
        return None;
    }
    let a = Rat::one().checked_div(&a_inv).ok()?;
    let mut vars = vec![v1];
    for item in &args[1..k] {
        let (num_v, den_v) = parse_var_ratio(item)?;
        if &den_v != vars.last()? || vars.contains(&num_v) {
            return None;
        }
        vars.push(num_v);
    }
    let (last_v, b) = parse_rat_over_var(&args[k])?;
    (&last_v == vars.last()?).then_some((vars, a, b))
}

fn parse_var_times_rat(expr: &Expr) -> Option<(SymbolId, Rat)> {
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let v = syms.into_iter().next()?;
    let (num, den) = crate::poly::rational::extract_multivar_rational(expr).ok()??;
    let d_const = den.as_constant()?;
    if d_const.is_zero() || num.terms().len() != 1 {
        return None;
    }
    let (mono, c) = num.terms().iter().next()?;
    (mono.len() == 1 && mono.get(&v) == Some(&1))
        .then(|| c.checked_div(d_const).ok())
        .flatten()
        .map(|r| (v, r))
}

fn parse_var_ratio(expr: &Expr) -> Option<(SymbolId, SymbolId)> {
    let (num, den) = crate::poly::rational::extract_multivar_rational(expr).ok()??;
    if num.terms().len() != 1 || den.terms().len() != 1 {
        return None;
    }
    let ((nm, nc), (dm, dc)) = (num.terms().iter().next()?, den.terms().iter().next()?);
    if *nc != *dc || nm.len() != 1 || dm.len() != 1 {
        return None;
    }
    let ((nv, &ne), (dv, &de)) = (nm.iter().next()?, dm.iter().next()?);
    (ne == 1 && de == 1 && nv != dv).then(|| (nv.clone(), dv.clone()))
}

fn parse_rat_over_var(expr: &Expr) -> Option<(SymbolId, Rat)> {
    let (num, den) = crate::poly::rational::extract_multivar_rational(expr).ok()??;
    let n_const = num.as_constant()?;
    if den.terms().len() != 1 {
        return None;
    }
    let (dm, dc) = den.terms().iter().next()?;
    if dm.len() != 1 || dc.is_zero() {
        return None;
    }
    let (v, &e) = dm.iter().next()?;
    (e == 1)
        .then(|| n_const.checked_div(dc).ok())
        .flatten()
        .map(|r| (v.clone(), r))
}

struct GpPair {
    base_var: SymbolId,
    ratio_var: SymbolId,
    p1: u32,
    c1: Rat,
    p2: u32,
    c2: Rat,
}

fn extract_gp_pair(eqs: &[Expr]) -> Option<GpPair> {
    if eqs.len() != 2 {
        return None;
    }
    let syms: Vec<SymbolId> = eqs
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if syms.len() != 2 {
        return None;
    }
    for (bv, rv) in [(&syms[0], &syms[1]), (&syms[1], &syms[0])] {
        if let (Some((p1, c1)), Some((p2, c2))) =
            (parse_gp_eq(&eqs[0], bv, rv), parse_gp_eq(&eqs[1], bv, rv))
            && p1 != p2
        {
            return Some(GpPair {
                base_var: bv.clone(),
                ratio_var: rv.clone(),
                p1,
                c1,
                p2,
                c2,
            });
        }
    }
    None
}

fn parse_gp_eq(eq: &Expr, bv: &SymbolId, rv: &SymbolId) -> Option<(u32, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let lc = crate::canon::canon(l).ok()?;
    let rc = crate::canon::canon(r).ok()?;
    for (lhs, rhs) in [(&lc, &rc), (&rc, &lc)] {
        let Some(c) = crate::canon::eval::as_rat(rhs) else {
            continue;
        };
        let poly = MultiPoly::from_expr(lhs).ok()??;
        if poly.terms().len() != 1 {
            continue;
        }
        let (mono, k) = poly.terms().iter().next()?;
        if k.is_zero() || mono.get(bv) != Some(&1) {
            continue;
        }
        let p = mono.get(rv).copied().unwrap_or(0);
        if mono.keys().all(|s| s == bv || s == rv) && p >= 1 {
            return Some((p, c.checked_div(k).ok()?));
        }
    }
    None
}

fn try_solve_gp_pair(input: &Expr, eqs: &[Expr]) -> Result<Option<Solution>, Unsupported> {
    let Some(gp) = extract_gp_pair(eqs) else {
        return Ok(None);
    };
    if gp.c1.is_zero() || gp.c2.is_zero() {
        return Ok(None);
    }
    let (diff_p, ratio_pow) = if gp.p2 > gp.p1 {
        (
            gp.p2 - gp.p1,
            gp.c2
                .checked_div(&gp.c1)
                .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?,
        )
    } else {
        (
            gp.p1 - gp.p2,
            gp.c1
                .checked_div(&gp.c2)
                .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?,
        )
    };
    let Some(rs) = real_nth_roots(&ratio_pow, diff_p) else {
        return Ok(None);
    };
    let mut vars = vec![gp.base_var.clone(), gp.ratio_var.clone()];
    vars.sort();
    let answer = if rs.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        let mut tuples = Vec::with_capacity(rs.len());
        for r in &rs {
            let r_p1 = r
                .checked_pow(i32::try_from(gp.p1).unwrap_or(1))
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            let a = gp
                .c1
                .checked_div(&r_p1)
                .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
            let mut tuple = BTreeMap::new();
            tuple.insert(gp.base_var.clone(), rat_expr(&a));
            tuple.insert(gp.ratio_var.clone(), rat_expr(r));
            tuples.push(tuple);
        }
        Answer::SolutionTuples {
            vars: vars.clone(),
            tuples,
            completeness: Completeness::Complete,
        }
    };
    let detail = build_gp_detail(diff_p, &ratio_pow, &rs);
    Ok(Some(wrap_tuple_solution(
        input,
        vars,
        answer,
        Domain::real(),
        detail,
    )))
}

fn build_geom_chain_detail(
    n: u32,
    start_val: &Rat,
    end_val: &Rat,
    ratios: &[Rat],
) -> Option<crate::ast::StepDetail> {
    let r = ratios.first()?;
    let lhs = Expr::pow(rat_expr(r), Expr::int(i64::from(n)));
    let rhs = end_val.checked_div(start_val).ok()?;
    Some(crate::ast::StepDetail::Calculations(vec![
        crate::ast::CalcLine {
            kind: crate::ast::CalcKind::ExprChain,
            lhs: Some(lhs),
            var: None,
            formula: None,
            chain: vec![rat_expr(&rhs)],
            confidence: Confidence::Proved,
        },
    ]))
}

fn build_gp_detail(diff_p: u32, ratio_pow: &Rat, rs: &[Rat]) -> Option<crate::ast::StepDetail> {
    let r = rs.first()?;
    let lhs = Expr::pow(rat_expr(r), Expr::int(i64::from(diff_p)));
    Some(crate::ast::StepDetail::Calculations(vec![
        crate::ast::CalcLine {
            kind: crate::ast::CalcKind::ExprChain,
            lhs: Some(lhs),
            var: None,
            formula: None,
            chain: vec![rat_expr(ratio_pow)],
            confidence: Confidence::Proved,
        },
    ]))
}

pub(super) fn wrap_tuple_solution(
    input: &Expr,
    vars: Vec<SymbolId>,
    answer: Answer,
    domain: Domain,
    detail: Option<crate::ast::StepDetail>,
) -> Solution {
    let (rule, after) = match &answer {
        Answer::NoSolution { .. } => (RuleId::new("sys_nonlinear_no_solution"), input.clone()),
        _ => (
            RuleId::new("sys_nonlinear_subst"),
            format_tuples_after(&answer),
        ),
    };
    let step = Step {
        rule,
        before: input.clone(),
        after,
        kind: StepKind::Conclusion,
        obligation: Obligation::NonlinearSystemProof,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vars,
        steps: vec![step],
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    }
}

fn format_tuples_after(answer: &Answer) -> Expr {
    match answer {
        Answer::SolutionTuples { tuples, .. } if !tuples.is_empty() => {
            let eqs = tuples[0]
                .iter()
                .map(|(v, val)| Expr::rel(RelOp::Eq, Expr::Symbol(v.clone()), val.clone()))
                .collect();
            Expr::system(eqs)
        }
        _ => Expr::int(0),
    }
}

fn verify_or_err(solution: Solution) -> Result<(Solution, Report), Unsupported> {
    let report = verify(&solution);
    if !report.passed() {
        let failure = report
            .step_reports
            .iter()
            .find_map(|sr| sr.failure.clone())
            .or_else(|| report.cross_step_failures.first().cloned())
            .unwrap_or(VerifyFailure::NonlinearTupleMismatch);
        return Err(Unsupported::VerificationFailed {
            rule: RuleId::new("sys_nonlinear_subst"),
            failure,
        });
    }
    Ok((solution, report))
}
