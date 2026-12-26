//! Independent TCB verifier for Family C2-vieta: quadratic Vieta parameter
//! systems (`[35]`, `[36]`, `[38]`, `[40]`, `[41]`, `[146]`, `[232]`, `[239]`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, Obligation, RelOp, Step, StepKind,
    SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;

use super::common::{
    v_const_rat, v_diff, v_func_args, v_intervals_equal, v_poly_c1, v_poly_c2, v_quad_roots_rat,
    v_rat_expr, v_tuple_satisfies, v_tuples_match,
};

/// Verifies Vieta interval conclusions inside `check_interval`.
pub(super) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || !matches!(
            step.obligation,
            Obligation::IntervalSignProof | Obligation::NoSolutionProof
        )
        || step.kind != StepKind::Conclusion
        || step.before != step.after
    {
        return None;
    }
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    let (param, expected_ivs) = super::vieta_cond_v::compute_vieta_ineq_expected(items)?;
    if ctx.target_vars != core::slice::from_ref(&param)
        || step.before != *ctx.original_problem
        || !step.args.is_empty()
        || step.detail.is_some()
        || !step.substeps.is_empty()
    {
        return Some(Err(VerifyFailure::InvalidConclusion));
    }
    let ok = match (&step.obligation, ctx.answer, step.rule.as_str()) {
        (
            Obligation::IntervalSignProof,
            Some(Answer::IntervalSet { var, intervals }),
            "ineq_system_intersect",
        ) => {
            var == &param && !expected_ivs.is_empty() && v_intervals_equal(intervals, &expected_ivs)
        }
        (
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            "ineq_system_empty",
        ) => expected_ivs.is_empty(),
        _ => false,
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

/// Verifies Vieta root-set conclusions (`[38]`, `[232]`) inside `check_roots`.
pub(super) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != *ctx.original_problem
    {
        return false;
    }
    let Expr::System(items) = ctx.original_problem else {
        return false;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if step.rule.as_str() != "sys_v43_side_ineq"
        || step.after != step.before
        || !step.args.is_empty()
        || step.detail.is_some()
        || !step.substeps.is_empty()
        || !matches!(step.obligation, Obligation::RootIsolation { degree }
            if usize::from(degree) == roots.len())
        || roots.is_empty()
        || roots.iter().any(|r| r.multiplicity != 1)
    {
        return false;
    }
    let Some((param, expected)) = super::vieta_cond_v::compute_vieta_eq_roots(items) else {
        return false;
    };
    ctx.target_vars == [param] && super::common::v_rootset_matches(roots, &expected)
}

/// Verifies explicit Vieta tuple system (`[239]`) inside `check_system`.
pub(super) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real || step.kind != StepKind::Conclusion {
        return None;
    }
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    let (x1, x2) = (SymbolId::new("x_1"), SymbolId::new("x_2"));
    let (param, sp, pp, k) = parse_explicit_vieta_v(items, &x1, &x2)?;
    let vars = vec![param.clone(), x1.clone(), x2.clone()];
    let Some(expected) = compute_explicit_vieta_tuples(items, &param, &x1, &x2, &sp, &pp, &k)
    else {
        return Some(Err(VerifyFailure::NonlinearTupleMismatch));
    };
    let ok = match ctx.answer {
        Some(Answer::SolutionTuples {
            vars: av,
            tuples,
            completeness: Completeness::Complete,
        }) => av == &vars && v_tuples_match(&vars, tuples, &expected),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        _ => false,
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    })
}

fn parse_explicit_vieta_v(
    items: &[Expr],
    x1: &SymbolId,
    x2: &SymbolId,
) -> Option<(SymbolId, UniPoly, UniPoly, Rat)> {
    if items.len() != 3 {
        return None;
    }
    let mut syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    if !syms.remove(x1) || !syms.remove(x2) || syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (mut sp, mut pp, mut kv) = (None, None, None);
    for it in items {
        if let Some(k) = match_abs_diff_v(it, x1, x2) {
            kv = Some(k);
        } else if let Some(s) = match_lin_sum_v(it, x1, x2, &param) {
            sp = Some(s);
        } else {
            pp = Some(match_prod_v(it, x1, x2, &param)?);
        }
    }
    Some((param, sp?, pp?, kv?))
}

fn compute_explicit_vieta_tuples(
    items: &[Expr],
    param: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    sp: &UniPoly,
    pp: &UniPoly,
    k: &Rat,
) -> Option<Vec<super::common::VTuple>> {
    if k.is_negative() {
        return Some(Vec::new());
    }
    let k2 = k.checked_mul(k).ok()?;
    let diff_sq = sp
        .checked_mul(sp)
        .ok()?
        .checked_sub(&pp.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?
        .checked_sub(&UniPoly::constant(k2))
        .ok()?;
    if diff_sq.degree().is_none_or(|d| d > 2) {
        return None;
    }
    let a = if diff_sq.degree() == Some(2) {
        diff_sq.coeff(2)
    } else {
        Rat::zero()
    };
    let mut expected = Vec::new();
    for ar in v_quad_roots_rat(&a, &diff_sq.coeff(1), &diff_sq.coeff(0))? {
        let a_rat = v_const_rat(&ar)?;
        let (sv, pv) = (sp.eval_rat(&a_rat).ok()?, pp.eval_rat(&a_rat).ok()?);
        let x_rts = v_quad_roots_rat(&Rat::one(), &sv.neg_val(), &pv)?;
        for r1 in &x_rts {
            for r2 in &x_rts {
                let t = std::collections::BTreeMap::from([
                    (param.clone(), v_rat_expr(&a_rat)),
                    (x1.clone(), r1.clone()),
                    (x2.clone(), r2.clone()),
                ]);
                if v_tuple_satisfies(items, &t) {
                    expected.push(t);
                }
            }
        }
    }
    Some(expected)
}

fn match_abs_diff_v(rel: &Expr, x1: &SymbolId, x2: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let (ae, c) = match (l.as_ref(), r.as_ref()) {
        (Expr::Func(FuncKind::Abs, a), rhs) if a.len() == 1 => (&a[0], v_const_rat(rhs)?),
        (lhs, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => (&a[0], v_const_rat(lhs)?),
        _ => return None,
    };
    let mp = MultiPoly::from_expr(ae).ok()??;
    let d1 = MultiPoly::var(x1.clone())
        .checked_sub(&MultiPoly::var(x2.clone()))
        .ok()?;
    let d2 = MultiPoly::var(x2.clone())
        .checked_sub(&MultiPoly::var(x1.clone()))
        .ok()?;
    (mp == d1 || mp == d2).then_some(c)
}

fn match_lin_sum_v(rel: &Expr, x1: &SymbolId, x2: &SymbolId, p: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
    let (c1, c2) = (v_poly_c1(&mp, x1, 1), v_poly_c1(&mp, x2, 1));
    if c1.is_zero() || c1 != c2 {
        return None;
    }
    let rem = mp
        .checked_sub(&MultiPoly::var(x1.clone()).checked_scale(&c1).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::var(x2.clone()).checked_scale(&c2).ok()?)
        .ok()?;
    UniPoly::from_expr(&rem.to_expr(), p)
        .ok()??
        .checked_scale(&c1.neg_val().checked_recip().ok()?)
        .ok()
}

fn match_prod_v(rel: &Expr, x1: &SymbolId, x2: &SymbolId, p: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&v_diff(l, r)).ok()??;
    let c = v_poly_c2(&mp, x1, x2);
    if c.is_zero() {
        return None;
    }
    let term = MultiPoly::var(x1.clone())
        .checked_mul(&MultiPoly::var(x2.clone()))
        .ok()?
        .checked_scale(&c)
        .ok()?;
    UniPoly::from_expr(&mp.checked_sub(&term).ok()?.to_expr(), p)
        .ok()??
        .checked_scale(&c.neg_val().checked_recip().ok()?)
        .ok()
}

type VietaParsed<'a> = (SymbolId, UniPoly, UniPoly, UniPoly, Vec<&'a Expr>);

pub(super) fn parse_vieta_sys_v(items: &[Expr]) -> Option<VietaParsed<'_>> {
    let (x, x1, x2) = (
        SymbolId::new("x"),
        SymbolId::new("x_1"),
        SymbolId::new("x_2"),
    );
    let mut syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    if !syms.remove(&x) || !syms.remove(&x1) || !syms.remove(&x2) || syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (mut quad, mut conds) = (None, Vec::new());
    for it in items {
        if let Some([Expr::Symbol(s), se]) = v_func_args(it, "set_in", 2)
            && (s == &x1 || s == &x2)
            && v_func_args(se, "set_R", 1).is_some()
        {
            continue;
        }
        if quad.is_none()
            && let Some(q) = extract_param_quad_v(it, &x, &x1, &x2, &param)
        {
            quad = Some(q);
            continue;
        }
        conds.push(it);
    }
    let (pa, pb, pc) = quad?;
    (!conds.is_empty()).then_some((param, pa, pb, pc, conds))
}

fn extract_param_quad_v(
    eq: &Expr,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let poly_side = if v_const_rat(r) == Some(Rat::zero()) {
        l.as_ref()
    } else if v_const_rat(l) == Some(Rat::zero()) {
        r.as_ref()
    } else if is_factored_rhs_v(r, x, x1, x2, l) {
        l.as_ref()
    } else if is_factored_rhs_v(l, x, x1, x2, r) {
        r.as_ref()
    } else {
        return None;
    };
    let syms = poly_side.free_symbols();
    if !syms.contains(x) || syms.contains(x1) || syms.contains(x2) {
        return None;
    }
    let mp = MultiPoly::from_expr(poly_side).ok()??;
    if mp.degree_in(x) != 2 {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let get = |d: u32| -> Option<UniPoly> {
        let e = cs
            .get(&d)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        UniPoly::from_expr(&e, param).ok()?
    };
    let (a, b, c) = (get(2)?, get(1)?, get(0)?);
    (!a.is_zero()).then_some((a, b, c))
}

fn is_factored_rhs_v(rhs: &Expr, x: &SymbolId, x1: &SymbolId, x2: &SymbolId, lhs: &Expr) -> bool {
    let (Ok(Some(rmp)), Ok(Some(lmp))) = (MultiPoly::from_expr(rhs), MultiPoly::from_expr(lhs))
    else {
        return false;
    };
    if lmp.degree_in(x) != 2 {
        return false;
    }
    let lead = lmp
        .coeffs_in(x)
        .get(&2)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let Ok(f1) = MultiPoly::var(x.clone()).checked_sub(&MultiPoly::var(x1.clone())) else {
        return false;
    };
    let Ok(f2) = MultiPoly::var(x.clone()).checked_sub(&MultiPoly::var(x2.clone())) else {
        return false;
    };
    lead.checked_mul(&f1)
        .and_then(|v| v.checked_mul(&f2))
        .is_ok_and(|e| e == rmp)
}
