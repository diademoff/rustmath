//! Independent TCB verifier for v4.3.0 guarded trigonometric equations
//! (product-with-radical, radical, abs, rational, log, and exp).

#![forbid(unsafe_code)]

#[path = "trig_v43_guarded_verify_branch.rs"]
mod branch;
#[path = "trig_v43_guarded_verify_env.rs"]
mod env;
#[path = "trig_v43_guarded_verify_eval.rs"]
mod eval;
#[path = "trig_v43_guarded_verify_log.rs"]
mod log_exp;

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, MathConst,
    RelOp, Step, StepKind, SymbolId, VerifyFailure,
};
use crate::num::{Int, Rat};

use super::exp_subst_eval::rat_expr;
use super::log_eq_reduce_ext::gcd_i64;
use super::numeric_eval::rat_to_f64_opt;
use super::obligations::VerificationContext;

const MAX_RESIDUES: usize = 64;
const MAX_SPLIT: i64 = 24;

/// Verifies guarded periodic trig equations (`Obligation::TrigEquationProof`).
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_guarded(ctx, step, false)
}

/// Verifies empty-set guarded trig equations (`Obligation::NoSolutionProof`).
pub(super) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    matches!(
        verify_guarded(ctx, step, true),
        Some(Ok(Confidence::Proved))
    )
}

fn verify_guarded(
    ctx: &VerificationContext<'_>,
    step: &Step,
    expect_empty: bool,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
        || !super::chain_equiv::is_no_op(&step.before, ctx.original_problem)
    {
        return None;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    let syms = ctx.original_problem.free_symbols();
    let var = (syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()?;
    if ctx.target_var.is_some_and(|t| t != &var)
        || !has_var_trig(ctx.original_problem, &var)
        || !is_guarded_trig(ctx.original_problem, &var)
    {
        return None;
    }
    Some(verify_inner(ctx, step, (left, right), &var, expect_empty))
}

fn verify_inner(
    ctx: &VerificationContext<'_>,
    step: &Step,
    eq: (&Expr, &Expr),
    var: &SymbolId,
    expect_empty: bool,
) -> Result<Confidence, VerifyFailure> {
    if !super::domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || super::domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after)
            .is_err()
    {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let Some(t_pi) = branch::compute_period_pi(ctx.original_problem, var) else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    let Some((wit, kept_f, disc_f)) = decode_args(ctx, step, var, expect_empty) else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    let Some((m_pi, k_pts, d_pts)) = expand_all(&kept_f, &disc_f, &t_pi) else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    let mut req = BTreeSet::new();
    super::domain_check::collect_required(ctx.original_problem, BaseSet::Real, &mut req);
    let exact = check_pts(eq, var, (&k_pts, &d_pts), &req, ctx.active_domain)?;
    let Some(branches) = env::derive_env(ctx, eq.0, eq.1, wit.as_ref(), var, 0) else {
        return Err(VerifyFailure::NonZeroResidual);
    };
    let all_pts = merge_points(&k_pts, &d_pts, &m_pi);
    if !branches
        .iter()
        .all(|b| branch::branch_complete(b, var, &all_pts, &m_pi, ctx.active_domain))
    {
        return Err(VerifyFailure::NonZeroResidual);
    }
    if expect_empty && !exact {
        return Err(VerifyFailure::NoSolutionUnproved);
    }
    Ok(if exact {
        Confidence::Proved
    } else {
        Confidence::Numeric
    })
}

fn check_pts(
    eq: (&Expr, &Expr),
    var: &SymbolId,
    pts: (&[Expr], &[Expr]),
    req: &BTreeSet<Constraint>,
    dom: &Domain,
) -> Result<bool, VerifyFailure> {
    let mut exact = true;
    for pt in pts.0 {
        for g in req {
            let Some((true, gx)) = eval::eval_guard_at(g, var, pt) else {
                return Err(VerifyFailure::NonZeroResidual);
            };
            exact &= gx;
        }
        let Some((true, eqx)) = eval::eval_eq_at(eq.0, eq.1, var, pt, dom) else {
            return Err(VerifyFailure::NonZeroResidual);
        };
        exact &= eqx;
    }
    for pt in pts.1 {
        let rej = req
            .iter()
            .find_map(|g| match eval::eval_guard_at(g, var, pt) {
                Some((false, gx)) => Some(gx),
                _ => None,
            })
            .or_else(|| match eval::eval_eq_at(eq.0, eq.1, var, pt, dom) {
                Some((false, ex)) => Some(ex),
                _ => None,
            });
        let Some(ex) = rej else {
            return Err(VerifyFailure::ValidRootDiscarded(pt.clone()));
        };
        exact &= ex;
    }
    Ok(exact)
}

type DecodedArgs = (Option<Expr>, Vec<(Expr, Rat)>, Vec<(Expr, Rat)>);

fn decode_args(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    expect_empty: bool,
) -> Option<DecodedArgs> {
    let kept = if expect_empty {
        matches!(
            ctx.answer,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real
            })
        )
        .then(Vec::new)?
    } else {
        let Some(Answer::PeriodicSet {
            var: av,
            families,
            completeness: Completeness::Complete,
        }) = ctx.answer
        else {
            return None;
        };
        if av != var || families.is_empty() || families.len() > 32 {
            return None;
        }
        families
            .iter()
            .map(|f| {
                let p = (&f.param != var && f.base.free_symbols().is_empty())
                    .then(|| super::trig_equiv_angles::pi_multiple(&f.period))??;
                p.is_positive().then(|| (f.base.clone(), p))
            })
            .collect::<Option<Vec<_>>>()?
    };
    let (wit, tail) = match step.args.first() {
        Some(w @ Expr::Rel(RelOp::Eq, _, _)) => (Some(w.clone()), &step.args[1..]),
        _ => (None, step.args.as_slice()),
    };
    if !tail.len().is_multiple_of(2) || tail.len() > 64 {
        return None;
    }
    let disc = tail
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pr| {
            let p = pr[0]
                .free_symbols()
                .is_empty()
                .then(|| super::trig_equiv_angles::pi_multiple(&pr[1]))??;
            p.is_positive().then(|| (pr[0].clone(), p))
        })
        .collect::<Option<Vec<_>>>()?;
    Some((wit, kept, disc))
}

fn expand_all(
    kept: &[(Expr, Rat)],
    disc: &[(Expr, Rat)],
    t_pi: &Rat,
) -> Option<(Rat, Vec<Expr>, Vec<Expr>)> {
    let mut m_pi = t_pi.clone();
    for (_, p) in kept.iter().chain(disc.iter()) {
        m_pi = lcm_rat(&m_pi, p)?;
    }
    let expand = |fams: &[(Expr, Rat)]| -> Option<Vec<Expr>> {
        let mut pts = Vec::new();
        for (base, p_pi) in fams {
            let ratio = m_pi.checked_div(p_pi).ok()?;
            let n = ratio
                .is_integer()
                .then(|| ratio.numer().to_i64())
                .flatten()?;
            if !(1..=MAX_SPLIT).contains(&n) {
                return None;
            }
            for r in 0..n {
                let sh = p_pi.checked_mul(&Rat::from_i64(r)).ok()?;
                let pt = if let Some(b) = super::trig_equiv_angles::pi_multiple(base) {
                    pi_expr(&b.checked_add(&sh).ok()?)
                } else if sh.is_zero() {
                    base.clone()
                } else {
                    Expr::add(vec![base.clone(), pi_expr(&sh)])
                };
                if pts.len() >= MAX_RESIDUES {
                    return None;
                }
                pts.push(pt);
            }
        }
        Some(pts)
    };
    let (kp, dp) = (expand(kept)?, expand(disc)?);
    (kp.len() + dp.len() <= MAX_RESIDUES).then_some((m_pi, kp, dp))
}

fn merge_points(kept: &[Expr], disc: &[Expr], m_pi: &Rat) -> Vec<Expr> {
    let mv = rat_to_f64_opt(m_pi).unwrap_or(2.0) * core::f64::consts::PI;
    let mut out: Vec<(Expr, Option<f64>)> = Vec::new();
    for pt in kept.iter().chain(disc.iter()) {
        let nv = super::numeric_eval::numeric_value(pt).map(|v| {
            let r = v.rem_euclid(mv);
            if (r - mv).abs() < 1e-7 { 0.0 } else { r }
        });
        if !out
            .iter()
            .any(|(p, pv)| p == pt || nv.zip(*pv).is_some_and(|(a, b)| (a - b).abs() < 1e-6))
        {
            out.push((pt.clone(), nv));
        }
    }
    out.into_iter().map(|(e, _)| e).collect()
}

fn any_node(e: &Expr, p: &impl Fn(&Expr) -> bool) -> bool {
    p(e) || e.any_child(|c| any_node(c, p))
}

fn has_var_trig(e: &Expr, v: &SymbolId) -> bool {
    use FuncKind::{Cos, Cot, Csc, Sec, Sin, Tan};
    any_node(e, &|x| {
        matches!(x, Expr::Func(Sin | Cos | Tan | Cot | Sec | Csc, a)
            if a.len() == 1 && a[0].free_symbols().contains(v))
    })
}

fn has_var_kind(e: &Expr, v: &SymbolId, k: FuncKind) -> bool {
    any_node(e, &|x| {
        matches!(x, Expr::Func(fk, a)
            if *fk == k && a.len() == 1 && a[0].free_symbols().contains(v))
    })
}

fn contains_log(e: &Expr) -> bool {
    any_node(e, &|x| {
        matches!(
            x,
            Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _)
        )
    })
}

fn has_var_exp(e: &Expr, v: &SymbolId) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Pow(b, p) if b.free_symbols().is_empty() && p.free_symbols().contains(v)),
    )
}

fn has_var_neg_pow(e: &Expr, v: &SymbolId) -> bool {
    any_node(e, &|x| {
        matches!(x, Expr::Pow(b, p)
            if b.free_symbols().contains(v)
                && super::exact_eval::constant_rational(p)
                    .is_some_and(|r| r.is_integer() && r.is_negative()))
    })
}

fn is_zero_const(e: &Expr) -> bool {
    matches!(e, Expr::Int(v) if v.is_zero()) || matches!(e, Expr::Rat(r) if r.is_zero())
}

fn has_non_rat_guard(e: &Expr, v: &SymbolId) -> bool {
    has_var_kind(e, v, FuncKind::Sqrt)
        || has_var_kind(e, v, FuncKind::Abs)
        || contains_log(e)
        || has_var_exp(e, v)
        || matches!(e, Expr::Rel(RelOp::Eq, l, r) if (is_zero_const(r) || is_zero_const(l)) && {
            let mut fs = Vec::new();
            flatten_mul_refs(if is_zero_const(r) { l } else { r }, &mut fs);
            fs.iter().filter(|f| f.free_symbols().contains(v)).count() >= 2
        })
}

fn is_guarded_trig(e: &Expr, v: &SymbolId) -> bool {
    has_non_rat_guard(e, v) || has_var_neg_pow(e, v)
}

fn flatten_mul_refs<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul_refs(x, out)),
        o => out.push(o),
    }
}

fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::Const(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::Const(MathConst::Pi)])
    }
}

fn lcm_rat(a: &Rat, b: &Rat) -> Option<Rat> {
    let (n1, d1) = (a.numer().to_i64()?.abs(), a.denom().to_i64()?);
    let (n2, d2) = (b.numer().to_i64()?.abs(), b.denom().to_i64()?);
    if n1 == 0 || n2 == 0 {
        return None;
    }
    Rat::new(
        Int::from_i64((n1 / gcd_i64(n1, n2).max(1)).checked_mul(n2)?),
        Int::from_i64(gcd_i64(d1, d2).max(1)),
    )
    .ok()
}
