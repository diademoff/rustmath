//! v4.3.0 fallback solver for homogeneous, rational, conjugate-surd, factorable, and grouped
//! multi-base exponential equations (independently verified by `verify::exp_eq_v43_verify`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, MethodId,
    Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::verify::verify;

use super::exp_eq_v43_helpers::{
    ExpSlot, PrimeVec, PvCtx, collect_shift_deltas, eval_pv_sign_at, parse_pv_frac, pv_frac_add,
    pv_nonzero_at, pv_poly_to_unipoly, solve_u_exact_rat, solve_u_with_log, surd_prime_vec,
    top_den_nonzero_log,
};
use super::exp_subst_common::{
    eval_const_rat, has_var_exp, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::poly_extract::rat_expr;

#[path = "exp_eq_v43_routes.rs"]
mod routes;
#[path = "exp_eq_v43_routes_ext.rs"]
mod routes_ext;

/// Attempts v4.3.0 exponential equation routes and returns an independently verified solution.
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
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var) || !has_var_exp(input, &var) {
        return Ok(None);
    }
    let mut guards = Vec::new();
    collect_guards(input, &var, &mut guards);
    let Some((raw, args)) = try_top_fraction(left, right, &var, &mut guards, opts)
        .or_else(|| try_abs_exp(left, right, &var, &mut guards, opts))
        .or_else(|| try_pv_subst(left, right, &var, &mut guards, opts))
        .or_else(|| routes::try_surd_base(left, right, &var, &mut guards, opts))
        .or_else(|| routes_ext::try_factorable(left, right, &var, &mut guards, opts))
        .or_else(|| routes_ext::try_two_base_grouped(left, right, &var))
    else {
        return Ok(None);
    };
    Ok(finalize(input, var, guards, raw, args))
}

fn collect_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    let mut push = |c: Constraint| {
        if !out.contains(&c) {
            out.push(c);
        }
    };
    match expr {
        Expr::Pow(b, e) => {
            if b.free_symbols().contains(var) {
                match eval_const_rat(e) {
                    Some(r) => {
                        if r.is_negative() || r.is_zero() {
                            push(Constraint::non_zero(b.as_ref().clone()));
                        }
                        if r.denom()
                            .checked_rem_euclid(&Int::from_i64(2))
                            .is_ok_and(|m| m.is_zero())
                        {
                            push(Constraint::non_negative(b.as_ref().clone()));
                        }
                    }
                    None => push(Constraint::positive(b.as_ref().clone())),
                }
            }
            collect_guards(b, var, out);
            collect_guards(e, var, out);
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            if a[0].free_symbols().contains(var) {
                push(Constraint::non_negative(a[0].clone()));
            }
            collect_guards(&a[0], var, out);
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let even = eval_const_rat(&a[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .is_none_or(|n| n < 2 || n % 2 == 0);
            if even && a[1].free_symbols().contains(var) {
                push(Constraint::non_negative(a[1].clone()));
            }
            collect_guards(&a[1], var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_guards(x, var, out))
        }
        Expr::Rel(_, a, b) => {
            collect_guards(a, var, out);
            collect_guards(b, var, out);
        }
        _ => {}
    }
}

fn dedup_valid_roots(domain: &Domain, input: &Expr, var: &SymbolId, raw: Vec<Expr>) -> Vec<Expr> {
    let mut kept: Vec<Expr> = Vec::new();
    for r in raw {
        let pt = QuadSurd::try_from_expr(&r).ok().flatten();
        if pt
            .as_ref()
            .is_some_and(|p| crate::verify::violated_constraint(domain, input, var, p).is_some())
        {
            continue;
        }
        let dup = kept.iter().any(|prev| {
            *prev == r
                || pt.as_ref().is_some_and(|a| {
                    QuadSurd::try_from_expr(prev).ok().flatten().as_ref() == Some(a)
                })
        });
        if !dup {
            kept.push(r);
        }
    }
    kept.sort();
    kept
}

fn finalize(
    input: &Expr,
    var: SymbolId,
    guards: Vec<Constraint>,
    raw: Vec<Expr>,
    args: Vec<Expr>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    let kept = dedup_valid_roots(&domain, input, &var, raw);
    let (obligation, answer) = if kept.is_empty() {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        )
    } else {
        let deg = u8::try_from(kept.len().clamp(1, 6)).unwrap_or(6);
        let roots = kept
            .into_iter()
            .map(|expr| Root {
                expr,
                multiplicity: 1,
            })
            .collect();
        (
            Obligation::RootIsolation { degree: deg },
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
        )
    };
    let step = Step::conclusion(
        RuleId::new("exp_quad_roots"),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        args,
    );
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::ExponentialEqStandard,
        steps: vec![step],
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
        target_vars: vec![var],
    };
    let rep = verify(&sol);
    rep.passed().then_some((sol, rep))
}

fn try_top_fraction(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    opts: &Opts,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let Expr::Mul(items) = (match (left, right) {
        (f, Expr::Int(v)) | (Expr::Int(v), f) if v.is_zero() => f,
        _ => return None,
    }) else {
        return None;
    };
    let (mut nums, mut dens) = (Vec::new(), Vec::new());
    for item in items {
        if let Expr::Pow(b, e) = item
            && eval_const_rat(e).is_some_and(|r| r.is_negative())
        {
            let g = Constraint::non_zero(b.as_ref().clone());
            if !guards.contains(&g) {
                guards.push(g);
            }
            dens.push(b.as_ref().clone());
        } else {
            nums.push(item.clone());
        }
    }
    if dens.is_empty() || nums.is_empty() {
        return None;
    }
    let num = if nums.len() == 1 {
        nums.remove(0)
    } else {
        Expr::mul(nums)
    };
    let (roots, args) = try_pv_subst(&num, &Expr::int(0), var, guards, opts)?;
    let out = roots.into_iter().try_fold(Vec::new(), |mut acc, r| {
        if QuadSurd::try_from_expr(&r).ok().flatten().is_some() {
            acc.push(r);
            return Some(acc);
        }
        let keep = dens
            .iter()
            .try_fold(true, |ok, d| Some(ok && top_den_nonzero_log(d, var, &r)?))?;
        if keep {
            acc.push(r);
        }
        Some(acc)
    })?;
    Some((out, args))
}

fn try_abs_exp(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    opts: &Opts,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let (inner, other) = match (left, right) {
        (Expr::Func(FuncKind::Abs, a), o) | (o, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => {
            (&a[0], o)
        }
        _ => return None,
    };
    let zero = Rat::zero();
    let mut ctx = PvCtx {
        var,
        delta: &zero,
        shared: None,
        guards: Vec::new(),
        den_polys: Vec::new(),
    };
    let (fa, fb) = (
        parse_pv_frac(inner, &mut ctx)?,
        parse_pv_frac(other, &mut ctx)?,
    );
    let slot = ctx.shared?;
    guards.extend(ctx.guards);
    let mut out = Vec::new();
    for sign in [-1i64, 1] {
        let diff = pv_frac_add(&fa, &fb, sign)?;
        if diff.0.is_empty() {
            return None;
        }
        let Some((poly, unit)) = pv_poly_to_unipoly(&diff.0) else {
            continue;
        };
        for t in super::ineq_roots::roots_of(&poly).ok()? {
            if t.sign_real().ok() != Some(Ordering::Greater)
                || eval_pv_sign_at(&fb.0, &unit, &t)? == Ordering::Less
            {
                continue;
            }
            if !ctx
                .den_polys
                .iter()
                .try_fold(true, |ok, d| Some(ok && pv_nonzero_at(d, &unit, &t)?))?
            {
                continue;
            }
            out.extend(solve_t_root(&slot, &unit, &t, &zero, var, opts)?);
        }
    }
    Some((out, vec![Expr::int(1), Expr::int(0)]))
}

pub(super) fn try_pv_subst(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    opts: &Opts,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let mut deltas = vec![Rat::zero()];
    collect_shift_deltas(left, var, &mut deltas);
    collect_shift_deltas(right, var, &mut deltas);
    deltas.into_iter().find_map(|d| {
        Some((
            try_pv_with_delta(left, right, var, &d, guards, opts)?,
            vec![Expr::int(1), rat_expr(&d)],
        ))
    })
}

fn try_pv_with_delta(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    delta: &Rat,
    guards: &mut Vec<Constraint>,
    opts: &Opts,
) -> Option<Vec<Expr>> {
    let mut ctx = PvCtx {
        var,
        delta,
        shared: None,
        guards: Vec::new(),
        den_polys: Vec::new(),
    };
    let (fl, fr) = (
        parse_pv_frac(left, &mut ctx)?,
        parse_pv_frac(right, &mut ctx)?,
    );
    let slot = ctx.shared?;
    let diff = pv_frac_add(&fl, &fr, -1)?;
    if diff.0.is_empty() {
        return None;
    }
    if diff.0.len() == 1 {
        return Some(Vec::new());
    }
    let Some((poly, unit)) = pv_poly_to_unipoly(&diff.0) else {
        return routes::monotone_pv_empty(&diff.0).then(Vec::new);
    };
    let mut out = Vec::new();
    for t in super::ineq_roots::roots_of(&poly).ok()? {
        if t.sign_real().ok() != Some(Ordering::Greater) {
            continue;
        }
        if !ctx
            .den_polys
            .iter()
            .try_fold(true, |ok, d| Some(ok && pv_nonzero_at(d, &unit, &t)?))?
        {
            continue;
        }
        out.extend(solve_t_root(&slot, &unit, &t, delta, var, opts)?);
    }
    guards.extend(ctx.guards);
    Some(out)
}

fn solve_t_root(
    slot: &ExpSlot,
    unit: &PrimeVec,
    t: &QuadSurd,
    delta: &Rat,
    var: &SymbolId,
    opts: &Opts,
) -> Option<Vec<Expr>> {
    if let Some(pv) = surd_prime_vec(t)
        && let Some(k) = vec_ratio(&pv, unit)
    {
        return solve_u_exact_rat(slot, &k.checked_add(delta).ok()?, var, opts);
    }
    let (base_rat, eff_t) = match vec_to_const_rat(unit) {
        Some(b) => (b, t.clone()),
        None => (
            vec_to_const_rat(&scale_vec(unit, &Rat::from_i64(2))?)?,
            t.checked_pow(2).ok()?,
        ),
    };
    solve_u_with_log(slot, &base_rat, &eff_t, delta, var)
}
