//! Independent TCB verifier for 1-variable interval/side-guarded trig systems
//! and trig `set_builder` value projections (zero solver/canonicalizer imports).

#![forbid(unsafe_code)]

#[path = "trig_v43_interval_bounds.rs"]
mod bounds;
#[path = "trig_v43_interval_eval.rs"]
mod eval_helpers;

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Endpoint, Expr, Obligation, PeriodicFamily, Step,
    StepDetail, StepKind, SubProof, SubProofRole, SymbolId, VerifyFailure,
};

use super::obligations::VerificationContext;
use super::{domain_check, domain_check_const};

pub(crate) use bounds::{
    BoundVal, Bounds, RawIv, bounds_contradictory, clamp_pair, expand_fams, extract_bound,
    k_range_exact, parse_fams, point_in_bounds,
};
pub(crate) use eval_helpers::{
    all_rels_hold, as_pi_linear, cmp_const_real, congruent_mod, const_eq, fold_periods, pi_mul,
    shift_raw, simplify_const, trig_period_pi,
};

use bounds::intervals_equal;
use eval_helpers::{eq_holds, push_unique};

/// Verifies interval-bounded, side-guarded, and `set_builder` trig conclusions.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let StepDetail::SubProof(sub) = step.detail.as_ref()? else {
        return None;
    };
    let ob_ok = matches!(
        &step.obligation,
        Obligation::TrigEquationProof | Obligation::IntervalSignProof | Obligation::NoSolutionProof
    ) || matches!(
        &step.obligation,
        Obligation::DomainFilter { discarded } if discarded.is_empty()
    );
    let is_sys = matches!(ctx.original_problem, Expr::System(xs) if xs.len() >= 2);
    let is_sb = matches!(
        ctx.original_problem,
        Expr::FuncCall { name, order: 0, args }
            if name.as_str() == "set_builder" && args.len() == 2
    );
    if !ob_ok || sub.role != SubProofRole::SystemEliminated || (!is_sys && !is_sb) {
        return None;
    }
    let err = match step.obligation {
        Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
        Obligation::IntervalSignProof => VerifyFailure::IntervalSignMismatch,
        _ => VerifyFailure::NonZeroResidual,
    };
    let hdr = ctx.active_domain.base_set == BaseSet::Real
        && step.kind == StepKind::Conclusion
        && step.before == step.after
        && sub.target_vars.len() == 1
        && ctx.target_var == sub.target_vars.first()
        && domain_check::intrinsic_only(&sub.domain, &sub.problem);
    if !hdr {
        return Some(Err(err));
    }
    let var = &sub.target_vars[0];
    let res = match ctx.original_problem {
        Expr::FuncCall { args, .. } => verify_set_builder(ctx, sub, var, &args[0], &args[1]),
        Expr::System(items) => verify_system(ctx, sub, var, items),
        _ => None,
    };
    Some(res.ok_or(err))
}

fn verify_system(
    ctx: &VerificationContext<'_>,
    sub: &SubProof,
    var: &SymbolId,
    items: &[Expr],
) -> Option<Confidence> {
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    let ok = items.iter().all(|e| matches!(e, Expr::Rel(..)))
        && syms.len() == 1
        && syms.first() == Some(var);
    let pos = ok.then(|| items.iter().position(|it| it == &sub.problem))??;
    let (mut bnd, mut others) = ((None, None), Vec::new());
    for (idx, item) in items.iter().enumerate() {
        if idx != pos && !extract_bound(item, var, &mut bnd) {
            others.push(item);
        }
    }
    check_sub_answer(sub, &bnd, &others, var, ctx.answer?)
}

fn check_sub_answer(
    sub: &SubProof,
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
    ans: &Answer,
) -> Option<Confidence> {
    let has_box = bnd.0.is_some() && bnd.1.is_some();
    let no_box = bnd.0.is_none() && bnd.1.is_none();
    match &sub.answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => matches!(
            ans,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        )
        .then_some(sub.confidence),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => {
            let exp = filter_pts(roots.iter().map(|r| r.expr.clone()), bnd, others, var)?;
            match_roots(
                &exp,
                Some(&sub.problem),
                bnd,
                others,
                var,
                ans,
                sub.confidence,
            )
        }
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } if has_box => {
            let exp = collect_box_roots(families, bnd, others, var)?;
            match_roots(
                &exp,
                Some(&sub.problem),
                bnd,
                others,
                var,
                ans,
                sub.confidence,
            )
        }
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } if no_box && !others.is_empty() => {
            verify_periodic_guards(&sub.problem, families, others, var, ans, sub.confidence)
        }
        Answer::PeriodicIntervalSet { .. } | Answer::IntervalSet { .. }
            if has_box && others.is_empty() =>
        {
            verify_intervals(&sub.answer, bnd, var, ans, sub.confidence)
        }
        _ => None,
    }
}

fn collect_box_roots(
    fams: &[PeriodicFamily],
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if bounds_contradictory(bnd)? {
        return Some(Vec::new());
    }
    let (lo, hi) = (bnd.0.as_ref()?, bnd.1.as_ref()?);
    let mut raw = Vec::new();
    for f in fams {
        let ok = f.base.free_symbols().is_empty() && f.period.free_symbols().is_empty();
        let (k0, k1) =
            ok.then(|| k_range_exact((&f.base, true), (&f.base, true), &f.period, lo, hi))??;
        raw.extend((k0..=k1).map(|k| shift_raw(&f.base, &f.period, k)));
    }
    filter_pts(raw.into_iter(), bnd, others, var)
}

fn filter_pts(
    pts: impl Iterator<Item = Expr>,
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for pt in pts {
        if point_in_bounds(&pt, bnd)? && all_rels_hold(others, var, &pt)? {
            push_unique(&mut out, pt);
        }
    }
    Some(out)
}

fn match_roots(
    expected: &[Expr],
    eq: Option<&Expr>,
    bnd: &Bounds,
    others: &[&Expr],
    var: &SymbolId,
    ans: &Answer,
    base_conf: Confidence,
) -> Option<Confidence> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => expected.is_empty().then_some(base_conf),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if !roots.is_empty() && roots.len() == expected.len() => {
            let mut exact = base_conf == Confidence::Proved;
            for (i, r) in roots.iter().enumerate() {
                let ok = r.multiplicity == 1
                    && r.expr.free_symbols().is_empty()
                    && !roots[i + 1..].iter().any(|o| const_eq(&r.expr, &o.expr))
                    && expected.iter().any(|e| const_eq(&r.expr, e))
                    && point_in_bounds(&r.expr, bnd)?
                    && all_rels_hold(others, var, &r.expr)?
                    && eq.is_none_or(|e| eq_holds(e, var, &r.expr, &mut exact));
                ok.then_some(())?;
            }
            expected
                .iter()
                .all(|e| roots.iter().any(|r| const_eq(&r.expr, e)))
                .then_some(if exact {
                    Confidence::Proved
                } else {
                    Confidence::Numeric
                })
        }
        _ => None,
    }
}

fn verify_periodic_guards(
    eq: &Expr,
    fams: &[PeriodicFamily],
    others: &[&Expr],
    var: &SymbolId,
    ans: &Answer,
    base_conf: Confidence,
) -> Option<Confidence> {
    let mut lcm = fold_periods(others.iter().copied(), var)?;
    let src = parse_fams(fams, var, false, &mut lcm)?;
    let claimed_fams = match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => &[],
        Answer::PeriodicSet {
            var: av,
            families,
            completeness: Completeness::Complete,
        } if av == var && !families.is_empty() => families.as_slice(),
        _ => return None,
    };
    let clm = parse_fams(claimed_fams, var, true, &mut lcm)?;
    let mut exp = Vec::new();
    for pt in expand_fams(&src, &lcm, false)? {
        if all_rels_hold(others, var, &pt)? {
            exp.push(pt);
        }
    }
    if claimed_fams.is_empty() {
        return exp.is_empty().then_some(base_conf);
    }
    let cp = expand_fams(&clm, &lcm, true)?;
    let bij = exp.len() == cp.len()
        && cp
            .iter()
            .all(|c| exp.iter().any(|e| congruent_mod(c, e, &lcm)))
        && exp
            .iter()
            .all(|e| cp.iter().any(|c| congruent_mod(c, e, &lcm)));
    bij.then_some(())?;
    let mut exact = base_conf == Confidence::Proved;
    for f in claimed_fams {
        for k in [0, 1] {
            let pt = shift_raw(&f.base, &f.period, k);
            (all_rels_hold(others, var, &pt)? && eq_holds(eq, var, &pt, &mut exact))
                .then_some(())?;
        }
    }
    Some(if exact {
        Confidence::Proved
    } else {
        Confidence::Numeric
    })
}

fn verify_set_builder(
    ctx: &VerificationContext<'_>,
    sub: &SubProof,
    var: &SymbolId,
    target: &Expr,
    cond: &Expr,
) -> Option<Confidence> {
    let syms = target.free_symbols();
    let ok = sub.problem == *cond
        && !syms.is_empty()
        && syms.iter().all(|s| s == var)
        && !matches!(
            target,
            Expr::FuncCall { .. } | Expr::Rel(..) | Expr::System(_)
        );
    ok.then_some(())?;
    let pts = match &sub.answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Vec::new(),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots.iter().map(|r| r.expr.clone()).collect(),
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } => {
            let mut lcm = trig_period_pi(target, var)?;
            let src = parse_fams(families, var, false, &mut lcm)?;
            expand_fams(&src, &lcm, false)?
        }
        _ => return None,
    };
    let mut expected = Vec::new();
    for pt in pts {
        let val = simplify_const(&domain_check::substitute_expr(target, var, &pt), 0);
        let valid = val.free_symbols().is_empty()
            && domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real).is_ok();
        valid.then_some(())?;
        push_unique(&mut expected, val);
    }
    match_roots(
        &expected,
        None,
        &(None, None),
        &[],
        var,
        ctx.answer?,
        sub.confidence,
    )
}

fn verify_intervals(
    sub: &Answer,
    bnd: &Bounds,
    var: &SymbolId,
    ans: &Answer,
    conf: Confidence,
) -> Option<Confidence> {
    let (lo, hi) = (bnd.0.as_ref()?, bnd.1.as_ref()?);
    let mut raw: Vec<RawIv> = Vec::new();
    if !bounds_contradictory(bnd)? {
        collect_clamped_intervals(sub, lo, hi, &mut raw)?;
    }
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => raw.is_empty().then_some(conf),
        Answer::IntervalSet {
            var: av,
            intervals: clm,
        } if av == var && !clm.is_empty() && intervals_equal(&raw, clm) => Some(conf),
        _ => None,
    }
}

fn collect_clamped_intervals(
    sub: &Answer,
    lo: &BoundVal,
    hi: &BoundVal,
    raw: &mut Vec<RawIv>,
) -> Option<()> {
    match sub {
        Answer::PeriodicIntervalSet { intervals, .. } => {
            for iv in intervals {
                let ok = iv.lower.free_symbols().is_empty()
                    && iv.upper.free_symbols().is_empty()
                    && iv.period.free_symbols().is_empty();
                let (k0, k1) = ok.then(|| {
                    k_range_exact(
                        (&iv.lower, iv.lower_closed),
                        (&iv.upper, iv.upper_closed),
                        &iv.period,
                        lo,
                        hi,
                    )
                })??;
                for k in k0..=k1 {
                    let l = Endpoint::Finite(shift_raw(&iv.lower, &iv.period, k));
                    let u = Endpoint::Finite(shift_raw(&iv.upper, &iv.period, k));
                    let (le, ue) = ((&l, iv.lower_closed), (&u, iv.upper_closed));
                    if let Some(c) = clamp_pair(le, ue, lo, hi)? {
                        raw.push(c);
                    }
                }
            }
        }
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                let lo_end = (iv.lower().endpoint(), iv.lower().is_inclusive());
                let hi_end = (iv.upper().endpoint(), iv.upper().is_inclusive());
                if let Some(c) = clamp_pair(lo_end, hi_end, lo, hi)? {
                    raw.push(c);
                }
            }
        }
        _ => return None,
    }
    Some(())
}
