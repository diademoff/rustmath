//! Independent region witness generation, oracle verification, and answer matchers
//! for `v43_param_ext_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Endpoint, Expr, Interval,
    Obligation, PeriodicFamily, RelOp, Root, Step, StepKind, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::eval::equivalent;
use super::super::exact_eval::constant_expr_value;
use super::super::interval_roots::{compare_surds, sorted_critical};
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_util::{
    VBound, VClaimed, VIv, VParamConstraints, v_certified_roots, v_floor_i64, v_rat_cell_samples,
    v_rel_holds,
};

/// Decodes all univariate polynomial constraints on `param` from `domain`.
pub(super) fn decode_param_constraints(
    domain: &Domain,
    param: &SymbolId,
) -> Option<VParamConstraints> {
    let mut poly_guards = Vec::new();
    let mut eq_pt = None;
    for c in &domain.constraints {
        let (op, expr) = match c {
            Constraint::Zero(e) => (RelOp::Eq, e),
            Constraint::NonZero(e) => (RelOp::Neq, e),
            Constraint::Positive(e) => (RelOp::Gt, e),
            Constraint::NonNegative(e) => (RelOp::Ge, e),
            Constraint::Negative(e) => (RelOp::Lt, e),
        };
        let syms = expr.free_symbols();
        if syms.len() != 1 || !syms.contains(param) {
            continue;
        }
        let Some(uni) = UniPoly::from_expr(expr, param).ok().flatten() else {
            continue;
        };
        if op == RelOp::Eq && uni.degree() == Some(1) {
            let root = uni.coeff(0).neg_val().checked_div(&uni.coeff(1)).ok()?;
            eq_pt = Some(root);
        }
        poly_guards.push((op, uni));
    }
    Some(VParamConstraints { poly_guards, eq_pt })
}

/// Generates all `(witness, is_point)` pairs inside `region` separated by `extra_crit`.
/// Every open-cell witness is guaranteed to be pure rational.
pub(super) fn region_witnesses_tcb(
    pc: &VParamConstraints,
    extra_crit: &[QuadSurd],
) -> Option<Vec<(QuadSurd, bool)>> {
    if let Some(p) = &pc.eq_pt {
        let s = QuadSurd::from_rat(p);
        return satisfies_constraints(pc, &s).then(|| vec![(s, true)]);
    }
    let mut all_crit: Vec<QuadSurd> = extra_crit.to_vec();
    for (_, poly) in &pc.poly_guards {
        all_crit.extend(v_certified_roots(poly)?);
    }
    let crit = sorted_critical(all_crit)?;
    if crit.len() > 64 {
        return None;
    }
    let probes = v_rat_cell_samples(&crit)?;
    let mut out = Vec::new();
    for pt in &crit {
        if satisfies_constraints(pc, pt) {
            out.push((pt.clone(), true));
        }
    }
    for pr in &probes {
        if satisfies_constraints(pc, pr) {
            out.push((pr.clone(), false));
        }
    }
    (!out.is_empty()).then_some(out)
}

fn satisfies_constraints(pc: &VParamConstraints, pt: &QuadSurd) -> bool {
    pc.poly_guards.iter().all(|(op, poly)| {
        poly.eval_surd(pt)
            .ok()
            .and_then(|v| v.sign_real().ok())
            .is_some_and(|ord| v_rel_holds(*op, ord))
    })
}

pub(super) fn mismatch_err(ob: &Obligation) -> VerifyFailure {
    match ob {
        Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
        Obligation::DomainFilter { .. } => VerifyFailure::InvalidConclusion,
        Obligation::ExprIdentity => VerifyFailure::NonZeroResidual,
        _ => VerifyFailure::IntervalSignMismatch,
    }
}

/// Independently verifies a parameter-set answer (`IntervalSet`/`RootSet`/`NoSolution`)
/// against a TCB truth oracle over all critical points and pure-rational open-cell probes.
pub(super) fn verify_param_oracle<F>(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    param_is_int: bool,
    crit_polys: &[UniPoly],
    extra_crit: &[QuadSurd],
    mut oracle: F,
) -> Result<Confidence, VerifyFailure>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let fail = mismatch_err(&step.obligation);
    if step.kind != StepKind::Conclusion
        || ctx.active_domain.base_set != BaseSet::Real
        || step.before != *ctx.original_problem
    {
        return Err(fail);
    }
    let claimed =
        extract_claimed(ctx.answer, &step.obligation, param).ok_or_else(|| fail.clone())?;
    let mut crit = extra_crit.to_vec();
    for p in crit_polys {
        crit.extend(v_certified_roots(p).ok_or_else(|| fail.clone())?);
    }
    add_claimed_crit(&claimed, &mut crit);
    let crit = sorted_critical(crit).ok_or_else(|| fail.clone())?;
    if crit.len() > 128 {
        return Err(fail);
    }
    if param_is_int {
        return verify_int_oracle(&claimed, &crit, oracle, fail);
    }
    let probes = v_rat_cell_samples(&crit).ok_or_else(|| fail.clone())?;
    for pt in crit.iter().chain(probes.iter()) {
        let exp = oracle(pt).ok_or_else(|| fail.clone())?;
        let got = in_claimed(&claimed, pt).ok_or_else(|| fail.clone())?;
        if exp != got {
            return Err(fail);
        }
    }
    Ok(Confidence::Proved)
}

fn verify_int_oracle<F>(
    claimed: &VClaimed,
    crit: &[QuadSurd],
    mut oracle: F,
    fail: VerifyFailure,
) -> Result<Confidence, VerifyFailure>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let claimed_ints = match claimed {
        VClaimed::Empty => Vec::new(),
        VClaimed::Points(pts) => extract_i64_pts(pts).ok_or_else(|| fail.clone())?,
        VClaimed::Intervals(_) => return Err(fail),
    };
    let probes = v_rat_cell_samples(crit).ok_or_else(|| fail.clone())?;
    if probes.first().and_then(&mut oracle) != Some(false)
        || probes.last().and_then(&mut oracle) != Some(false)
    {
        return Err(fail);
    }
    let (Some(first), Some(last)) = (crit.first(), crit.last()) else {
        return if claimed_ints.is_empty() {
            Ok(Confidence::Proved)
        } else {
            Err(fail)
        };
    };
    let lo = v_floor_i64(first)
        .ok_or_else(|| fail.clone())?
        .checked_sub(1)
        .ok_or_else(|| fail.clone())?;
    let hi = v_floor_i64(last)
        .ok_or_else(|| fail.clone())?
        .checked_add(1)
        .ok_or_else(|| fail.clone())?;
    if hi - lo > 128 {
        return Err(fail);
    }
    let mut expected = Vec::new();
    for k in lo..=hi {
        let s = QuadSurd::from_rat(&Rat::from_i64(k));
        if oracle(&s).ok_or_else(|| fail.clone())? {
            expected.push(k);
        }
    }
    if claimed_ints == expected {
        Ok(Confidence::Proved)
    } else {
        Err(fail)
    }
}

fn extract_i64_pts(pts: &[QuadSurd]) -> Option<Vec<i64>> {
    let mut out = Vec::with_capacity(pts.len());
    for p in pts {
        if !p.b().is_zero() || !p.a().is_integer() {
            return None;
        }
        out.push(p.a().numer().to_i64()?);
    }
    out.sort_unstable();
    out.dedup();
    Some(out)
}

fn extract_claimed(ans: Option<&Answer>, ob: &Obligation, param: &SymbolId) -> Option<VClaimed> {
    match (ans?, ob) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ) => Some(VClaimed::Empty),
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter { .. },
        ) if !roots.is_empty() => {
            let mut vals = Vec::with_capacity(roots.len());
            for r in roots {
                vals.push(constant_expr_value(&r.expr)?);
            }
            Some(VClaimed::Points(vals))
        }
        (Answer::IntervalSet { var, intervals }, Obligation::IntervalSignProof)
            if var == param && !intervals.is_empty() =>
        {
            let mut ivs = Vec::with_capacity(intervals.len());
            for iv in intervals {
                ivs.push(parse_viv(iv)?);
            }
            Some(VClaimed::Intervals(ivs))
        }
        _ => None,
    }
}

fn parse_viv(iv: &Interval) -> Option<VIv> {
    let lo = match iv.lower().endpoint() {
        Endpoint::NegInf => VBound::NegInf,
        Endpoint::PosInf => return None,
        Endpoint::Finite(e) => VBound::Finite {
            val: constant_expr_value(e)?,
            incl: iv.lower().is_inclusive(),
        },
    };
    let hi = match iv.upper().endpoint() {
        Endpoint::PosInf => VBound::PosInf,
        Endpoint::NegInf => return None,
        Endpoint::Finite(e) => VBound::Finite {
            val: constant_expr_value(e)?,
            incl: iv.upper().is_inclusive(),
        },
    };
    Some(VIv { lo, hi })
}

fn add_claimed_crit(c: &VClaimed, out: &mut Vec<QuadSurd>) {
    match c {
        VClaimed::Empty => {}
        VClaimed::Points(pts) => out.extend(pts.iter().cloned()),
        VClaimed::Intervals(ivs) => {
            for iv in ivs {
                if let VBound::Finite { val, .. } = &iv.lo {
                    out.push(val.clone());
                }
                if let VBound::Finite { val, .. } = &iv.hi {
                    out.push(val.clone());
                }
            }
        }
    }
}

fn in_claimed(c: &VClaimed, pt: &QuadSurd) -> Option<bool> {
    match c {
        VClaimed::Empty => Some(false),
        VClaimed::Points(pts) => {
            for p in pts {
                if compare_surds(pt, p)? == Ordering::Equal {
                    return Some(true);
                }
            }
            Some(false)
        }
        VClaimed::Intervals(ivs) => {
            for iv in ivs {
                let above = match &iv.lo {
                    VBound::NegInf => true,
                    VBound::PosInf => false,
                    VBound::Finite { val, incl } => match compare_surds(pt, val)? {
                        Ordering::Greater => true,
                        Ordering::Equal => *incl,
                        Ordering::Less => false,
                    },
                };
                let below = match &iv.hi {
                    VBound::PosInf => true,
                    VBound::NegInf => false,
                    VBound::Finite { val, incl } => match compare_surds(pt, val)? {
                        Ordering::Less => true,
                        Ordering::Equal => *incl,
                        Ordering::Greater => false,
                    },
                };
                if above && below {
                    return Some(true);
                }
            }
            Some(false)
        }
    }
}

/// Checks exact equivalence of two `Root` lists (unordered set match).
pub(super) fn roots_match_tcb(claimed: &[Root], expected: &[Root]) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    let mut used = vec![false; expected.len()];
    for cr in claimed {
        let Some(pos) = expected.iter().enumerate().position(|(i, er)| {
            !used[i] && cr.multiplicity == er.multiplicity && expr_equiv_ext(&cr.expr, &er.expr)
        }) else {
            return false;
        };
        used[pos] = true;
    }
    true
}

/// Checks exact equivalence of two `PeriodicFamily` lists.
pub(super) fn periodic_match_tcb(claimed: &[PeriodicFamily], expected: &[PeriodicFamily]) -> bool {
    if claimed.len() != expected.len() || claimed.is_empty() {
        return false;
    }
    let mut used = vec![false; expected.len()];
    for cf in claimed {
        let Some(pos) = expected.iter().enumerate().position(|(i, ef)| {
            !used[i] && expr_equiv_ext(&cf.period, &ef.period) && expr_equiv_ext(&cf.base, &ef.base)
        }) else {
            return false;
        };
        used[pos] = true;
    }
    true
}

pub(super) fn expr_equiv_ext(a: &Expr, b: &Expr) -> bool {
    if a == b || equivalent(a, b) {
        return true;
    }
    if let (Some(va), Some(vb)) = (constant_expr_value(a), constant_expr_value(b)) {
        return va == vb;
    }
    match (a, b) {
        (Expr::Func(ka, aa), Expr::Func(kb, ab)) if ka == kb && aa.len() == ab.len() => {
            aa.iter().zip(ab).all(|(x, y)| expr_equiv_ext(x, y))
        }
        (
            Expr::FuncCall {
                name: na,
                order: oa,
                args: aa,
            },
            Expr::FuncCall {
                name: nb,
                order: ob,
                args: ab,
            },
        ) if na == nb && oa == ob && aa.len() == ab.len() => {
            aa.iter().zip(ab).all(|(x, y)| expr_equiv_ext(x, y))
        }
        _ => false,
    }
}
