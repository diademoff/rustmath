//! Independent region witness generation, oracle verification, and answer matchers
//! for `v43_param_ext_verify`.
#![forbid(unsafe_code)]

use super::super::param_claim::Grid;
use crate::ast::{
    Confidence, Constraint, Domain, Expr, Obligation, PeriodicFamily, RelOp, Root, Step, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::super::eval::equivalent;
use super::super::exact_eval::constant_expr_value;
use super::super::interval_roots::sorted_critical;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_util::{
    VParamConstraints, v_certified_roots, v_rat_cell_samples, v_rel_holds,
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
    oracle: F,
) -> Result<Confidence, VerifyFailure>
where
    F: FnMut(&QuadSurd) -> Option<bool>,
{
    let fail = mismatch_err(&step.obligation);
    let mut crit = extra_crit.to_vec();
    for p in crit_polys {
        crit.extend(v_certified_roots(p).ok_or_else(|| fail.clone())?);
    }
    let crit = sorted_critical(crit).ok_or_else(|| fail.clone())?;
    if crit.len() > 128 {
        return Err(fail);
    }
    let probes = v_rat_cell_samples(&crit).ok_or_else(|| fail.clone())?;
    Grid {
        cuts: &crit,
        samples: &probes,
        integer: param_is_int,
    }
    .verify(ctx, step, param, "param_v43_sys_deriv_solve", oracle)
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
