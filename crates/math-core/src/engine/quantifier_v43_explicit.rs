//! Project explicit quantifiers onto a single free real parameter.
use crate::ast::{
    Answer, Condition, Confidence, Domain, Expr, MethodId, Opts, RelOp, Report, Solution,
    Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::num::Rat;
use crate::poly::UniPoly;
use crate::verify::{
    quantifier_v43::{self as certificate, Query},
    verify,
};

#[cfg(test)]
#[path = "quantifier_v43_tests.rs"]
mod tests;

// For a real-rooted polynomial of degree ≤ 2, Descartes' count is exact.
fn roots(p: &UniPoly, positive: bool) -> Option<(usize, bool)> {
    let mut n = p.degree()?;
    let mut simple = true;
    if n == 2 {
        let ac = p.coeff(2).checked_mul(&p.coeff(0)).ok()?;
        let ac4 = ac.checked_mul(&Rat::from_i64(4)).ok()?;
        let b = p.coeff(1);
        let bb = b.checked_mul(&b).ok()?;
        if bb < ac4 {
            return Some((0, false));
        }
        simple = bb != ac4;
    }
    if positive {
        let mut last = None;
        n = 0;
        for c in p.coeffs().iter().filter(|c| !c.is_zero()) {
            let sign = c.is_negative();
            if last.replace(sign).is_some_and(|s| s != sign) {
                n += 1;
            }
        }
    }
    Some((if simple { n } else { n.min(1) }, simple))
}

fn accepts(q: &Query<'_>, p: &UniPoly) -> Option<bool> {
    let closed = matches!(q.op, RelOp::Eq | RelOp::Le | RelOp::Ge);
    if p.is_zero() {
        return Some(match q.kind {
            "nexists_rel" => !closed,
            "exists_uniq_rel" => false,
            _ => closed,
        });
    }
    let (n, simple) = roots(p, q.positive)?;
    let right = p.leading_coeff()?.is_positive();
    let accepts_sign = |pos: bool| match q.op {
        RelOp::Eq => false,
        RelOp::Neq => true,
        RelOp::Gt | RelOp::Ge => pos,
        RelOp::Lt | RelOp::Le => !pos,
    };
    let both = n != 0 && simple;
    let open = accepts_sign(right) || (both && accepts_sign(!right));
    let any = open || (closed && n > 0);
    Some(match q.kind {
        "exists_rel" => any,
        "nexists_rel" => !any,
        "exists_uniq_rel" => !open && closed && n == 1,
        "forall_rel" => {
            accepts_sign(right) && (!both || accepts_sign(!right)) && (closed || n == 0)
        }
        _ => return None,
    })
}

pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !certificate::applies(input) {
        return Ok(None);
    }
    let method = MethodId::InequalityParametric;
    let q = certificate::parse(input).ok_or(Unsupported::OutOfScope("quantifier_form"))?;
    if opts.target_var().is_some_and(|v| v != &q.var)
        || opts.system_vars().is_some()
        || opts.allow_complex()
        || opts.method().is_some_and(|m| m != method)
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.deriv_order().is_some()
    {
        return Err(Unsupported::OutOfScope("quantifier_options"));
    }
    if opts.max_steps() == 0 {
        return Err(Unsupported::StepLimitExceeded { method, limit: 0 });
    }
    let mut parts = vec![];
    for (piece, p) in &q.pieces {
        if accepts(&q, p).ok_or(Unsupported::OutOfScope("quantifier_sign"))? {
            parts.push(piece.clone());
        }
    }
    let intervals = coalesce_intervals(parts, &Condition::empty())?;
    let step = certificate::conclusion(input, intervals.is_empty());
    let answer = if intervals.is_empty() {
        super::ineq_param_quad::no_solution()
    } else {
        Answer::IntervalSet {
            var: q.var.clone(),
            intervals,
        }
    };
    let sol = Solution {
        problem: input.clone(),
        method,
        target_vars: vec![q.var],
        steps: vec![step],
        answer,
        alternatives: vec![],
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("quantifier_verification_failed"));
    }
    Ok(Some((sol, report)))
}
