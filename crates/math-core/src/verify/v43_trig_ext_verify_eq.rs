//! Independent TCB verifier for periodic trigonometric equation conclusions
//! (`Obligation::TrigEquationProof`), supporting both `r * pi` and rational `r`
//! periods, intrinsic domain guards, and 1-var side-guarded systems.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, PeriodicFamily, RelOp, Step, StepKind, SymbolId,
    VerifyFailure,
};

use super::super::chain_equiv::chain_equiv;
use super::super::domain_check::intrinsic_only;
use super::super::obligations::VerificationContext;
use super::util::{
    TcbPeriod, tcb_compute_period, tcb_eval_const, tcb_guards, tcb_has_trig_or_inv, tcb_lcm_period,
    tcb_parse_period, tcb_period_f64, tcb_point_satisfies, tcb_scan_roots,
};

/// Independently verifies a periodic trigonometric equation conclusion.
/// Returns `None` when the step is not verified here so other verifiers run.
pub(crate) fn check_trig_eq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
        || !tcb_has_trig_or_inv(ctx.original_problem)
    {
        return None;
    }
    let Some(Answer::PeriodicSet { var, families, .. }) = ctx.answer else {
        return None;
    };
    if families.is_empty() || families.len() > 64 || ctx.target_vars != [var.clone()] {
        return None;
    }
    let (eqs, ineqs) = split_1var_problem(ctx.original_problem, var)?;
    let prob_per = tcb_compute_period(ctx.original_problem, var)?;
    let (m_f64, residues) =
        expand_and_check_families(families, &prob_per, &eqs, &ineqs, ctx.original_problem, var)?;
    let guards = tcb_guards(ctx.original_problem);
    let scanned = tcb_scan_roots(&eqs, &ineqs, &guards, var, 0.0, m_f64)?;
    let all_covered = scanned.iter().all(|&rx| {
        residues.iter().any(|&res| {
            let d = (rx - res).abs();
            d < 5e-4 || (m_f64 - d).abs() < 5e-4
        })
    });
    all_covered.then_some(Ok(Confidence::Numeric))
}

fn split_1var_problem<'a>(
    problem: &'a Expr,
    var: &SymbolId,
) -> Option<(Vec<&'a Expr>, Vec<&'a Expr>)> {
    let syms = problem.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return None;
    }
    match problem {
        Expr::Rel(RelOp::Eq, _, _) => Some((vec![problem], Vec::new())),
        Expr::System(items) if (2..=6).contains(&items.len()) => {
            let (mut eqs, mut ineqs) = (Vec::new(), Vec::new());
            for item in items {
                match item {
                    Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
                    Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq, _, _) => {
                        ineqs.push(item);
                    }
                    _ => return None,
                }
            }
            (!eqs.is_empty()).then_some((eqs, ineqs))
        }
        _ => None,
    }
}

fn parse_families(
    families: &[PeriodicFamily],
    prob_per: &TcbPeriod,
    var: &SymbolId,
) -> Option<(f64, Vec<(f64, f64)>)> {
    let mut parsed = Vec::with_capacity(families.len());
    let mut m_per = prob_per.clone();
    for f in families {
        if !f.base.free_symbols().is_empty()
            || !f.period.free_symbols().is_empty()
            || f.param == *var
        {
            return None;
        }
        let p = tcb_parse_period(&f.period)?;
        let (bf, pf) = (tcb_eval_const(&f.base)?, tcb_period_f64(&p)?);
        if pf <= 1e-9 {
            return None;
        }
        m_per = tcb_lcm_period(&m_per, &p)?;
        parsed.push((bf, pf));
    }
    let m_f64 = tcb_period_f64(&m_per)?;
    (m_f64 > 1e-9 && m_f64 <= 200.0).then_some((m_f64, parsed))
}

fn expand_and_check_families(
    families: &[PeriodicFamily],
    prob_per: &TcbPeriod,
    eqs: &[&Expr],
    ineqs: &[&Expr],
    problem: &Expr,
    var: &SymbolId,
) -> Option<(f64, Vec<f64>)> {
    let (m_f64, parsed) = parse_families(families, prob_per, var)?;
    let guards = tcb_guards(problem);
    let mut residues: Vec<f64> = Vec::new();
    for (bf, pf) in parsed {
        let reps = (m_f64 / pf).round() as i64;
        if !(1..=64).contains(&reps) || (reps as f64 * pf - m_f64).abs() > 1e-6 {
            return None;
        }
        for r in 0..reps {
            let x0 = (bf + r as f64 * pf).rem_euclid(m_f64);
            let xn = if (m_f64 - x0).abs() < 1e-7 { 0.0 } else { x0 };
            for shift in [0.0, m_f64, -m_f64] {
                if !tcb_point_satisfies(eqs, ineqs, &guards, var, xn + shift) {
                    return None;
                }
            }
            if residues.iter().any(|&prev| {
                let d = (xn - prev).abs();
                d < 1e-5 || (m_f64 - d).abs() < 1e-5
            }) {
                return None;
            }
            residues.push(xn);
        }
    }
    Some((m_f64, residues))
}
