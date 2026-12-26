//! Shared period, angle-linearity, and solution-finalization helpers for `trig_v43_ineq`.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, FuncKind, MathConst, MethodId, Obligation, PeriodicInterval,
    Report, RuleId, Solution, Step, StepDetail, SubProof, SubProofRole, SymbolId,
};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::verify::verify;

pub(super) use super::eval_num::intrinsic_domain;
use super::eval_num::{flatten_add, flatten_mul, is_circ, rat_f64};

/// Period representation: either `r * pi` or rational `r` (`r > 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PeriodKind {
    Pi(Rat),
    Rat(Rat),
}

/// Linear angle `u = slope * var + shift`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AngleLin {
    pub(super) slope: PeriodKind,
    pub(super) shift: Expr,
}

pub(super) fn rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::constant(MathConst::Pi)])
    }
}

pub(super) fn period_expr(p: &PeriodKind) -> Expr {
    match p {
        PeriodKind::Pi(r) => pi_expr(r),
        PeriodKind::Rat(r) => rat_expr(r),
    }
}

pub(super) fn period_f64(p: &PeriodKind) -> Option<f64> {
    match p {
        PeriodKind::Pi(r) => rat_f64(r).map(|v| v * core::f64::consts::PI),
        PeriodKind::Rat(r) => rat_f64(r),
    }
}

pub(super) fn lcm_rat(a: &Rat, b: &Rat) -> Option<Rat> {
    let (na, da, nb, db) = (a.numer().abs(), a.denom(), b.numer().abs(), b.denom());
    if na.is_zero() || nb.is_zero() {
        return None;
    }
    let num = na
        .checked_div_euclid(&na.gcd(&nb))
        .ok()?
        .checked_mul(&nb)
        .ok()?;
    Rat::new(num, da.gcd(&db)).ok()
}

pub(super) fn lcm_period(a: &PeriodKind, b: &PeriodKind) -> Option<PeriodKind> {
    match (a, b) {
        (PeriodKind::Pi(x), PeriodKind::Pi(y)) => lcm_rat(x, y).map(PeriodKind::Pi),
        (PeriodKind::Rat(x), PeriodKind::Rat(y)) => lcm_rat(x, y).map(PeriodKind::Rat),
        _ => None,
    }
}

pub(super) fn neg_expr(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

pub(super) fn diff_expr(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), neg_expr(r.clone())])
}

pub(super) fn sum_expr(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}

/// Extracts `u = (k or k*pi) * var + shift` with nonzero rational `k`.
pub(super) fn linear_angle(expr: &Expr, var: &SymbolId) -> Option<AngleLin> {
    let expanded = canon_expand(expr).ok()?;
    let mut terms = Vec::new();
    flatten_add(&expanded, &mut terms);
    let (mut k_rat, mut k_pi, mut rest) = (Rat::zero(), Rat::zero(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            rest.push(t.clone());
            continue;
        }
        let (cr, cp) = extract_var_coeff(t, var)?;
        k_rat = k_rat.checked_add(&cr).ok()?;
        k_pi = k_pi.checked_add(&cp).ok()?;
    }
    let slope = match (!k_rat.is_zero(), !k_pi.is_zero()) {
        (true, false) => PeriodKind::Rat(k_rat),
        (false, true) => PeriodKind::Pi(k_pi),
        _ => return None,
    };
    let shift = if rest.is_empty() {
        Expr::int(0)
    } else {
        canon(&sum_expr(rest)).ok()?
    };
    Some(AngleLin { slope, shift })
}

fn extract_var_coeff(term: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mut factors = Vec::new();
    flatten_mul(term, &mut factors);
    let (mut coeff, mut seen_var, mut seen_pi) = (Rat::one(), false, false);
    for f in factors {
        match f {
            Expr::Symbol(s) if s == var && !seen_var => seen_var = true,
            Expr::Const(MathConst::Pi) if !seen_pi => seen_pi = true,
            Expr::Int(n) => coeff = coeff.checked_mul(&Rat::from_int(n.clone())).ok()?,
            Expr::Rat(r) => coeff = coeff.checked_mul(r).ok()?,
            _ => return None,
        }
    }
    seen_var.then(|| {
        if seen_pi {
            (Rat::zero(), coeff)
        } else {
            (coeff, Rat::zero())
        }
    })
}

/// Computes the fundamental period of a pure periodic trig expression in `var`.
pub(super) fn compute_period(expr: &Expr, var: &SymbolId) -> Option<PeriodKind> {
    if !expr.free_symbols().contains(var) {
        return None;
    }
    match expr {
        Expr::Func(k, args) if args.len() == 1 && is_circ(*k) => {
            let lin = linear_angle(&args[0], var)?;
            let unit = if matches!(k, FuncKind::Tan | FuncKind::Cot) {
                Rat::one()
            } else {
                Rat::from_i64(2)
            };
            Some(match lin.slope {
                PeriodKind::Rat(s) => PeriodKind::Pi(unit.checked_div(&s.abs()).ok()?),
                PeriodKind::Pi(s) => PeriodKind::Rat(unit.checked_div(&s.abs()).ok()?),
            })
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => fold_periods(xs.iter(), var),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => fold_periods([a.as_ref(), b.as_ref()], var),
        _ => None,
    }
}

fn fold_periods<'a>(
    items: impl IntoIterator<Item = &'a Expr>,
    var: &SymbolId,
) -> Option<PeriodKind> {
    items
        .into_iter()
        .filter(|e| e.free_symbols().contains(var))
        .try_fold(None, |acc, e| {
            let p = compute_period(e, var)?;
            Some(Some(match acc {
                None => p,
                Some(prev) => lcm_period(&prev, &p)?,
            }))
        })?
}

/// Solves `slope * x + shift = u` for `x`.
pub(super) fn shift_angle_to_x(u: &Expr, lin: &AngleLin) -> Option<Expr> {
    let num = diff_expr(u, &lin.shift);
    let scaled = match &lin.slope {
        PeriodKind::Rat(s) => Expr::mul(vec![num, rat_expr(&Rat::one().checked_div(s).ok()?)]),
        PeriodKind::Pi(s) => Expr::mul(vec![
            num,
            rat_expr(&Rat::one().checked_div(s).ok()?),
            Expr::pow(Expr::constant(MathConst::Pi), Expr::int(-1)),
        ]),
    };
    canon(&scaled).ok()
}

pub(super) fn scale_period_to_x(unit_pi: i64, lin: &AngleLin) -> Option<PeriodKind> {
    let unit = Rat::from_i64(unit_pi);
    Some(match &lin.slope {
        PeriodKind::Rat(s) => PeriodKind::Pi(unit.checked_div(&s.abs()).ok()?),
        PeriodKind::Pi(s) => PeriodKind::Rat(unit.checked_div(&s.abs()).ok()?),
    })
}

pub(super) fn slope_is_negative(lin: &AngleLin) -> bool {
    matches!(&lin.slope, PeriodKind::Rat(s) | PeriodKind::Pi(s) if s.is_negative())
}

pub(super) fn fresh_param(base: &str, expr: &Expr) -> SymbolId {
    let used = expr.free_symbols();
    let mut name = base.to_owned();
    while used.contains(&SymbolId::new(&name)) {
        name.push('1');
    }
    SymbolId::new(name)
}

pub(super) fn finalize_subproof(
    input: &Expr,
    var: &SymbolId,
    sub_sol: &Solution,
    rule: &'static str,
) -> Option<(Solution, Report)> {
    let ob = answer_obligation(&sub_sol.answer)?;
    let sub = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_sol.problem.clone(),
        method: sub_sol.method,
        target_vars: vec![var.clone()],
        domain: sub_sol.domain.clone(),
        steps: sub_sol.steps.clone(),
        answer: sub_sol.answer.clone(),
        confidence: sub_sol.confidence,
    };
    finalize_with(
        input,
        var,
        sub_sol.answer.clone(),
        ob,
        rule,
        sub_sol.method,
        Some(StepDetail::SubProof(Box::new(sub))),
        sub_sol.confidence,
    )
}

pub(super) fn finalize_direct(
    input: &Expr,
    var: &SymbolId,
    answer: Answer,
    rule: &'static str,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let ob = answer_obligation(&answer)?;
    finalize_with(
        input,
        var,
        answer,
        ob,
        rule,
        method,
        None,
        Confidence::Proved,
    )
}

fn answer_obligation(answer: &Answer) -> Option<Obligation> {
    match answer {
        Answer::IntervalSet { .. } => Some(Obligation::IntervalSignProof),
        Answer::PeriodicIntervalSet { .. } => Some(Obligation::TrigInequalityProof),
        Answer::NoSolution { .. } => Some(Obligation::NoSolutionProof),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_with(
    input: &Expr,
    var: &SymbolId,
    answer: Answer,
    obligation: Obligation,
    rule: &'static str,
    method: MethodId,
    detail: Option<StepDetail>,
    initial_conf: Confidence,
) -> Option<(Solution, Report)> {
    let domain = intrinsic_domain(input);
    let build = |conf: Confidence| {
        let mut step = Step::conclusion(
            RuleId::new(rule),
            input.clone(),
            input.clone(),
            obligation.clone(),
            conf,
            Vec::new(),
        );
        if let Some(d) = &detail {
            step = step.with_detail(d.clone());
        }
        Solution {
            problem: input.clone(),
            method,
            target_vars: vec![var.clone()],
            steps: vec![step],
            answer: answer.clone(),
            alternatives: Vec::new(),
            domain: domain.clone(),
            confidence: conf,
            alternative_eligible_count: 1,
        }
    };
    let first = build(initial_conf);
    let report = verify(&first);
    if report.passed() {
        return Some((first, report));
    }
    if initial_conf == Confidence::Proved {
        let fallback = build(Confidence::Numeric);
        let fallback_report = verify(&fallback);
        if fallback_report.passed() {
            return Some((fallback, fallback_report));
        }
    }
    None
}

pub(super) fn build_periodic_answer(var: &SymbolId, intervals: Vec<PeriodicInterval>) -> Answer {
    if intervals.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::PeriodicIntervalSet {
            var: var.clone(),
            intervals,
        }
    }
}
