//! Trigonometric equations and basic inequalities with periodic answers.

use std::collections::BTreeSet;

use crate::ast::{
    Answer, AssignRole, BaseSet, CalcKind, CalcLine, Completeness, Confidence, Expr, FuncKind,
    Obligation, Opts, PeriodicFamily, PeriodicInterval, RelOp, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, outcome};
use super::m3_trig_eq_forms::{self, TrigEqForm};
use super::m3_trig_eq_values::{self, ValueFamilies};
use super::m3_trig_ineq::{self, IneqSolution};
use super::poly_extract::rat_expr;

/// Resolves the single target variable of a trigonometric relation.
fn target_var(input: &Expr, opts: &Opts) -> Option<SymbolId> {
    let symbols = input.free_symbols();
    let var = opts.target_var().cloned().or_else(|| {
        (symbols.len() == 1)
            .then(|| symbols.iter().next().cloned())
            .flatten()
    })?;
    symbols.contains(&var).then_some(var)
}

/// Classifies a supported trigonometric relation, or returns `None`.
pub(crate) fn classify(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    let Expr::Rel(op, _, _) = input else {
        return Ok(None);
    };
    let Some(var) = target_var(input, opts) else {
        return Ok(None);
    };
    let kind = if *op == RelOp::Eq {
        if m3_trig_eq_forms::classify(input, &var).is_none() {
            return Ok(None);
        }
        ProblemKind::TrigEq { var: var.clone() }
    } else {
        if m3_trig_ineq::classify(input, &var).is_none() {
            return Ok(None);
        }
        ProblemKind::TrigIneq { var: var.clone() }
    };
    Ok(Some(Classification {
        problem: input.clone(),
        kind,
        target: Some(var.clone()),
        target_vars: vec![var],
    }))
}

/// Solves a trigonometric equation owned by `rule_id`.
pub(crate) fn solve_equation(
    rule_id: &str,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(form) = m3_trig_eq_forms::classify(problem, var) else {
        return Ok(None);
    };
    if form.rule_name() != rule_id {
        return Ok(None);
    }
    let Some((families, k, b)) = form_solution(&form) else {
        return if matches!(form, TrigEqForm::NoSolution) {
            Ok(Some(no_solution(current)))
        } else {
            Ok(None)
        };
    };
    let Some(shifted) = shift_families(&families, &k, &b) else {
        return Ok(None);
    };
    if shifted.is_empty() {
        return Ok(Some(no_solution(current)));
    }
    let param = fresh_symbol("k", problem);
    let answer = Answer::PeriodicSet {
        var: var.clone(),
        families: shifted
            .into_iter()
            .map(|(base, period)| PeriodicFamily {
                base,
                period,
                param: param.clone(),
            })
            .collect(),
        completeness: Completeness::Complete,
    };
    let mut result = outcome(
        current.clone(),
        Obligation::TrigEquationProof,
        Some(answer),
        Vec::new(),
    );
    if let TrigEqForm::Quadratic { argument, .. } = &form
        && let Some(detail) = substitution_detail(current, argument)
    {
        result.step.detail = Some(detail);
    }
    Ok(Some(result))
}

/// Solves a trigonometric inequality owned by `rule_id`.
pub(crate) fn solve_inequality(
    rule_id: &str,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if rule_id != "trig_ineq_basic" {
        return Ok(None);
    }
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(form) = m3_trig_ineq::classify(problem, var) else {
        return Ok(None);
    };
    let Some(solution) = m3_trig_ineq::solve(&form) else {
        return Ok(None);
    };
    let intervals = match solution {
        IneqSolution::NoSolution => Vec::new(),
        IneqSolution::Periodic(bounds) => {
            let param = fresh_symbol("k", problem);
            let Some(converted) = bounds
                .into_iter()
                .map(|bound| shift_bound(bound, &form.k, &form.b, &param))
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(None);
            };
            converted
        }
    };
    if intervals.is_empty() {
        return Ok(Some(no_solution(current)));
    }
    let answer = Answer::PeriodicIntervalSet {
        var: var.clone(),
        intervals,
    };
    Ok(Some(outcome(
        current.clone(),
        Obligation::TrigInequalityProof,
        Some(answer),
        Vec::new(),
    )))
}

fn form_solution(form: &TrigEqForm) -> Option<(m3_trig_eq_values::Families, Rat, Expr)> {
    match form {
        TrigEqForm::NoSolution => None,
        TrigEqForm::Basic { func, k, b, value } => {
            families(*func, value).map(|families| (families, k.clone(), b.clone()))
        }
        TrigEqForm::Quadratic {
            func,
            k,
            b,
            a,
            linear,
            constant,
            ..
        } => quadratic_families(*func, a, linear, constant)
            .map(|families| (families, k.clone(), b.clone())),
        TrigEqForm::Homogeneous { k, b, a, cosine } => {
            homogeneous_families(a, cosine).map(|families| (families, k.clone(), b.clone()))
        }
        TrigEqForm::Auxiliary {
            k,
            b,
            a,
            cosine,
            constant,
        } => {
            auxiliary_families(a, cosine, constant).map(|families| (families, k.clone(), b.clone()))
        }
        TrigEqForm::FactoredProduct { k, b, branches } => {
            factored_families(branches).map(|families| (families, k.clone(), b.clone()))
        }
        TrigEqForm::LinearFamilies { families } => {
            Some((families.clone(), Rat::one(), Expr::int(0)))
        }
    }
}

fn factored_families(branches: &[(FuncKind, QuadSurd)]) -> Option<m3_trig_eq_values::Families> {
    let mut collected = Vec::new();
    for (func, value) in branches {
        let ValueFamilies::Families(fams) = m3_trig_eq_values::solve_value(*func, value) else {
            continue;
        };
        for family in fams {
            if !contains_family(&collected, &family) {
                collected.push(family);
            }
        }
    }
    (!collected.is_empty()).then_some(collected)
}

fn families(func: FuncKind, value: &QuadSurd) -> Option<m3_trig_eq_values::Families> {
    match m3_trig_eq_values::solve_value(func, value) {
        ValueFamilies::Families(families) => Some(families),
        ValueFamilies::NoSolution => None,
    }
}

fn homogeneous_families(a: &Rat, cosine: &Rat) -> Option<m3_trig_eq_values::Families> {
    let value = zero()
        .checked_sub(&QuadSurd::from_rat(cosine))
        .ok()?
        .checked_div(&QuadSurd::from_rat(a))
        .ok()?;
    families(FuncKind::Tan, &value)
}

fn quadratic_families(
    func: FuncKind,
    a: &Rat,
    linear: &Rat,
    constant: &Rat,
) -> Option<m3_trig_eq_values::Families> {
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a.checked_mul(constant).ok()?)
        .ok()?;
    let disc = linear
        .checked_mul(linear)
        .ok()?
        .checked_sub(&four_ac)
        .ok()?;
    let denominator = Rat::from_i64(2).checked_mul(a).ok()?;
    let mut roots = Vec::new();
    if disc.is_negative() {
        return None;
    }
    let root = Expr::func(FuncKind::Sqrt, vec![rat_expr(&disc)]);
    let base = Expr::mul(vec![Expr::int(-1), rat_expr(linear)]);
    roots.push(Expr::mul(vec![
        Expr::add(vec![base.clone(), root.clone()]),
        Expr::pow(rat_expr(&denominator), Expr::int(-1)),
    ]));
    if !disc.is_zero() {
        roots.push(Expr::mul(vec![
            Expr::add(vec![base, Expr::mul(vec![Expr::int(-1), root])]),
            Expr::pow(rat_expr(&denominator), Expr::int(-1)),
        ]));
    }
    let mut collected = Vec::new();
    for root in roots {
        let value = QuadSurd::try_from_expr(&canon(&root).ok()?)
            .ok()
            .flatten()?;
        let ValueFamilies::Families(families) = m3_trig_eq_values::solve_value(func, &value) else {
            continue;
        };
        for family in families {
            if !contains_family(&collected, &family) {
                collected.push(family);
            }
        }
    }
    (!collected.is_empty()).then_some(collected)
}

fn auxiliary_families(
    a: &Rat,
    cosine: &Rat,
    constant: &Rat,
) -> Option<m3_trig_eq_values::Families> {
    let (a, b, c) = if a.is_negative() {
        (a.neg_val(), cosine.neg_val(), constant.clone())
    } else {
        (a.clone(), cosine.clone(), constant.neg_val())
    };
    let radius_squared = a
        .checked_mul(&a)
        .ok()?
        .checked_add(&b.checked_mul(&b).ok()?)
        .ok()?;
    let radius = Expr::func(FuncKind::Sqrt, vec![rat_expr(&radius_squared)]);
    let value_expr = Expr::mul(vec![rat_expr(&c), Expr::pow(radius, Expr::int(-1))]);
    let families = m3_trig_eq_values::solve_expr(FuncKind::Sin, &canon(&value_expr).ok()?)?;
    let phi = Expr::func(FuncKind::Atan, vec![rat_expr(&b.checked_div(&a).ok()?)]);
    Some(
        families
            .into_iter()
            .map(|(angle, period)| {
                let base = Expr::add(vec![angle, Expr::mul(vec![Expr::int(-1), phi.clone()])]);
                (canon(&base).unwrap_or(base), period)
            })
            .collect(),
    )
}

fn contains_family(families: &[(Expr, Expr)], candidate: &(Expr, Expr)) -> bool {
    families.iter().any(|(base, period)| {
        *base == candidate.0 && *period == candidate.1
            || canon(base).ok() == canon(&candidate.0).ok()
                && canon(period).ok() == canon(&candidate.1).ok()
    })
}

fn shift_families(families: &[(Expr, Expr)], k: &Rat, b: &Expr) -> Option<Vec<(Expr, Expr)>> {
    let inverse = Rat::one().checked_div(k).ok()?;
    let period_scale = Rat::one().checked_div(&k.abs()).ok()?;
    families
        .iter()
        .map(|(base, period)| {
            let shifted = Expr::mul(vec![
                Expr::add(vec![
                    base.clone(),
                    Expr::mul(vec![Expr::int(-1), b.clone()]),
                ]),
                rat_expr(&inverse),
            ]);
            let scaled = Expr::mul(vec![period.clone(), rat_expr(&period_scale)]);
            Some((canon(&shifted).ok()?, canon(&scaled).ok()?))
        })
        .collect()
}

fn shift_bound(
    bound: m3_trig_ineq::Bound,
    k: &Rat,
    b: &Expr,
    param: &SymbolId,
) -> Option<PeriodicInterval> {
    let inverse = Rat::one().checked_div(k).ok()?;
    let period_scale = Rat::one().checked_div(&k.abs()).ok()?;
    let map = |endpoint: Expr| {
        let shifted = Expr::add(vec![endpoint, Expr::mul(vec![Expr::int(-1), b.clone()])]);
        canon(&Expr::mul(vec![shifted, rat_expr(&inverse)])).ok()
    };
    let lower = map(bound.lower)?;
    let upper = map(bound.upper)?;
    let (lower, upper, lower_closed, upper_closed) = if k.is_negative() {
        (upper, lower, bound.upper_closed, bound.lower_closed)
    } else {
        (lower, upper, bound.lower_closed, bound.upper_closed)
    };
    let period = canon(&Expr::mul(vec![bound.period, rat_expr(&period_scale)])).ok()?;
    Some(PeriodicInterval {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period,
        param: param.clone(),
    })
}

fn substitution_detail(problem: &Expr, argument: &Expr) -> Option<StepDetail> {
    let param = fresh_symbol("t", problem);
    let line = CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::SubExpr,
        },
        lhs: Some(Expr::Symbol(param)),
        var: None,
        formula: None,
        chain: vec![argument.clone()],
        confidence: Confidence::Proved,
    };
    Some(StepDetail::Calculations(vec![line]))
}

fn fresh_symbol(base: &str, problem: &Expr) -> SymbolId {
    let used: BTreeSet<SymbolId> = problem.free_symbols();
    let mut name = base.to_owned();
    while used.contains(&SymbolId::new(&name)) {
        name.push('1');
    }
    SymbolId::new(&name)
}

fn no_solution(current: &Expr) -> KernelOutcome {
    outcome(
        current.clone(),
        Obligation::NoSolutionProof,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        Vec::new(),
    )
}

fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}
