//! Already-separated integral ODE equations: `∫ h(y) dy = ∫ f(x) dx`.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    CalcKind, CalcLine, Completeness, Confidence, Constraint, Expr, FuncKind, Obligation, OdeForm,
    OdeSolution, OdeStepKind, RelOp, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;

use super::integrate;
use super::kernels::KernelStep;
use super::m4_ode_support::{kernel, kernel_with_detail, log_without_abs, wrap};
use super::ode::{self, OdeProblem};
use super::{ode_first, ode_ivp};

/// Separated indefinite integral operands `∫ dep_integrand d(dep) = ∫ indep_integrand d(indep)`.
#[derive(Clone, Debug)]
pub(super) struct SeparatedIntegrals {
    pub(super) dep_integrand: Expr,
    pub(super) indep_integrand: Expr,
}

/// Detects an already-separated integral equation `∫ h(y) dy = ∫ f(x) dx`.
pub(super) fn detect(equation: &Expr) -> Option<(SymbolId, SymbolId, SeparatedIntegrals)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = equation else {
        return None;
    };
    let mut terms: BTreeMap<SymbolId, Vec<Expr>> = BTreeMap::new();
    let mut lhs_first_var = None;
    collect_integral_terms(lhs, Expr::int(1), &mut terms, &mut lhs_first_var)?;
    collect_integral_terms(rhs, Expr::int(-1), &mut terms, &mut None)?;
    if terms.len() != 2 {
        return None;
    }
    let mut keys = terms.keys().cloned();
    let first = keys.next()?;
    let second = keys.next()?;
    let (dep, indep) = pick_variables(&first, &second, lhs_first_var.as_ref());
    let dep_sum = sum_terms(terms.remove(&dep)?);
    let indep_sum = sum_terms(terms.remove(&indep)?);
    if ode::contains_symbol(&dep_sum, &indep) || ode::contains_symbol(&indep_sum, &dep) {
        return None;
    }
    let dep_raw = canon(&dep_sum).ok()?;
    let indep_raw = canon(&Expr::mul(vec![Expr::int(-1), indep_sum])).ok()?;
    if ode::is_zero(&dep_raw) {
        return None;
    }
    let (dep_integrand, indep_integrand) = if has_negative_lead(&dep_raw) {
        (
            canon(&Expr::mul(vec![Expr::int(-1), dep_raw])).ok()?,
            canon(&Expr::mul(vec![Expr::int(-1), indep_raw])).ok()?,
        )
    } else {
        (dep_raw, indep_raw)
    };
    Some((
        dep,
        indep,
        SeparatedIntegrals {
            dep_integrand,
            indep_integrand,
        },
    ))
}

/// Solves a separated integral equation directly into an explicit or implicit ODE family.
pub(super) fn solve(
    sep: &SeparatedIntegrals,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    let raw_g = Expr::pow(sep.dep_integrand.clone(), Expr::int(-1));
    let g = canon(&ode_ivp::flatten_negative_powers(&raw_g))?;
    let excluded = excluded_poles(&sep.dep_integrand, y);
    let symbol = Expr::Symbol(y.clone());
    if let Some((a, b)) = ode::split_linear(&g, &symbol)
        && !ode::is_zero(&a)
        && !ode::contains_symbol(&a, y)
        && !ode::contains_symbol(&b, y)
    {
        let p = Expr::mul(vec![Expr::int(-1), sep.indep_integrand.clone(), a]);
        let q = Expr::mul(vec![sep.indep_integrand.clone(), b]);
        if let Some(rhs) = ode_first::linear_rhs(&p, &q, x)? {
            return Ok(Some(ode_ivp::make_solution(
                problem,
                OdeForm::Explicit,
                ode_ivp::explicit(problem, rhs),
                vec![ode_ivp::constant()],
                Vec::new(),
                excluded,
                Completeness::SoundOnly,
            )));
        }
    }
    let Some(left) = integrate::basic(&sep.dep_integrand, y, 0)? else {
        return Ok(None);
    };
    let Some(right) = integrate::basic(&sep.indep_integrand, x, 0)? else {
        return Ok(None);
    };
    let relation = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]),
        Expr::Symbol(ode_ivp::constant()),
    );
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&relation)?,
        vec![ode_ivp::constant()],
        Vec::new(),
        excluded,
        Completeness::SoundOnly,
    )))
}

/// Builds the compositional verified step trace for `∫ h(y) dy = ∫ f(x) dx`.
pub(super) fn trace(
    sep: &SeparatedIntegrals,
    problem: &OdeProblem,
    solution: &OdeSolution,
    rule: &'static str,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    let Some(lhs) = integrate::basic(&sep.dep_integrand, y, 0)?.map(|e| log_without_abs(&e, y))
    else {
        return Ok(None);
    };
    let Some(rhs) = integrate::basic(&sep.indep_integrand, x, 0)?.map(|e| log_without_abs(&e, x))
    else {
        return Ok(None);
    };
    let detail = StepDetail::Calculations(vec![
        antideriv_line(&sep.dep_integrand, y, &lhs),
        antideriv_line(&sep.indep_integrand, x, &rhs),
    ]);
    let integrated = Expr::rel(
        RelOp::Eq,
        lhs.clone(),
        Expr::add(vec![rhs, Expr::Symbol(ode_ivp::constant())]),
    );
    let mut steps = vec![kernel_with_detail(
        rule,
        wrap(problem, integrated),
        Obligation::OdeStep {
            dependent: y.clone(),
            independent: x.clone(),
            kind: OdeStepKind::IntegrateBothSides,
        },
        Some(detail),
    )];
    if solution.form == OdeForm::Explicit && has_dep_ln(&lhs, y) {
        steps.push(kernel(
            rule,
            wrap(problem, solution.relation.clone()),
            Obligation::OdeStep {
                dependent: y.clone(),
                independent: x.clone(),
                kind: OdeStepKind::ExpLift,
            },
        ));
    }
    Ok(Some(steps))
}

/// Collects real-domain denominator restrictions (such as `y != 0` for `1/y`) from both integrands.
pub(super) fn guards(sep: &SeparatedIntegrals) -> Vec<Constraint> {
    let mut out = BTreeSet::new();
    collect_denominator_guards(&sep.dep_integrand, &mut out);
    collect_denominator_guards(&sep.indep_integrand, &mut out);
    out.into_iter().collect()
}

fn collect_denominator_guards(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(base, exponent) => {
            if ode::rat(exponent).is_some_and(|val| val.is_negative())
                && !base.free_symbols().is_empty()
            {
                out.insert(Constraint::non_zero(base.as_ref().clone()));
            }
            collect_denominator_guards(base, out);
            collect_denominator_guards(exponent, out);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_denominator_guards(item, out);
            }
        }
        _ => {}
    }
}

fn antideriv_line(integrand: &Expr, var: &SymbolId, result: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::Antideriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::integral(integrand.clone(), Some(var.clone()), None)),
        chain: vec![result.clone()],
        confidence: Confidence::Proved,
    }
}

fn collect_integral_terms(
    expr: &Expr,
    scale: Expr,
    out: &mut BTreeMap<SymbolId, Vec<Expr>>,
    first_var: &mut Option<SymbolId>,
) -> Option<()> {
    if ode::is_zero(expr) {
        return Some(());
    }
    if let Expr::Add(items) = expr {
        for item in items {
            collect_integral_terms(item, scale.clone(), out, first_var)?;
        }
        return Some(());
    }
    let (coeff, body, var) = extract_integral_factor(expr)?;
    if contains_nested_calc(&body) {
        return None;
    }
    if first_var.is_none() {
        *first_var = Some(var.clone());
    }
    let scaled = Expr::mul(vec![scale, coeff, body]);
    out.entry(var).or_default().push(scaled);
    Some(())
}

fn extract_integral_factor(expr: &Expr) -> Option<(Expr, Expr, SymbolId)> {
    match expr {
        Expr::Integral {
            body,
            var: Some(var),
            bounds: None,
        } => Some((Expr::int(1), body.as_ref().clone(), var.clone())),
        Expr::Mul(factors) => {
            let mut coeff = Vec::new();
            let mut found = None;
            for factor in factors {
                if let Expr::Integral {
                    body,
                    var: Some(var),
                    bounds: None,
                } = factor
                {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((body.as_ref().clone(), var.clone()));
                } else if factor.free_symbols().is_empty() && !contains_nested_calc(factor) {
                    coeff.push(factor.clone());
                } else {
                    return None;
                }
            }
            let (body, var) = found?;
            let factor = if coeff.is_empty() {
                Expr::int(1)
            } else {
                Expr::mul(coeff)
            };
            Some((factor, body, var))
        }
        _ => None,
    }
}

fn contains_nested_calc(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Integral { .. } | Expr::Deriv { .. } | Expr::Rel(..) | Expr::System(_)
    ) || expr.any_child(contains_nested_calc)
}

fn pick_variables(
    first: &SymbolId,
    second: &SymbolId,
    lhs_first: Option<&SymbolId>,
) -> (SymbolId, SymbolId) {
    let pair = (first.as_str(), second.as_str());
    if matches!(pair, ("x" | "t", "y")) {
        return (second.clone(), first.clone());
    }
    if matches!(pair, ("y", "x" | "t")) {
        return (first.clone(), second.clone());
    }
    if let Some(lhs) = lhs_first {
        let other = if lhs == first { second } else { first };
        if matches!(lhs.as_str(), "x" | "t") {
            return (other.clone(), lhs.clone());
        }
        return (lhs.clone(), other.clone());
    }
    (second.clone(), first.clone())
}

fn sum_terms(mut items: Vec<Expr>) -> Expr {
    if items.len() == 1 {
        items.pop().unwrap_or_else(|| Expr::int(0))
    } else {
        Expr::add(items)
    }
}

fn has_negative_lead(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => v.is_negative(),
        Expr::Rat(v) => v.is_negative(),
        Expr::Mul(items) => items.first().is_some_and(has_negative_lead),
        _ => false,
    }
}

fn excluded_poles(dep_integrand: &Expr, dep: &SymbolId) -> Vec<Expr> {
    let mut constraints = BTreeSet::new();
    collect_denominator_guards(dep_integrand, &mut constraints);
    let mut poles = Vec::new();
    for constraint in constraints {
        if let Constraint::NonZero(expr) = constraint
            && let Some(root) = ode::solve_for_symbol(&expr, dep)
            && !poles.contains(&root)
        {
            poles.push(root);
        }
    }
    poles
}

fn has_dep_ln(expr: &Expr, dep: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && args[0].free_symbols().contains(dep)
    ) || expr.any_child(|child| has_dep_ln(child, dep))
}
