//! Textbook multi-step reasoning for M3 indefinite integrals.
//!
//! Each builder emits the exact verified intermediates for linearity, `u`-sub,
//! by-parts/cyclic identities and partial fractions.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Confidence, Constraint, Domain, Expr, FuncKind, MethodId, Obligation, RuleId, Step,
    StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};

use crate::canon::canon;

use super::integrate;
use super::integrate_frac;
use super::integrate_parts;
use super::integrate_trig;
use super::kernels::{KernelOutcome, KernelStep};

/// Shape of a genuine by-parts solve.
#[derive(Clone, Debug)]
pub(crate) enum PartsKind {
    Standard(Box<integrate_parts::Plan>),
    Cyclic {
        expansion: Expr,
    },
    Rewrite {
        /// Equivalent integrand after the identity.
        rewritten: Expr,
    },
}

/// Exact by-parts/cyclic/trig-rewrite trace.
#[derive(Clone, Debug)]
pub(crate) struct PartsTrace {
    /// Shape and its intermediates.
    pub(crate) kind: PartsKind,
}

/// Builds the full multi-step outcome for one indefinite-integral method.
pub(crate) fn outcome(
    method: MethodId,
    body: &Expr,
    var: &SymbolId,
    antiderivative: Expr,
) -> Result<KernelOutcome, Unsupported> {
    let steps = match method {
        MethodId::IntegralTable => {
            super::steps_m3_integral::table_steps(body, var, &antiderivative)?
        }
        MethodId::IntegralSubstitution => {
            super::steps_m3_integral::substitution_steps(body, var, &antiderivative)?
        }
        MethodId::IntegralByParts => parts_steps(body, var, &antiderivative)?,
        MethodId::IntegralPartialFractions => fraction_steps(body, var, &antiderivative)?,
        _ => Vec::new(),
    };
    Ok(finish(method, body, var, steps, antiderivative))
}

fn finish(
    method: MethodId,
    body: &Expr,
    var: &SymbolId,
    mut steps: Vec<KernelStep>,
    antiderivative: Expr,
) -> KernelOutcome {
    let answer = integrate::antiderivative_answer(antiderivative, var.clone());
    if steps.is_empty() {
        steps.push(KernelStep {
            after: answer_expr(&answer).unwrap_or_else(|| body.clone()),
            obligation: Obligation::AntiderivativeCheck,
            args: super::steps_m3_integral::method_shapes(method, body, var),
            kind: Step::default_kind_for(&Obligation::AntiderivativeCheck),
            rule: Some(rule_for(method)),
            detail: None,
            substeps: Vec::new(),
        });
    }
    let step = steps.remove(0);
    KernelOutcome {
        step,
        answer: Some(answer.clone()),
        guards: structural_guards(method, body, &answer, var),
        extra_steps: steps.into_iter().map(|item| (None, item)).collect(),
    }
}

/// Non-zero guards required by the integrand, its factored substitution form, and the derivative.
fn structural_guards(
    method: MethodId,
    body: &Expr,
    answer: &Answer,
    var: &SymbolId,
) -> Vec<Constraint> {
    let mut guards = Vec::new();
    super::deriv::structural_guards(body, &mut guards);
    if method == MethodId::IntegralSubstitution {
        collect_trig_pole_guards(body, &mut guards);
        if let Ok(prepared) = super::integrate_usub::prepare_body(body, var)
            && prepared != *body
        {
            super::deriv::structural_guards(&prepared, &mut guards);
            collect_trig_pole_guards(&prepared, &mut guards);
        }
        if let Ok(Some(trace)) = integrate::substitution_trace(body, var, 0) {
            let back = integrate::replace(&trace.reduced, &Expr::Symbol(trace.var), &trace.inner);
            super::deriv::structural_guards(&back, &mut guards);
            collect_trig_pole_guards(&back, &mut guards);
        }
    }
    let Answer::Antiderivative { expr, .. } = answer else {
        return guards;
    };
    let Ok((derivative, deriv_guards)) = super::deriv_rules::differentiate(expr, var) else {
        return guards;
    };
    guards.extend(deriv_guards);
    super::deriv::structural_guards(&derivative, &mut guards);
    guards
}

/// Adds pole guards (`cos(u) != 0`, `sin(u) != 0`, `sinh(u) != 0`) needed by `u`-sub rewriting.
fn collect_trig_pole_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Func(kind, args) => {
            if let Some(u) = args.first()
                && !u.free_symbols().is_empty()
            {
                let pole = match kind {
                    FuncKind::Tan | FuncKind::Sec => Some(FuncKind::Cos),
                    FuncKind::Cot | FuncKind::Csc => Some(FuncKind::Sin),
                    FuncKind::Coth | FuncKind::Csch => Some(FuncKind::Sinh),
                    _ => None,
                };
                if let Some(func) = pole {
                    guards.push(Constraint::non_zero(Expr::func(func, vec![u.clone()])));
                }
            }
            for arg in args {
                collect_trig_pole_guards(arg, guards);
            }
        }
        Expr::Pow(base, exp) => {
            collect_trig_pole_guards(base, guards);
            collect_trig_pole_guards(exp, guards);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_trig_pole_guards(item, guards);
            }
        }
        _ => {}
    }
}

fn answer_expr(answer: &Answer) -> Option<Expr> {
    match answer {
        Answer::Antiderivative { expr, .. } => Some(expr.clone()),
        _ => None,
    }
}

fn rule_for(method: MethodId) -> &'static str {
    match method {
        MethodId::IntegralSubstitution => "integrate_substitution",
        MethodId::IntegralByParts => "integrate_by_parts",
        MethodId::IntegralPartialFractions => "integrate_partial_fractions",
        _ => "integrate_table",
    }
}

/// Termwise sum for by-parts only when at least one term is a genuine parts term.
pub(crate) fn parts_sum(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    let expanded_storage;
    let target = if let Some(expanded) = super::integrate_expand::expand_for_integration(expr, var)?
    {
        expanded_storage = expanded;
        &expanded_storage
    } else if matches!(expr, Expr::Add(_)) {
        expr
    } else {
        return Ok(None);
    };
    let Expr::Add(items) = target else {
        return Ok(None);
    };
    let mut genuine = false;
    for item in items {
        if integrate_parts::integrate(item, var, depth + 1)?.is_some() {
            genuine = true;
            break;
        }
    }
    if !genuine {
        return Ok(None);
    }
    let mut terms = Vec::with_capacity(items.len());
    for item in items {
        let Some(term) = integrate::basic(item, var, depth + 1)? else {
            return Ok(None);
        };
        terms.push(term);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

pub(crate) fn step(
    after: Expr,
    obligation: Obligation,
    rule: &'static str,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        kind: Step::default_kind_for(&obligation),
        obligation,
        args,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(crate) fn final_step(after: Expr, rule: &'static str, args: Vec<Expr>) -> KernelStep {
    step(after, Obligation::AntiderivativeCheck, rule, args, None)
}

fn parts_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let Some(trace) = parts_trace(body, var)? else {
        if let Some(expanded) = super::integrate_expand::expand_for_integration(body, var)? {
            return Ok(vec![
                step(
                    Expr::integral(expanded.clone(), Some(var.clone()), None),
                    Obligation::IntegralStep { subst: None },
                    "integrate_linearity",
                    vec![expanded],
                    None,
                ),
                final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
            ]);
        }
        return Ok(Vec::new());
    };
    Ok(match trace.kind {
        PartsKind::Standard(plan) => vec![
            step(
                plan.expansion.clone(),
                Obligation::IntegralStep { subst: None },
                "integrate_parts_apply",
                vec![
                    plan.u.clone(),
                    plan.dv.clone(),
                    plan.v.clone(),
                    plan.du.clone(),
                ],
                Some(StepDetail::SubProof(Box::new(remainder_proof(
                    plan.product,
                    plan.tail,
                    var,
                )))),
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
        PartsKind::Cyclic { expansion } => vec![
            step(
                expansion,
                Obligation::IntegralStep { subst: None },
                "integrate_parts_apply",
                Vec::new(),
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
        PartsKind::Rewrite { rewritten } => vec![
            step(
                Expr::integral(rewritten.clone(), Some(var.clone()), None),
                Obligation::IntegralStep { subst: None },
                "integrate_trig_rewrite",
                vec![rewritten],
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
    })
}

/// Exact trace for a genuinely by-parts-solvable integrand.
pub(crate) fn parts_trace(body: &Expr, var: &SymbolId) -> Result<Option<PartsTrace>, Unsupported> {
    let merged = integrate_parts::merge_powers(body)?;
    if integrate_parts::has_constant_factor(&merged, var) {
        return Ok(None);
    }
    if integrate_trig::self_cyclic(&merged, var)?.is_some() {
        let Some(expansion) = parts_expansion(&merged, var)? else {
            return Ok(None);
        };
        return Ok(Some(PartsTrace {
            kind: PartsKind::Cyclic { expansion },
        }));
    }
    if integrate_trig::integrate(&merged, var)?.is_some() {
        let Some(rewritten) = integrate_trig::trig_rewrite(&merged, var)? else {
            return Ok(None);
        };
        return Ok(Some(PartsTrace {
            kind: PartsKind::Rewrite { rewritten },
        }));
    }
    if integrate_parts::cyclic(&merged, var)?.is_some() {
        let Some(expansion) = parts_expansion(&merged, var)? else {
            return Ok(None);
        };
        return Ok(Some(PartsTrace {
            kind: PartsKind::Cyclic { expansion },
        }));
    }
    let Some(plan) = integrate_parts::plan_parts(&merged, var, 0)? else {
        return Ok(None);
    };
    Ok(Some(PartsTrace {
        kind: PartsKind::Standard(Box::new(plan)),
    }))
}

fn parts_expansion(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    Ok(integrate_parts::plan_parts(expr, var, 0)?.map(|plan| plan.expansion))
}

fn remainder_proof(integrand: Expr, antiderivative: Expr, var: &SymbolId) -> SubProof {
    let problem = Expr::integral(integrand, Some(var.clone()), None);
    let step = Step::conclusion(
        RuleId::new("integrate_by_parts"),
        problem.clone(),
        antiderivative.clone(),
        Obligation::AntiderivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::IntegralRemainder,
        problem,
        method: MethodId::IntegralByParts,
        target_vars: vec![var.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer: integrate::antiderivative_answer(antiderivative, var.clone()),
        confidence: Confidence::Proved,
    }
}
fn fraction_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let Some(trace) = integrate_frac::trace(body, var)? else {
        return Ok(Vec::new());
    };
    if same_visible(body, &trace.integrand) {
        return Ok(Vec::new());
    }
    let detail = trace
        .system
        .map(|(problem, answer)| StepDetail::SubProof(Box::new(fraction_proof(problem, answer))));
    Ok(vec![
        step(
            Expr::integral(trace.integrand.clone(), Some(var.clone()), None),
            Obligation::IntegralStep { subst: None },
            "integrate_partial_decomp",
            vec![body.clone(), trace.integrand],
            detail,
        ),
        final_step(
            antiderivative.clone(),
            "integrate_partial_fractions",
            vec![body.clone()],
        ),
    ])
}
/// Visible equality, so a decomposition that restates the integrand is skipped.
fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}
fn fraction_proof(problem: Expr, answer: Answer) -> SubProof {
    let target_vars = match &answer {
        Answer::SystemSolution { assignments, .. } => assignments.keys().cloned().collect(),
        _ => Vec::new(),
    };
    let step = Step::conclusion(
        RuleId::new("integrate_partial_decomp"),
        problem.clone(),
        problem.clone(),
        Obligation::SystemSubstitution,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::PartialFracSystem,
        problem,
        method: MethodId::IntegralPartialFractions,
        target_vars,
        domain: Domain::real(),
        steps: vec![step],
        answer,
        confidence: Confidence::Proved,
    }
}
