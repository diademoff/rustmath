//! Textbook multi-step reasoning for definite, improper and area integrals.
//!
//! Every builder keeps the unshifted primitive in user-visible steps; any
//! endpoint-conditioning shift stays internal to the limit evaluation.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Confidence, Domain, Expr, MethodId, Obligation, RuleId, Step, StepDetail, SubProof,
    SubProofRole, SymbolId,
};

use super::integrate;
use super::kernels::{KernelOutcome, KernelStep};

/// Shared bounds, primitive and method of one definite-integral chain.
pub(crate) struct Chain<'a> {
    pub(crate) var: &'a SymbolId,
    pub(crate) body: &'a Expr,
    pub(crate) primitive: &'a Expr,
    pub(crate) method: MethodId,
    pub(crate) lower: &'a Expr,
    pub(crate) upper: &'a Expr,
}

/// Proper-definite `[F(x)]_a^b -> F(b) - F(a)` chain.
pub(crate) fn definite_outcome(chain: &Chain<'_>, value: Expr) -> KernelOutcome {
    let args = step_args(chain);
    let first = bar_step(chain, args.clone());
    let last = KernelStep {
        after: value.clone(),
        obligation: Obligation::DefiniteIntegralCheck,
        args,
        kind: Step::default_kind_for(&Obligation::DefiniteIntegralCheck),
        rule: Some("integrate_definite"),
        detail: None,
        substeps: Vec::new(),
    };
    wrap(first, Answer::Expr(value), last)
}

/// Improper integral chain with symbolic endpoint limits.
pub(crate) fn improper_outcome(
    chain: &Chain<'_>,
    witness: &Expr,
    mut last: KernelStep,
    answer: Answer,
) -> KernelOutcome {
    let difference = ftc_difference(chain);
    let first = bar_step(chain, vec![chain.primitive.clone(), difference.clone()]);
    last.rule = Some("integrate_improper");
    // The endpoint-conditioning shift is only a verifier witness, never shown.
    last.args = vec![witness.clone(), difference];
    wrap(first, answer, last)
}

/// Area chain: isolate zeros, then sum the piecewise magnitudes.
pub(crate) fn area_outcome(
    current: &Expr,
    var: &SymbolId,
    body: &Expr,
    primitive: &Expr,
    method: MethodId,
    zeros: &[Expr],
    value: Expr,
) -> KernelOutcome {
    let detail = StepDetail::SubProof(Box::new(primitive_proof(body, var, primitive, method)));
    let first = KernelStep {
        after: current.clone(),
        obligation: Obligation::ExprIdentity,
        args: zeros.to_vec(),
        kind: crate::ast::StepKind::Conclusion,
        rule: Some("area_find_zeros"),
        detail: Some(detail),
        substeps: Vec::new(),
    };
    let mut args = vec![primitive.clone()];
    args.extend(zeros.iter().cloned());
    args.push(super::steps_m3_integral::split_marker(zeros.len() + 2));
    let last = KernelStep {
        after: value.clone(),
        obligation: Obligation::AreaCheck,
        args,
        kind: Step::default_kind_for(&Obligation::AreaCheck),
        rule: Some("area_split_zeros"),
        detail: None,
        substeps: Vec::new(),
    };
    wrap(first, Answer::Expr(value), last)
}

fn wrap(first: KernelStep, answer: Answer, last: KernelStep) -> KernelOutcome {
    KernelOutcome {
        step: first,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: vec![(None, last)],
    }
}

fn step_args(chain: &Chain<'_>) -> Vec<Expr> {
    vec![chain.primitive.clone(), ftc_difference(chain)]
}

/// Evaluated difference `F(b) - F(a)` kept next to the evaluation bar in args.
fn ftc_difference(chain: &Chain<'_>) -> Expr {
    super::steps_m3_integral::ftc_bar(chain.primitive, chain.var, chain.lower, chain.upper)
        .unwrap_or_else(|| bar_expr(chain.primitive, chain.var, chain.lower, chain.upper))
}

fn bar_expr(primitive: &Expr, var: &SymbolId, lower: &Expr, upper: &Expr) -> Expr {
    Expr::eval_bar(
        primitive.clone(),
        Some(var.clone()),
        lower.clone(),
        upper.clone(),
    )
}

fn bar_step(chain: &Chain<'_>, args: Vec<Expr>) -> KernelStep {
    let bar = bar_expr(chain.primitive, chain.var, chain.lower, chain.upper);
    KernelStep {
        after: bar,
        obligation: Obligation::FtcEvalBar,
        args,
        kind: Step::default_kind_for(&Obligation::FtcEvalBar),
        rule: Some("integrate_ftc_bar"),
        detail: Some(StepDetail::SubProof(Box::new(primitive_proof(
            chain.body,
            chain.var,
            chain.primitive,
            chain.method,
        )))),
        substeps: Vec::new(),
    }
}

/// Compact verified proof that `F` is an antiderivative of the integrand.
fn primitive_proof(body: &Expr, var: &SymbolId, primitive: &Expr, method: MethodId) -> SubProof {
    let problem = Expr::integral(body.clone(), Some(var.clone()), None);
    let step = Step::conclusion(
        RuleId::new(rules::for_method(method)),
        problem.clone(),
        primitive.clone(),
        Obligation::AntiderivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::DefinitePrimitive,
        problem,
        method,
        target_vars: vec![var.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer: integrate::antiderivative_answer(primitive.clone(), var.clone()),
        confidence: Confidence::Proved,
    }
}

mod rules {
    use crate::ast::MethodId;

    /// Rule id matching the integration method that produced the primitive.
    pub(super) fn for_method(method: MethodId) -> &'static str {
        match method {
            MethodId::IntegralSubstitution => "integrate_substitution",
            MethodId::IntegralByParts => "integrate_by_parts",
            MethodId::IntegralPartialFractions => "integrate_partial_fractions",
            _ => "integrate_table",
        }
    }
}
