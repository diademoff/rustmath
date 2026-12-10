//! Textbook multi-step reasoning for definite, improper and area integrals.
//!
//! Every builder keeps the unshifted primitive in user-visible steps; any
//! endpoint-conditioning shift stays internal to the limit evaluation.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Domain, Expr, FuncKind, MethodId, Obligation, RuleId,
    Step, StepDetail, SubProof, SubProofRole, SymbolId,
};

use super::eval_chain;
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
    let detail = evaluation_detail(chain, &value);
    let last = KernelStep {
        after: value.clone(),
        obligation: Obligation::DefiniteIntegralCheck,
        args,
        kind: Step::default_kind_for(&Obligation::DefiniteIntegralCheck),
        rule: Some("integrate_definite"),
        detail,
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

/// Piecewise definite integral of `rest(x) + c * |p(x)|` split at zeros of `p`.
pub(crate) fn definite_abs_outcome(
    current: &Expr,
    var: &SymbolId,
    abs_expr: &Expr,
    abs_primitive: &Expr,
    zeros: &[Expr],
    piece_values: Vec<Expr>,
    value: Expr,
) -> KernelOutcome {
    let detail = StepDetail::SubProof(Box::new(primitive_proof(
        abs_expr,
        var,
        abs_primitive,
        MethodId::IntegralTable,
    )));
    let first = KernelStep {
        after: current.clone(),
        obligation: Obligation::ExprIdentity,
        args: zeros.to_vec(),
        kind: crate::ast::StepKind::Conclusion,
        rule: Some("area_find_zeros"),
        detail: Some(detail),
        substeps: Vec::new(),
    };
    let sum_detail = (piece_values.len() >= 2).then(|| {
        let sum_expr = Expr::add(piece_values.clone());
        let mut chain = vec![sum_expr.clone()];
        if sum_expr != value {
            chain.push(value.clone());
        }
        StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: Some(var.clone()),
            formula: None,
            chain,
            confidence: Confidence::Proved,
        }])
    });
    let last = KernelStep {
        after: value.clone(),
        obligation: Obligation::DefiniteIntegralCheck,
        args: vec![abs_primitive.clone()],
        kind: Step::default_kind_for(&Obligation::DefiniteIntegralCheck),
        rule: Some("integrate_definite"),
        detail: sum_detail,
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

/// Stepwise arithmetic evaluation of `F(b) - F(a)` down to the value.
fn evaluation_detail(chain: &Chain<'_>, value: &Expr) -> Option<StepDetail> {
    let difference = ftc_difference(chain);
    if !arithmetic_only(&difference) {
        return None;
    }
    let eval_chain = eval_chain::arith_eval_chain(&difference, value);
    (eval_chain.len() >= 2).then(|| {
        StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: Some(chain.var.clone()),
            formula: None,
            chain: eval_chain,
            confidence: Confidence::Proved,
        }])
    })
}

/// True when the tree is built only from exact arithmetic and square roots.
fn arithmetic_only(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Pow(base, exponent) => arithmetic_only(base) && arithmetic_only(exponent),
        Expr::Mul(items) | Expr::Add(items) => items.iter().all(arithmetic_only),
        Expr::Func(FuncKind::Sqrt, args) => args.len() == 1 && arithmetic_only(&args[0]),
        _ => false,
    }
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
