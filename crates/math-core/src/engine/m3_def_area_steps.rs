//! Textbook multi-step reasoning for definite, improper and area integrals.
//!
//! Every builder keeps the unshifted primitive in user-visible steps; any
//! endpoint-conditioning shift stays internal to the limit evaluation.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Domain, Expr, FuncKind, MethodId, Obligation, Opts,
    RelOp, RuleId, Step, StepDetail, SubProof, SubProofRole, SymbolId,
};

use super::eval_chain;
use super::integrate;
use super::kernels::{KernelOutcome, KernelStep};
use super::limits_helpers;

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
#[allow(clippy::too_many_arguments)]
pub(crate) fn area_outcome(
    current: &Expr,
    var: &SymbolId,
    body: &Expr,
    primitive: &Expr,
    method: MethodId,
    lower: &Expr,
    upper: &Expr,
    zeros: &[Expr],
    value: Expr,
) -> KernelOutcome {
    let chain = Chain {
        var,
        body,
        primitive,
        method,
        lower,
        upper,
    };
    let mut rest = Vec::with_capacity(2);
    let first = area_intro_step(current, &chain, zeros, &mut rest);
    let mut args = vec![primitive.clone()];
    args.extend(zeros.iter().cloned());
    args.push(super::steps_m3_integral::split_marker(zeros.len() + 2));
    rest.push(KernelStep {
        after: value.clone(),
        obligation: Obligation::AreaCheck,
        args,
        kind: Step::default_kind_for(&Obligation::AreaCheck),
        rule: Some(if zeros.is_empty() {
            "area_no_split"
        } else {
            "area_split_zeros"
        }),
        detail: area_calculations(primitive, var, lower, upper, zeros, &value),
        substeps: Vec::new(),
    });
    wrap_chain(first, Answer::Expr(value), rest)
}

/// Explicit `|F(b) - F(a)|` evaluation of every zero-split subinterval.
fn area_calculations(
    primitive: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    zeros: &[Expr],
    value: &Expr,
) -> Option<StepDetail> {
    let (start, end) = super::area::ordered(lower, upper);
    let mut points = vec![start.clone()];
    points.extend(zeros.iter().cloned());
    points.push(end.clone());
    let mut lines = Vec::new();
    let mut magnitudes = Vec::new();
    for pair in points.windows(2) {
        let magnitude = super::area::piece_magnitude(primitive, var, &pair[0], &pair[1])?;
        let signed = Expr::add(vec![
            limits_helpers::substitute(primitive, var, &pair[1]),
            Expr::mul(vec![
                Expr::int(-1),
                limits_helpers::substitute(primitive, var, &pair[0]),
            ]),
        ]);
        let exact = if arithmetic_only(&signed) {
            signed
        } else {
            crate::canon::canon(&signed).ok()?
        };
        let head = if canon_equals(&exact, &magnitude) {
            exact
        } else if crate::canon::surd::QuadSurd::try_from_expr(&exact)
            .ok()
            .flatten()
            .is_some()
        {
            Expr::func(FuncKind::Abs, vec![exact])
        } else {
            Expr::mul(vec![Expr::int(-1), exact])
        };
        if head != magnitude {
            lines.push(expr_line(vec![head, magnitude.clone()], var));
        }
        magnitudes.push(magnitude);
    }
    if magnitudes.len() > 1 {
        lines.push(expr_line(vec![Expr::add(magnitudes), value.clone()], var));
    }
    (!lines.is_empty()).then_some(StepDetail::Calculations(lines))
}

fn canon_equals(left: &Expr, right: &Expr) -> bool {
    crate::canon::canon(left).ok() == crate::canon::canon(right).ok()
}

fn expr_line(chain: Vec<Expr>, var: &SymbolId) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: Some(var.clone()),
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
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
    wrap_chain(first, answer, vec![last])
}

fn wrap_chain(first: KernelStep, answer: Answer, rest: Vec<KernelStep>) -> KernelOutcome {
    KernelOutcome {
        step: first,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: rest.into_iter().map(|step| (None, step)).collect(),
    }
}

fn step_args(chain: &Chain<'_>) -> Vec<Expr> {
    vec![chain.primitive.clone(), ftc_difference(chain)]
}

/// Stepwise arithmetic evaluation of `F(b) - F(a)` down to the value.
fn evaluation_detail(chain: &Chain<'_>, value: &Expr) -> Option<StepDetail> {
    let difference = ftc_difference(chain);
    let items = if arithmetic_only(&difference) {
        eval_chain::arith_eval_chain(&difference, value)
    } else if closed_endpoint(&difference) {
        constant_terms(&difference, value)?
    } else {
        return None;
    };
    (items.len() >= 2).then(|| {
        StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: Some(chain.var.clone()),
            formula: None,
            chain: items,
            confidence: Confidence::Proved,
        }])
    })
}

/// True for endpoint values built from constants the verifier reduces exactly.
fn closed_endpoint(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => true,
        Expr::Pow(base, exponent) => closed_endpoint(base) && closed_endpoint(exponent),
        Expr::Mul(items) | Expr::Add(items) => items.iter().all(closed_endpoint),
        Expr::Func(kind, args) => {
            matches!(
                kind,
                FuncKind::Sqrt
                    | FuncKind::Abs
                    | FuncKind::Ln
                    | FuncKind::Log10
                    | FuncKind::Log
                    | FuncKind::Sin
                    | FuncKind::Cos
                    | FuncKind::Tan
                    | FuncKind::Sinh
                    | FuncKind::Cosh
                    | FuncKind::Tanh
            ) && matches!(args.len(), 1..=2)
                && args.iter().all(closed_endpoint)
        }
        _ => false,
    }
}

/// `F(b) - F(a) -> simplified terms -> value` for closed-form endpoints.
fn constant_terms(difference: &Expr, value: &Expr) -> Option<Vec<Expr>> {
    let simplified = crate::canon::canon(difference).ok()?;
    if crate::canon::canon(&simplified).ok()? != crate::canon::canon(value).ok()? {
        return None;
    }
    let mut items = vec![difference.clone()];
    if simplified != *value
        && crate::display_ast::expr_to_display(&simplified)
            != crate::display_ast::expr_to_display(difference)
    {
        items.push(simplified);
    }
    if items.last() != Some(value) {
        items.push(value.clone());
    }
    Some(items)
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
pub(super) fn primitive_proof(
    body: &Expr,
    var: &SymbolId,
    primitive: &Expr,
    method: MethodId,
) -> SubProof {
    let problem = Expr::integral(body.clone(), Some(var.clone()), None);
    let step = Step::conclusion(
        RuleId::new(rules::for_method(method)),
        problem.clone(),
        primitive.clone(),
        Obligation::AntiderivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    let mut domain = Domain::real();
    let mut guards = Vec::new();
    super::deriv::structural_guards(body, &mut guards);
    super::deriv::structural_guards(primitive, &mut guards);
    super::m2_domain::collect_pow_guards(body, &mut guards);
    super::m2_domain::collect_pow_guards(primitive, &mut guards);
    for guard in guards {
        domain.insert(guard);
    }
    SubProof {
        role: SubProofRole::DefinitePrimitive,
        problem,
        method,
        target_vars: vec![var.clone()],
        domain,
        steps: vec![step],
        answer: integrate::antiderivative_answer(primitive.clone(), var.clone()),
        confidence: Confidence::Proved,
    }
}

/// First step of an area walkthrough: zero check + primitive bar when unsplit, or primitive subproof.
fn area_intro_step(
    current: &Expr,
    chain: &Chain<'_>,
    zeros: &[Expr],
    rest: &mut Vec<KernelStep>,
) -> KernelStep {
    if zeros.is_empty() {
        if crate::poly::unipoly::affine_radical(chain.body, chain.var).is_none()
            && let Some(zero_detail) = area_zero_check_detail(chain.body, chain.var)
        {
            rest.push(bar_step(chain, step_args(chain)));
            return KernelStep {
                after: current.clone(),
                obligation: Obligation::ExprIdentity,
                args: Vec::new(),
                kind: crate::ast::StepKind::Conclusion,
                rule: Some("area_find_zeros"),
                detail: Some(zero_detail),
                substeps: Vec::new(),
            };
        }
        return bar_step(chain, step_args(chain));
    }
    if has_bound_domain_guard(chain.body, chain.var) {
        return bar_step(chain, step_args(chain));
    }
    KernelStep {
        after: current.clone(),
        obligation: Obligation::ExprIdentity,
        args: zeros.to_vec(),
        kind: crate::ast::StepKind::Conclusion,
        rule: Some("area_find_zeros"),
        detail: Some(StepDetail::SubProof(Box::new(primitive_proof(
            chain.body,
            chain.var,
            chain.primitive,
            chain.method,
        )))),
        substeps: Vec::new(),
    }
}

fn has_bound_domain_guard(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            (base.free_symbols().contains(var)
                && crate::canon::eval::as_rat(exp)
                    .is_some_and(|r| !r.is_integer() || r.is_negative()))
                || has_bound_domain_guard(base, var)
                || has_bound_domain_guard(exp, var)
        }
        Expr::Func(
            FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Ln
            | FuncKind::Log
            | FuncKind::Log10
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) => args.iter().any(|a| a.free_symbols().contains(var)),
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().any(|i| has_bound_domain_guard(i, var))
        }
        _ => false,
    }
}

/// Lists the solved boundary/exterior zeros of `body = 0` when no interior split occurs.
fn area_zero_check_detail(body: &Expr, var: &SymbolId) -> Option<StepDetail> {
    let eq = Expr::rel(RelOp::Eq, body.clone(), Expr::int(0));
    let sol = crate::engine::solve(&eq, &Opts::new().with_target_var(var.clone())).ok()?;
    if !sol.domain.constraints.is_empty() {
        return None;
    }
    let Answer::RootSet { roots, .. } = sol.answer else {
        return None;
    };
    if roots.is_empty() || roots.len() > 4 {
        return None;
    }
    let lines = roots
        .into_iter()
        .enumerate()
        .map(|(idx, root)| CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new(format!("x_{}", idx + 1)))),
            var: None,
            formula: None,
            chain: vec![root.expr],
            confidence: Confidence::Proved,
        })
        .collect();
    Some(StepDetail::Calculations(lines))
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
