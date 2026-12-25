//! M3 classification precedence: limits, derivatives, and exact trigonometric evaluation.

use crate::ast::{Expr, FuncKind, MAX_DERIV_ORDER, MethodId, Opts, SymbolId, Unsupported};
use crate::canon::canon;

use super::classifier::{Classification, ProblemKind};

/// Returns the M3 classification, or `None` when the input is not M3.
///
/// # Errors
///
/// Returns [`Unsupported`] for out-of-scope M3 forms, an over-budget derivative
/// order, or an ambiguous differentiation variable.
#[allow(clippy::too_many_lines)]
pub(super) fn classify(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    if opts.area_mode() {
        return area(input, opts);
    }
    if matches!(input, Expr::Limit { .. }) {
        return limit(input, opts);
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
        && name.as_str() == "eval_at"
    {
        if opts.deriv_order().is_some() || args.len() < 3 || args.len().is_multiple_of(2) {
            return Err(Unsupported::OutOfScope("invalid_evaluation_point"));
        }
        let first = &args[0];
        if let Expr::Deriv {
            var: Some(v),
            order,
            ..
        } = first
        {
            let [_, Expr::Symbol(x), a] = args.as_slice() else {
                return Err(Unsupported::OutOfScope("invalid_evaluation_point"));
            };
            if v != x || *order == 0 || *order > MAX_DERIV_ORDER || !a.free_symbols().is_empty() {
                return Err(Unsupported::OutOfScope("invalid_evaluation_point"));
            }
            return Ok(Some(derivative(input.clone(), v.clone(), *order)));
        }
        let Some(first_var) = super::eval_point::validate_multi_eval_at(args) else {
            return Err(Unsupported::OutOfScope("invalid_evaluation_point"));
        };
        return Ok(Some(derivative(input.clone(), first_var, 1)));
    }
    if let Expr::Func(FuncKind::Grad, args) = input {
        return gradient(input, args, opts);
    }
    if let Expr::Func(FuncKind::Taylor, args) = input {
        return taylor(input, args, opts);
    }
    if let Expr::Deriv { body, var, order } = input {
        if opts.deriv_order().is_some() {
            return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
        }
        let leibniz = *order >= 1 && super::deriv_leibniz::is_leibniz_body(body);
        if !leibniz && contains_calculus(body) {
            return Err(Unsupported::OutOfScope("calculus_pending_m3"));
        }
        let var = resolve_var(body, var.as_ref(), opts)?;
        check_order(body, &var, *order)?;
        if (*order == 1 || *order == 2)
            && matches!(body.as_ref(), Expr::Rel(crate::ast::RelOp::Eq, _, _))
        {
            return implicit_derivative(input, body, &var);
        }
        let problem = Expr::deriv(body.as_ref().clone(), Some(var.clone()), *order);
        return Ok(Some(derivative(problem, var, *order)));
    }
    if matches!(input, Expr::Integral { bounds: None, .. }) {
        return indefinite(input, opts);
    }
    if let Expr::Integral {
        bounds: Some(_), ..
    } = input
    {
        return definite(input, opts);
    }
    if matches!(input, Expr::EvalBar { .. }) {
        return eval_bar(input, opts);
    }
    if let Some(order) = opts.deriv_order() {
        if contains_calculus(input) {
            return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
        }
        if matches!(input, Expr::Rel(_, _, _) | Expr::System(_)) {
            return Err(Unsupported::OutOfScope("calculus_pending_m3"));
        }
        let var = resolve_var(input, None, opts)?;
        check_order(input, &var, order)?;
        let problem = Expr::deriv(input.clone(), Some(var.clone()), order);
        return Ok(Some(derivative(problem, var, order)));
    }
    if super::definite_embed::is_embedded_definite(input) {
        let var =
            super::definite_embed::first_embedded_var(input).unwrap_or_else(|| SymbolId::new("x"));
        return Ok(Some(Classification {
            problem: input.clone(),
            kind: ProblemKind::DefiniteIntegral { var },
            target: None,
            target_vars: Vec::new(),
        }));
    }
    if contains_calculus(input) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    if opts
        .system_vars()
        .is_some_and(|vars| super::systems_param_cramer::trig_linear(input, vars))
        || (opts.system_vars().is_none()
            && super::systems_param_cramer::trig_linear_unknowns(input).is_some())
    {
        return Ok(None);
    }
    if contains_transcendental(input) {
        if let Some(classification) = super::m3_trig_eq::classify(input, opts)? {
            return Ok(Some(classification));
        }
        return match input {
            Expr::Rel(_, _, _) => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
            Expr::System(_) => Err(Unsupported::OutOfScope("calculus_pending_m3")),
            _ => Ok(Some(Classification {
                problem: input.clone(),
                kind: ProblemKind::TrigExpr,
                target: None,
                target_vars: Vec::new(),
            })),
        };
    }
    Ok(None)
}

fn limit(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    let Expr::Limit {
        body,
        var,
        point,
        dir,
    } = input
    else {
        return Ok(None);
    };
    if opts.deriv_order().is_some() {
        return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
    }
    if contains_calculus(body) || contains_calculus(point) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let var = resolve_var(body, var.as_ref(), opts)?;
    let problem = Expr::limit(
        super::limits_helpers::flatten_powers(body),
        Some(var.clone()),
        point.as_ref().clone(),
        *dir,
    );
    Ok(Some(Classification {
        problem,
        kind: ProblemKind::Limit { var: var.clone() },
        target: Some(var),
        target_vars: Vec::new(),
    }))
}

fn derivative(problem: Expr, var: SymbolId, order: u8) -> Classification {
    Classification {
        problem,
        kind: ProblemKind::Derivative {
            var: var.clone(),
            order,
        },
        target: Some(var.clone()),
        target_vars: vec![var],
    }
}

fn implicit_derivative(
    input: &Expr,
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<Classification>, Unsupported> {
    let _dependent = super::m3_deriv_implicit::dependent_variable(body, var)?;
    Ok(Some(Classification {
        problem: input.clone(),
        kind: ProblemKind::ImplicitDerivative { var: var.clone() },
        target: Some(var.clone()),
        target_vars: vec![var.clone()],
    }))
}

fn gradient(
    input: &Expr,
    args: &[Expr],
    _opts: &Opts,
) -> Result<Option<Classification>, Unsupported> {
    let Some(function) = args.first() else {
        return Err(Unsupported::OutOfScope("gradient_arity"));
    };
    let mut vars = Vec::new();
    for arg in &args[1..] {
        let Expr::Symbol(name) = arg else {
            return Err(Unsupported::OutOfScope("gradient_requires_variables"));
        };
        vars.push(name.clone());
    }
    if vars.is_empty() || function.free_symbols().is_empty() {
        return Err(Unsupported::OutOfScope("gradient_arity"));
    }
    Ok(Some(Classification {
        problem: input.clone(),
        kind: ProblemKind::Gradient { vars: vars.clone() },
        target: vars.first().cloned(),
        target_vars: vars,
    }))
}

fn taylor(
    input: &Expr,
    args: &[Expr],
    _opts: &Opts,
) -> Result<Option<Classification>, Unsupported> {
    let [_function, Expr::Symbol(var), _point, Expr::Int(order)] = args else {
        return Err(Unsupported::OutOfScope(
            "taylor_requires_function_variable_order",
        ));
    };
    let Some(degree) = order.to_i64() else {
        return Err(Unsupported::OutOfScope("taylor_order_budget"));
    };
    if degree < 0
        || usize::try_from(degree).map_or(true, |value| value > super::taylor::MAX_TAYLOR_ORDER)
    {
        return Err(Unsupported::OutOfScope("taylor_order_budget"));
    }
    Ok(Some(Classification {
        problem: input.clone(),
        kind: ProblemKind::TaylorExpansion { var: var.clone() },
        target: Some(var.clone()),
        target_vars: vec![var.clone()],
    }))
}

fn indefinite(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    let Expr::Integral {
        body,
        var,
        bounds: None,
    } = input
    else {
        return Ok(None);
    };
    if opts.deriv_order().is_some() {
        return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
    }
    if contains_calculus(body) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let var = resolve_var(body, var.as_ref(), opts)?;
    let problem = canon(&Expr::integral(
        body.as_ref().clone(),
        Some(var.clone()),
        None,
    ))?;
    Ok(Some(Classification {
        problem,
        kind: ProblemKind::IndefiniteIntegral { var: var.clone() },
        target: Some(var.clone()),
        target_vars: vec![var],
    }))
}

fn definite(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    if opts.deriv_order().is_some() {
        return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
    }
    bounded_integral(input, opts, false)
}

fn eval_bar(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    let Expr::EvalBar {
        body,
        var,
        lower,
        upper,
    } = input
    else {
        return Ok(None);
    };
    if opts.deriv_order().is_some() {
        return Err(Unsupported::OutOfScope("conflicting_deriv_order"));
    }
    if contains_calculus(body) || contains_calculus(lower) || contains_calculus(upper) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let var = resolve_var(body, var.as_ref(), opts)?;
    let problem = Expr::eval_bar(
        canon(body)?,
        Some(var.clone()),
        lower.as_ref().clone(),
        upper.as_ref().clone(),
    );
    Ok(Some(Classification {
        problem,
        kind: ProblemKind::EvalBar { var: var.clone() },
        target: Some(var),
        target_vars: Vec::new(),
    }))
}

fn area(input: &Expr, opts: &Opts) -> Result<Option<Classification>, Unsupported> {
    if opts
        .method()
        .is_some_and(|method| method != MethodId::AreaSplitZeros)
    {
        return Err(Unsupported::OutOfScope("conflicting_area_method"));
    }
    if !matches!(
        input,
        Expr::Integral {
            bounds: Some(_),
            ..
        }
    ) {
        return Err(Unsupported::OutOfScope("area_requires_definite_integral"));
    }
    bounded_integral(input, opts, true)
}

fn bounded_integral(
    input: &Expr,
    opts: &Opts,
    area_mode: bool,
) -> Result<Option<Classification>, Unsupported> {
    if !area_mode && let Some(var) = super::definite_iterated::variable_region(input) {
        if opts.allow_complex() {
            return Err(Unsupported::OutOfScope("iterated_real_region_required"));
        }
        // Keep the original bounds in the proof, including their domains.
        return Ok(Some(Classification {
            problem: input.clone(),
            kind: ProblemKind::DefiniteIntegral { var: var.clone() },
            target: Some(var),
            target_vars: Vec::new(),
        }));
    }
    let reduced = super::definite::reduce_iterated(input, opts.target_var())?;
    let problem = reduced.as_ref().unwrap_or(input);
    let Expr::Integral {
        body,
        var,
        bounds: Some((lower, upper)),
    } = problem
    else {
        return Ok(None);
    };
    if contains_calculus(body) || contains_calculus(lower) || contains_calculus(upper) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let var = resolve_var(body, var.as_ref(), opts)?;
    let extra = body.free_symbols().into_iter().any(|sym| sym != var)
        || !lower.free_symbols().is_empty()
        || !upper.free_symbols().is_empty();
    if extra {
        return Err(Unsupported::OutOfScope(
            "parameterized_integrand_pole_undecidable",
        ));
    }
    let problem = canon(&Expr::integral(
        body.as_ref().clone(),
        Some(var.clone()),
        Some((lower.as_ref().clone(), upper.as_ref().clone())),
    ))?;
    let kind = if area_mode {
        ProblemKind::AreaUnderCurve { var: var.clone() }
    } else {
        ProblemKind::DefiniteIntegral { var: var.clone() }
    };
    Ok(Some(Classification {
        problem,
        kind,
        target: Some(var),
        target_vars: Vec::new(),
    }))
}

fn check_order(body: &Expr, var: &SymbolId, order: u8) -> Result<(), Unsupported> {
    if order <= MAX_DERIV_ORDER || super::deriv_leibniz_order::supports(body, var, order) {
        Ok(())
    } else {
        Err(Unsupported::OutOfScope("deriv_order_budget"))
    }
}

/// Resolves the differentiation variable per the M3 truth table.
fn resolve_var(
    body: &Expr,
    explicit: Option<&SymbolId>,
    opts: &Opts,
) -> Result<SymbolId, Unsupported> {
    if let Some(var) = explicit {
        return Ok(var.clone());
    }
    if let Some(var) = opts.target_var() {
        return Ok(var.clone());
    }
    let mut symbols = body.free_symbols();
    if symbols.len() == 1
        && let Some(var) = symbols.pop_first()
    {
        return Ok(var);
    }
    if symbols.is_empty() {
        return Ok(SymbolId::new("x"));
    }
    Err(Unsupported::NeedsAssumption {
        reason: "multiple_variables_specify_target",
        symbols: symbols.into_iter().collect(),
    })
}

fn contains_calculus(expr: &Expr) -> bool {
    match expr {
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            true
        }
        Expr::Pow(base, exponent) => contains_calculus(base) || contains_calculus(exponent),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            items.iter().any(contains_calculus)
        }
        Expr::Func(_, args) => args.iter().any(contains_calculus),
        Expr::Rel(_, left, right) => contains_calculus(left) || contains_calculus(right),
        _ => false,
    }
}

pub(super) fn contains_transcendental(expr: &Expr) -> bool {
    match expr {
        Expr::Func(kind, _) if is_transcendental(*kind) => true,
        Expr::Pow(base, exponent) => {
            contains_transcendental(base) || contains_transcendental(exponent)
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            items.iter().any(contains_transcendental)
        }
        Expr::Func(_, args) => args.iter().any(contains_transcendental),
        Expr::Rel(_, left, right) => {
            contains_transcendental(left) || contains_transcendental(right)
        }
        _ => false,
    }
}

fn is_transcendental(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
            | FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Asec
            | FuncKind::Acsc
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Coth
            | FuncKind::Sech
            | FuncKind::Csch
            | FuncKind::Asinh
            | FuncKind::Acosh
            | FuncKind::Atanh
            | FuncKind::Acoth
            | FuncKind::Asech
            | FuncKind::Acsch
            | FuncKind::Sign
    )
}
