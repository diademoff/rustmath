//! Function study: domain, intercepts, parity, asymptotes, extrema and samples.
#![allow(clippy::possible_missing_else, clippy::type_complexity)]
use super::classifier::{Classification, ProblemKind};
use super::functions_asym::{asymptotes, collect_breaks, feature_values};
use super::functions_domain::{collect_domain, in_domain, minus_one};
use super::functions_extrema::{
    derivative_numerators, extrema, inflections, rational_points, value_at, verifier_constant_shape,
};
use super::graph_sample;
use super::ineq_roots::roots_of;
use super::kernels::KernelOutcome;
use super::m4_complex_steps::assemble;
use super::m4_series_conic_steps::{conclusion, derivative_detail};
use crate::ast::{
    AnalysisMode, Answer, Domain, Expr, FuncKind, FunctionAnalysis, MethodId, Obligation, Opts,
    Parity, PhaseId, RelOp, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeSet;

fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}

/// Routes function-study inputs selected by `--analyze` or `function_analyze`.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let mode = opts.analysis_mode() == Some(AnalysisMode::FunctionProperties);
    let forced = opts.method() == Some(MethodId::FunctionAnalyze);
    if !mode && !forced {
        return None;
    }
    if opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("area_m4_conflict")));
    }
    if opts.deriv_order().is_some() {
        return Some(Err(Unsupported::OutOfScope("deriv_order_m4_conflict")));
    }
    match parse_function(input, opts.target_var()) {
        Ok(Some((_, var))) => Some(Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::M4Direct(MethodId::FunctionAnalyze),
            target_vars: vec![var.clone()],
            target: Some(var),
        })),
        Ok(None) if forced => Some(Err(Unsupported::OutOfScope("method_problem_mismatch"))),
        Ok(None) => None,
        Err(error) => Some(Err(error)),
    }
}

fn parse_function(
    input: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<(Expr, SymbolId)>, Unsupported> {
    let function = match input {
        Expr::Rel(RelOp::Eq, left, right) => {
            if matches!(left.as_ref(), Expr::Symbol(_))
                && !matches!(right.as_ref(), Expr::Symbol(_))
            {
                right.as_ref().clone()
            } else if matches!(right.as_ref(), Expr::Symbol(_))
                && !matches!(left.as_ref(), Expr::Symbol(_))
            {
                left.as_ref().clone()
            } else {
                return Ok(None);
            }
        }
        Expr::Symbol(_) | Expr::Rel(..) | Expr::System(_) => return Ok(None),
        other => other.clone(),
    };
    let symbols = function.free_symbols();
    if symbols.len() != 1 {
        return Ok(None);
    }
    let unique = symbols.into_iter().next();
    // A `y = f(x)` equation may be requested with `y` as the target, but the
    // free variable of the stripped right-hand side is `x`.
    let var = target
        .cloned()
        .filter(|name| function.free_symbols().contains(name))
        .or(unique);
    let Some(var) = var else {
        return Ok(None);
    };
    if !function.free_symbols().contains(&var) || function.free_symbols().len() != 1 {
        return Ok(None);
    }
    Ok(Some((function, var)))
}

fn sorted_values(mut values: Vec<Expr>) -> Vec<Expr> {
    for value in &mut values {
        if let Ok(canonical) = crate::canon::canon(value) {
            *value = canonical;
        }
    }
    values.sort();
    values.dedup();
    values
}

pub(super) fn roots_from_poly(poly: &UniPoly) -> Result<Vec<Expr>, Unsupported> {
    let mut values = roots_of(poly)?
        .into_iter()
        .map(|value| value.to_expr())
        .collect::<Vec<_>>();
    values.sort();
    values.dedup();
    Ok(values)
}

pub(super) fn zeros(expr: &Expr, var: &SymbolId) -> Result<Vec<Expr>, Unsupported> {
    if let Some(form) = extract_rational(expr, var)? {
        return roots_from_poly(&form.numer);
    }
    let mut values = Vec::new();
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            values = zeros(&args[0], var)?;
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            values = zeros(&minus_one(args[0].clone()), var)?;
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            values = zeros(&minus_one(args[0].clone()), var)?;
        }
        Expr::Func(FuncKind::Sin | FuncKind::Tan, args)
            if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
        {
            values.push(Expr::int(0));
        }
        Expr::Mul(items) => {
            for item in items {
                if matches!(item, Expr::Pow(_, exponent) if is_negative_exponent(exponent)) {
                    continue;
                }
                values.extend(zeros(item, var)?);
            }
        }
        _ => {}
    }
    Ok(sorted_values(values))
}

pub(super) fn is_negative_exponent(exponent: &Expr) -> bool {
    matches!(exponent, Expr::Int(value) if value.is_negative())
        || matches!(exponent, Expr::Rat(value) if value.is_negative())
}

fn filtered_roots(expr: &Expr, var: &SymbolId, domain: &Domain) -> Result<Vec<Expr>, Unsupported> {
    Ok(zeros(expr, var)?
        .into_iter()
        .filter(|root| in_domain(domain, var, root))
        .collect())
}

fn rational_form(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    let form = extract_rational(expr, var).ok().flatten()?;
    Some((form.numer, form.denom))
}

fn forms_equal(left: &(UniPoly, UniPoly), right: &(UniPoly, UniPoly)) -> bool {
    left.0 == right.0 && left.1 == right.1
}

fn forms_opposite(left: &(UniPoly, UniPoly), right: &(UniPoly, UniPoly)) -> bool {
    matches!(right.0.checked_neg(), Ok(negated) if negated == left.0) && left.1 == right.1
}

fn contains_transcendental(expr: &Expr) -> bool {
    match expr {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan,
            _,
        ) => true,
        other => other.any_child(contains_transcendental),
    }
}

fn parity(function: &Expr, var: &SymbolId) -> Result<Parity, Unsupported> {
    let reflected = super::ode::substitute(function, var, &neg(Expr::Symbol(var.clone())));
    if let (Some(base), Some(flipped)) =
        (rational_form(function, var), rational_form(&reflected, var))
    {
        if forms_equal(&flipped, &base) {
            return Ok(Parity::Even);
        }
        if forms_opposite(&flipped, &base) {
            return Ok(Parity::Odd);
        }
        return Ok(Parity::Neither);
    }
    if contains_transcendental(function) {
        return Ok(Parity::Neither);
    }
    let reflected = crate::canon::canon(&reflected)?;
    let base = crate::canon::canon(function)?;
    let inverted = crate::canon::canon(&neg(base.clone()))?;
    if reflected == base {
        Ok(Parity::Even)
    } else if reflected == inverted {
        Ok(Parity::Odd)
    } else {
        Ok(Parity::Neither)
    }
}

fn analysis(function: &Expr, var: &SymbolId) -> Result<FunctionAnalysis, Unsupported> {
    let mut domain = Domain::real();
    let mut guards = BTreeSet::new();
    collect_domain(function, &mut guards);
    for guard in guards {
        domain.insert(guard);
    }
    let (asymptotes, poles) = asymptotes(function, var)?;
    let pole_points = poles.iter().map(QuadSurd::to_expr).collect::<Vec<_>>();
    let x_intercepts = filtered_roots(function, var, &domain)?
        .into_iter()
        .filter(|root| verifier_constant_shape(&super::ode::substitute(function, var, root)))
        .collect::<Vec<Expr>>();
    let at_zero = super::ode::substitute(function, var, &Expr::int(0));
    let y_intercept = if in_domain(&domain, var, &Expr::int(0)) && verifier_constant_shape(&at_zero)
    {
        value_at(function, var, &Expr::int(0)).map(|value| value.to_expr())
    } else {
        None
    };
    let (critical_points, inflection_points, extrema) =
        derivative_features(function, var, &domain, &poles, &pole_points)?;
    let mut features = feature_values(&x_intercepts);
    features.extend(feature_values(&critical_points));
    features.extend(feature_values(&inflection_points));
    let mut breaks = poles.clone();
    collect_breaks(function, var, &mut breaks)?;
    breaks.sort();
    breaks.dedup();
    let graph_samples = graph_sample::samples(function, var, &features, &breaks);
    Ok(FunctionAnalysis {
        var: var.clone(),
        domain,
        x_intercepts,
        y_intercept,
        parity: parity(function, var)?,
        asymptotes,
        critical_points,
        extrema,
        inflection_points,
        graph_samples,
    })
}

fn derivative_features(
    function: &Expr,
    var: &SymbolId,
    domain: &Domain,
    poles: &[QuadSurd],
    pole_points: &[Expr],
) -> Result<(Vec<Expr>, Vec<Expr>, Vec<crate::ast::Extremum>), Unsupported> {
    if let Some(form) = extract_rational(function, var)? {
        let (first, second) = derivative_numerators(&form)?;
        return rational_points(&first, &second, &form.denom, function, var, domain, poles);
    }
    let first = super::deriv_rules::differentiate(function, var)?.0;
    let second = super::deriv_rules::differentiate(&first, var)?.0;
    let critical = filtered_roots(&first, var, domain)?;
    let second_roots = filtered_roots(&second, var, domain)?;
    let mut critical_neighbors = critical.clone();
    critical_neighbors.extend(pole_points.iter().cloned());
    let mut second_neighbors = second_roots.clone();
    second_neighbors.extend(pole_points.iter().cloned());
    let inflections = inflections(&second, var, second_roots, &second_neighbors);
    let extrema = extrema(
        function,
        &first,
        &second,
        var,
        &critical,
        &critical_neighbors,
    );
    Ok((critical, inflections, extrema))
}

fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((function, var)) = parse_function(problem, None)? else {
        return Ok(None);
    };
    let result = analysis(&function, &var)?;
    let detail = derivative_detail(&function, &var);
    let step = conclusion(
        problem.clone(),
        Obligation::FunctionAnalysisCheck,
        detail,
        "func_analyze_properties",
    );
    Ok(assemble(vec![step], Some(Answer::FunctionAnalysis(result))))
}

/// Ordered phases for function analysis.
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    (method == MethodId::FunctionAnalyze).then_some(&[PhaseId::FuncStudyProperty])
}

/// Dispatches the function-study plan phase.
pub(super) fn phase(
    phase: PhaseId,
    method: MethodId,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::FuncStudyProperty if method == MethodId::FunctionAnalyze => solve_kernel(problem),
        _ => Ok(None),
    }
}

/// Dispatches the function-analysis YAML kernel by name.
pub(super) fn named_kernel(
    name: &str,
    problem: &Expr,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
    (name == "func_analyze_properties").then(|| solve_kernel(problem))
}
