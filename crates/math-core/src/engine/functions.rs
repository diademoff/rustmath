//! Function study: domain, intercepts, parity, asymptotes, extrema and samples.
#![allow(clippy::possible_missing_else, clippy::type_complexity)]
use super::classifier::{Classification, ProblemKind};
use super::functions_asym::{asymptotes, collect_breaks, feature_values};
use super::functions_domain::{collect_domain, in_domain, log_zeros};
use super::functions_extrema::{
    derivative_numerators, extrema, inflections, rational_points, value_at,
};
use super::graph_sample;
use super::ineq_roots::roots_of;
use super::kernels::KernelOutcome;
use crate::ast::{
    AnalysisMode, Domain, Expr, FuncKind, FunctionAnalysis, MethodId, Opts, Parity, PhaseId, RelOp,
    SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeSet;

fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}

/// Routes function-study inputs selected by `--analyze`, `function_analyze`,
/// or an unambiguous explicit function definition `y = f(x)`.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let mode = opts.analysis_mode() == Some(AnalysisMode::FunctionProperties);
    let forced = opts.method() == Some(MethodId::FunctionAnalyze);
    if !mode && !forced && !super::functions_domain::is_implicit_y_function(input, opts) {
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
        Expr::Func(FuncKind::Sqrt | FuncKind::Abs, args) if args.len() == 1 => {
            values = zeros(&args[0], var)?;
        }
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && matches!(&args[0], Expr::Int(v) if v.to_i64().is_some_and(|d| d >= 2)) =>
        {
            values = zeros(&args[1], var)?;
        }
        Expr::Pow(base, exponent) if is_positive_exponent(exponent) => {
            values = zeros(base, var)?;
        }
        Expr::Func(FuncKind::Asin | FuncKind::Atan | FuncKind::Sinh | FuncKind::Tanh, args)
            if args.len() == 1 =>
        {
            values = zeros(&args[0], var)?;
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            values = log_zeros(&args[0], var)?;
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            values = log_zeros(&args[0], var)?;
        }
        Expr::Func(FuncKind::Sin | FuncKind::Tan, args)
            if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
        {
            values.push(Expr::int(0));
        }
        Expr::Add(_) => {
            if let Some(roots) = super::functions_extrema::piecewise_abs_roots(expr, var)? {
                values = roots;
            }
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
    super::functions_domain::const_rat_exp(exponent).is_some_and(|v| v.is_negative())
}

pub(super) fn is_positive_exponent(exponent: &Expr) -> bool {
    super::functions_domain::const_rat_exp(exponent).is_some_and(|v| v.is_positive())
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

fn parity(function: &Expr, var: &SymbolId) -> Result<Parity, Unsupported> {
    if let Some(parity) = structural_parity(function, var, 0) {
        return Ok(parity);
    }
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
    if let Some(found) = super::functions_cusp::parity_expanded(function, var) {
        return Ok(found);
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

fn exponent_even(exponent: &Expr) -> Option<bool> {
    let value = match exponent {
        Expr::Int(value) => value.to_i64()?,
        Expr::Rat(value) if value.is_integer() => value.numer().to_i64()?,
        _ => return None,
    };
    Some(value % 2 == 0)
}

fn structural_parity(expr: &Expr, var: &SymbolId, depth: usize) -> Option<Parity> {
    if depth > 64 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return Some(Parity::Even);
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if name == var => Some(Parity::Odd),
        Expr::Add(items) => {
            let parities = items
                .iter()
                .map(|item| structural_parity(item, var, next))
                .collect::<Option<Vec<_>>>()?;
            if parities.iter().all(|item| *item == Parity::Even) {
                Some(Parity::Even)
            } else if parities.iter().all(|item| *item == Parity::Odd) {
                Some(Parity::Odd)
            } else {
                None
            }
        }
        Expr::Mul(items) => mul_parity(items, var, next),
        Expr::Pow(base, exponent) => {
            if !base.free_symbols().contains(var) {
                return (structural_parity(exponent, var, next) == Some(Parity::Even))
                    .then_some(Parity::Even);
            }
            let base_parity = structural_parity(base, var, next)?;
            if base_parity == Parity::Even && !exponent.free_symbols().contains(var) {
                return Some(Parity::Even);
            }
            match exponent_even(exponent) {
                Some(true) if matches!(base_parity, Parity::Even | Parity::Odd) => {
                    Some(Parity::Even)
                }
                Some(false) if matches!(base_parity, Parity::Even | Parity::Odd) => {
                    Some(base_parity)
                }
                _ => None,
            }
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            match structural_parity(&args[0], var, next)? {
                Parity::Even | Parity::Odd => Some(Parity::Even),
                Parity::Neither => None,
            }
        }
        Expr::Func(kind, args) => func_parity(*kind, args, var, next),
        _ => None,
    }
}

fn mul_parity(items: &[Expr], var: &SymbolId, depth: usize) -> Option<Parity> {
    let mut odd = 0usize;
    for item in items {
        if !item.free_symbols().contains(var) {
            continue;
        }
        match structural_parity(item, var, depth)? {
            Parity::Even => {}
            Parity::Odd => odd += 1,
            Parity::Neither => return None,
        }
    }
    Some(if odd % 2 == 1 {
        Parity::Odd
    } else {
        Parity::Even
    })
}

fn func_parity(kind: FuncKind, args: &[Expr], var: &SymbolId, depth: usize) -> Option<Parity> {
    if args.len() != 1 {
        let parities = args
            .iter()
            .map(|arg| structural_parity(arg, var, depth))
            .collect::<Option<Vec<_>>>()?;
        return parities
            .iter()
            .all(|item| *item == Parity::Even)
            .then_some(Parity::Even);
    }
    let inner = structural_parity(&args[0], var, depth)?;
    let odd = matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sinh
            | FuncKind::Tanh
            | FuncKind::Asin
            | FuncKind::Atan
            | FuncKind::Csc
            | FuncKind::Sign
    );
    let even = matches!(kind, FuncKind::Cos | FuncKind::Sec | FuncKind::Cosh);
    if odd {
        return matches!(inner, Parity::Even | Parity::Odd).then_some(inner);
    }
    if even {
        return matches!(inner, Parity::Even | Parity::Odd).then_some(Parity::Even);
    }
    (inner == Parity::Even).then_some(Parity::Even)
}

fn contains_sign(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sign, _) => true,
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().any(contains_sign)
        }
        Expr::Pow(base, exp) => contains_sign(base) || contains_sign(exp),
        _ => false,
    }
}

fn analysis(function: &Expr, var: &SymbolId) -> Result<FunctionAnalysis, Unsupported> {
    if contains_sign(function) {
        return Err(Unsupported::OutOfScope("function_discontinuous"));
    }
    let mut domain = Domain::real();
    let mut guards = BTreeSet::new();
    collect_domain(function, &mut guards);
    for guard in guards {
        domain.insert(guard);
    }
    let (asymptotes, poles) = asymptotes(function, var, &domain)?;
    let pole_points = poles.iter().map(QuadSurd::to_expr).collect::<Vec<_>>();
    let mut x_intercepts = filtered_roots(function, var, &domain)?;
    if in_domain(&domain, var, &Expr::int(0))
        && value_at(function, var, &Expr::int(0)).is_some_and(|value| value.is_zero())
    {
        x_intercepts.push(Expr::int(0));
        x_intercepts = sorted_values(x_intercepts);
    }
    let y_intercept = if in_domain(&domain, var, &Expr::int(0)) {
        value_at(function, var, &Expr::int(0))
            .map(|value| value.to_expr())
            .or_else(|| {
                let mut bindings = std::collections::BTreeMap::new();
                bindings.insert(var.clone(), Expr::int(0));
                let sub = super::parametric_helpers::substitute_into(function, &bindings);
                crate::canon::canon(&sub).ok()
            })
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
    if let Some(points) = super::functions_radical::features(function, var) {
        return Ok(points);
    }
    if let Some(form) = extract_rational(function, var)? {
        let (first, second) = derivative_numerators(&form)?;
        return rational_points(&first, &second, &form.denom, function, var, domain, poles);
    }
    let first = super::deriv_rules::differentiate(function, var)?.0;
    let second = super::deriv_rules::differentiate(&first, var)?.0;
    let mut critical = filtered_roots(&first, var, domain)?;
    critical.retain(|point| value_at(&first, var, point).is_some_and(|value| value.is_zero()));
    super::functions_cusp::collect_cusp_points(function, var, domain, &mut critical)?;
    critical = sorted_values(critical);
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
    let pair = crate::poly::unipoly::Distances::parse(&function, &var);
    let reduced = pair.as_ref().map_or(&function, |p| &p.expression);
    let mut result = analysis(reduced, &var)?;
    if pair.is_some() {
        collect_domain(&function, &mut result.domain.constraints);
    }
    let guards: Vec<_> = result.domain.constraints.iter().cloned().collect();
    let mut outcome = super::functions_steps::build_outcome(problem, &function, &var, result);
    if let Some(out) = outcome.as_mut() {
        out.guards = guards;
    }
    Ok(outcome)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_odd_powers_preserve_parity() {
        let x = SymbolId::new("x");
        let body = (0..36).fold(Expr::Symbol(x.clone()), |base, _| {
            Expr::pow(base, Expr::int(3))
        });
        assert_eq!(structural_parity(&body, &x, 0), Some(Parity::Odd));
    }
}
