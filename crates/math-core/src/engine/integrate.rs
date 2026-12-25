//! Symbolic indefinite integration: method dispatch and general substitution.

use crate::ast::{Answer, Expr, MAX_EXPR_NODES, MethodId, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::deriv_rules;
use super::integrate_frac;
use super::integrate_parts;
use super::integrate_table;
use super::integrate_trig_sub;
use super::integrate_weierstrass;

/// Maximum recursive integration depth shared across methods.
pub(crate) const MAX_INTEGRATION_DEPTH: usize = 8;

/// Dispatches the ordered integration attempts and exports the reusable entry point.
#[allow(dead_code)] // Reused by the definite-integral and area solvers.
pub(crate) fn find_antiderivative(
    body: &Expr,
    var: &SymbolId,
) -> Result<(Expr, MethodId), Unsupported> {
    for method in [
        MethodId::IntegralTable,
        MethodId::IntegralSubstitution,
        MethodId::IntegralByParts,
        MethodId::IntegralPartialFractions,
    ] {
        if let Some(found) = solve(method, body, var, 0)? {
            return Ok(found);
        }
    }
    Err(Unsupported::OutOfScope("non_elementary_integral"))
}

/// Exact verified substitution trace: `u := g(x)` and the resulting primitive.
#[derive(Clone, Debug)]
pub(crate) struct SubstTrace {
    /// Substitution variable `u`.
    pub(crate) var: SymbolId,
    /// Inner expression `g(x)`.
    pub(crate) inner: Expr,
    /// Differential `du = g'(x) dx` as an expression.
    pub(crate) differential: Expr,
    /// Reduced integrand `h(u)`.
    pub(crate) reduced: Expr,
    /// Primitive `F(u)` in the substitution variable.
    pub(crate) primitive: Expr,
    /// Final antiderivative `F(g(x))`.
    pub(crate) result: Expr,
}

/// Forward substitution `u := g(x)` whose reduced integrand is known but whose
/// primitive comes from the closed form of the original integrand.
#[derive(Clone, Debug)]
pub(crate) struct ForwardTrace {
    /// Substitution variable `u`.
    pub(crate) var: SymbolId,
    /// Inner expression `g(x)`.
    pub(crate) inner: Expr,
    /// Differential `du = g'(x) dx` as an expression.
    pub(crate) differential: Expr,
    /// Reduced integrand `h(u)`.
    pub(crate) reduced: Expr,
}

/// Runs one named method, returning `None` when it does not apply.
pub(crate) fn solve(
    method: MethodId,
    body: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<(Expr, MethodId)>, Unsupported> {
    if depth >= MAX_INTEGRATION_DEPTH || body.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    let found = match method {
        MethodId::IntegralTable => integrate_table::table(body, var)?,
        MethodId::IntegralSubstitution => match substitution(body, var, depth)? {
            Some(expr) => Some(expr),
            None => match special_substitution(body, var)? {
                Some(expr) => Some(expr),
                None => match subst_sum(body, var, depth)? {
                    Some(expr) => Some(expr),
                    None if crate::poly::rational::extract_rational(body, var)
                        .ok()
                        .flatten()
                        .is_none() =>
                    {
                        match super::integrate_expand::expand_for_integration(body, var)? {
                            Some(expanded) => subst_sum(&expanded, var, depth)?,
                            None => None,
                        }
                    }
                    None => None,
                },
            },
        },
        MethodId::IntegralByParts => match integrate_parts::integrate(body, var, depth)? {
            Some(expr) => Some(expr),
            None => super::m3_int_steps::parts_sum(body, var, depth)?,
        },
        MethodId::IntegralPartialFractions => integrate_frac::integrate(body, var)?,
        _ => return Ok(None),
    };
    Ok(found.map(|expr| (expr, method)))
}

/// Builds the antiderivative answer, avoiding `var` and any `C` symbol already in use.
pub(crate) fn antiderivative_answer(expr: Expr, var: SymbolId) -> Answer {
    let symbols = expr.free_symbols();
    let mut name = String::from("C");
    let mut suffix = 0u32;
    loop {
        let candidate = SymbolId::new(&name);
        if candidate != var && !symbols.contains(&candidate) {
            return Answer::Antiderivative {
                expr,
                var,
                constant: candidate,
            };
        }
        suffix = suffix.saturating_add(1);
        name = format!("C{suffix}");
    }
}

/// Tries table, substitution, parts, then partial fractions (or termwise sum) at one node.
pub(crate) fn basic(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    if depth >= MAX_INTEGRATION_DEPTH || expr.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    if let Some(value) = integrate_table::table(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = substitution(expr, var, depth)? {
        return Ok(Some(value));
    }
    if let Some(value) = special_substitution(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = integrate_parts::integrate(expr, var, depth)? {
        return Ok(Some(value));
    }
    if let Some(value) = integrate_frac::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = integrate_sum(expr, var, depth)? {
        return Ok(Some(value));
    }
    if let Some(expanded) = super::integrate_expand::expand_for_integration(expr, var)? {
        return integrate_sum(&expanded, var, depth);
    }
    Ok(None)
}

fn integrate_sum(expr: &Expr, var: &SymbolId, depth: usize) -> Result<Option<Expr>, Unsupported> {
    let Expr::Add(items) = expr else {
        return Ok(None);
    };
    let mut terms = Vec::with_capacity(items.len());
    for item in items {
        let Some(term) = basic(item, var, depth + 1)? else {
            return Ok(None);
        };
        terms.push(term);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

fn substitution(expr: &Expr, var: &SymbolId, depth: usize) -> Result<Option<Expr>, Unsupported> {
    Ok(substitution_trace(expr, var, depth)?.map(|trace| trace.result))
}

/// Trigonometric, quadratic-radical, tangent-half-angle and rationalizing-root substitutions.
fn special_substitution(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = super::integrate_trig_pow::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = super::integrate_quad_rad::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = super::integrate_rad_ext::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = super::integrate_param_rad::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = super::integrate_trig_hyp_closed::integrate_closed_form(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = integrate_trig_sub::integrate(expr, var)? {
        return Ok(Some(value));
    }
    integrate_weierstrass::integrate(expr, var)
}

/// Returns the exact `u := g(x)` trace used by the substitution engine.
pub(crate) fn substitution_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    if depth >= MAX_INTEGRATION_DEPTH || expr.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    let prepared = super::integrate_usub::prepare_body(expr, var)?;
    let mut fallback: Option<SubstTrace> = None;
    for candidate in candidates(&prepared, var) {
        let Some((trace, used_back)) =
            try_candidate_trace(expr, &prepared, candidate, var, depth, fallback.is_none())?
        else {
            continue;
        };
        if !used_back {
            return Ok(Some(trace));
        }
        fallback = Some(trace);
    }
    if let Some(trace) = fallback {
        return Ok(Some(trace));
    }
    if let Some(trace) = super::integrate_trig_pow::subst_trace(expr, var)? {
        return Ok(Some(trace));
    }
    if let Some(trace) = super::integrate_exp_sub::exp_subst_trace(expr, var, depth)? {
        return Ok(Some(trace));
    }
    if let Some(trace) = super::integrate_trig_hyp_ext::trig_hyp_subst_trace(expr, var, depth)? {
        return Ok(Some(trace));
    }
    super::integrate_roots::rationalizing_root_trace(expr, var, depth)
}

fn try_candidate_trace(
    expr: &Expr,
    prepared: &Expr,
    candidate: Expr,
    var: &SymbolId,
    depth: usize,
    allow_back: bool,
) -> Result<Option<(SubstTrace, bool)>, Unsupported> {
    let (derivative, _) = deriv_rules::differentiate(&candidate, var)?;
    let derivative = canon(&super::integrate_usub::flatten_negative_powers(&canon(
        &derivative,
    )?))?;
    let linear_shift = !derivative.free_symbols().contains(var)
        && super::integrate_usub::wants_linear_shift(prepared, &candidate, var);
    if !derivative.free_symbols().contains(var) && !linear_shift {
        return Ok(None);
    }
    let Some(quotient) = super::integrate_usub::divide_by_derivative(prepared, &derivative, var)
    else {
        return Ok(None);
    };
    let u = fresh(var, &[expr, &candidate, &quotient]);
    let symbol = Expr::Symbol(u.clone());
    let mut reduced = canon(&replace(&quotient, &candidate, &symbol))?;
    let used_back = reduced.free_symbols().contains(var);
    if used_back {
        if !allow_back {
            return Ok(None);
        }
        let back = super::integrate_usub::replace_affine_power(&reduced, &candidate, var, &symbol)
            .or_else(|| {
                super::integrate_trig_ext::replace_pythagorean(&reduced, &candidate, var, &symbol)
            });
        let Some(back) = back else {
            return Ok(None);
        };
        reduced = back;
    }
    let Some(primitive) = basic(&reduced, &u, depth + 1)? else {
        return Ok(None);
    };
    let back = replace(&primitive, &symbol, &candidate);
    let result = canon(&super::integrate_kernel::drop_positive_abs(&back, var))?;
    Ok(Some((
        SubstTrace {
            var: u,
            inner: candidate,
            differential: derivative,
            reduced,
            primitive,
            result,
        },
        used_back,
    )))
}

fn subst_sum(expr: &Expr, var: &SymbolId, depth: usize) -> Result<Option<Expr>, Unsupported> {
    let Expr::Add(items) = expr else {
        return Ok(None);
    };
    let mut genuine = false;
    for item in items {
        if substitution(item, var, depth + 1)?.is_some()
            || special_substitution(item, var)?.is_some()
        {
            genuine = true;
            break;
        }
    }
    if !genuine {
        return Ok(None);
    }
    let mut terms = Vec::with_capacity(items.len());
    for item in items {
        let Some(term) = basic(item, var, depth + 1)? else {
            return Ok(None);
        };
        terms.push(term);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

fn candidates(expr: &Expr, var: &SymbolId) -> Vec<Expr> {
    let mut found = Vec::new();
    collect_candidates(expr, var, &mut found);
    let mut unique = Vec::new();
    for candidate in found {
        if candidate.free_symbols().contains(var)
            && !matches!(&candidate, Expr::Symbol(name) if name == var)
            && !unique.contains(&candidate)
        {
            unique.push(candidate);
        }
    }
    unique
}

fn collect_candidates(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(_, args) => {
            out.push(expr.clone());
            for arg in args {
                collect_candidates(arg, var, out);
                if arg.free_symbols().contains(var) {
                    out.push(arg.clone());
                }
            }
        }
        Expr::Pow(base, exponent) => {
            if matches!(base.as_ref(), Expr::Symbol(s) if s == var)
                && let Expr::Int(v) = exponent.as_ref()
                && let Some(p) = v.to_i64()
                && (4..=8).contains(&p)
                && p % 2 == 0
            {
                out.push(Expr::pow(Expr::Symbol(var.clone()), Expr::int(p / 2)));
            }
            for part in [base.as_ref(), exponent.as_ref()] {
                collect_candidates(part, var, out);
                if part.free_symbols().contains(var) {
                    out.push(part.clone());
                }
            }
            // Prefer exponent substitution (e.g. u = x^2 for 2x*e^(x^2)) before whole exponential u = b^e.
            if !base.free_symbols().contains(var) && exponent.free_symbols().contains(var) {
                out.push(expr.clone());
            }
        }
        Expr::Mul(items) | Expr::Add(items) => {
            for item in items {
                collect_candidates(item, var, out);
            }
        }
        _ => {}
    }
}

/// Replaces an exact subexpression, unlike symbol-only substitution helpers.
pub(super) fn replace(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if expr == target {
        return replacement.clone();
    }
    if let Some(mapped) = super::integrate_ext_rules::replace_exp_power(expr, target, replacement) {
        return mapped;
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace(item, target, replacement))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            replace(base, target, replacement),
            replace(exponent, target, replacement),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace(arg, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Extracts a nonzero `var`-free slope `a` from `a*x + c` where `a, c` are free of `var`.
/// Supports rational, irrational (`pi`, `sqrt(3)`), and symbolic (`a`, `-b`) slopes.
pub(crate) fn linear_slope_expr(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Some(r) = linear_slope_const(expr, var) {
        return Some(crate::canon::eval::rat_to_expr(&r));
    }
    let x = Expr::Symbol(var.clone());
    if expr == &x {
        return Some(Expr::int(1));
    }
    match expr {
        Expr::Mul(items) => {
            let mut saw_x = false;
            let mut rest = Vec::new();
            for item in items {
                if item == &x && !saw_x {
                    saw_x = true;
                } else if !item.free_symbols().contains(var) {
                    rest.push(item.clone());
                } else {
                    return None;
                }
            }
            if !saw_x {
                return None;
            }
            let slope = match rest.len() {
                0 => Expr::int(1),
                1 => rest.remove(0),
                _ => Expr::mul(rest),
            };
            let s = canon(&slope).ok()?;
            (s != Expr::int(0)).then_some(s)
        }
        Expr::Add(items) => {
            let mut var_terms = Vec::new();
            for item in items {
                if item.free_symbols().contains(var) {
                    var_terms.push(item);
                }
            }
            if var_terms.len() != 1 {
                return None;
            }
            linear_slope_expr(var_terms[0], var)
        }
        _ => None,
    }
}

/// Extracts the rational slope of `a*x + c` where `c` may be any expression free of `var`.
pub(crate) fn linear_slope_const(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Some((slope, _)) = linear_slope(expr, var) {
        return Some(slope);
    }
    let Expr::Add(items) = expr else {
        return None;
    };
    let mut var_terms = Vec::new();
    for item in items {
        if item.free_symbols().contains(var) {
            var_terms.push(item.clone());
        }
    }
    if var_terms.is_empty() {
        return None;
    }
    let var_part = if var_terms.len() == 1 {
        var_terms.remove(0)
    } else {
        Expr::add(var_terms)
    };
    linear_slope(&var_part, var).map(|(slope, _)| slope)
}

/// Extracts the slope and intercept of a linear polynomial in `var`.
pub(crate) fn linear_slope(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let poly = UniPoly::from_expr(expr, var).ok().flatten()?;
    if poly.degree() != Some(1) {
        return None;
    }
    let slope = poly.coeff(1);
    (!slope.is_zero()).then(|| (slope, poly.coeff(0)))
}

pub(crate) use super::integrate_ext_rules::fresh;
