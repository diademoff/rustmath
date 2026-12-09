//! Symbolic indefinite integration: method dispatch and general substitution.

use crate::ast::{Answer, Expr, MAX_EXPR_NODES, MethodId, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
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
            None => special_substitution(body, var)?,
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

/// Trigonometric, tangent-half-angle and rationalizing-root substitutions.
fn special_substitution(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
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
    for candidate in candidates(expr, var) {
        let (derivative, _) = deriv_rules::differentiate(&candidate, var)?;
        let derivative = canon(&flatten_negative_powers(&canon(&derivative)?))?;
        if !derivative.free_symbols().contains(var) {
            continue;
        }
        let Some(quotient) = divide_by_derivative(expr, &derivative, var) else {
            continue;
        };
        let u = fresh(var, &[expr, &candidate, &quotient]);
        let symbol = Expr::Symbol(u.clone());
        let reduced = canon(&replace(&quotient, &candidate, &symbol))?;
        if reduced.free_symbols().contains(var) {
            continue;
        }
        let Some(primitive) = basic(&reduced, &u, depth + 1)? else {
            continue;
        };
        let back = replace(&primitive, &symbol, &candidate);
        let result = canon(&super::integrate_kernel::drop_positive_abs(&back, var))?;
        return Ok(Some(SubstTrace {
            var: u,
            inner: candidate,
            differential: derivative,
            reduced,
            primitive,
            result,
        }));
    }
    Ok(None)
}

fn divide_by_derivative(body: &Expr, derivative: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut remaining = factors(body);
    let mut core = None;
    let mut divisor = Vec::new();
    for factor in factors(derivative) {
        if factor.free_symbols().contains(var) {
            if core.is_some() {
                return None;
            }
            core = Some(factor);
        } else {
            divisor.push(factor);
        }
    }
    let core = core?;
    let position = remaining.iter().position(|factor| *factor == core)?;
    remaining.remove(position);
    for factor in divisor {
        remaining.push(Expr::pow(factor, Expr::int(-1)));
    }
    Some(Expr::mul(remaining))
}

fn factors(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Mul(items) => items.clone(),
        other => vec![other.clone()],
    }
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
            for part in [base.as_ref(), exponent.as_ref()] {
                collect_candidates(part, var, out);
                if part.free_symbols().contains(var) {
                    out.push(part.clone());
                }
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

/// Rewrites `(a*b)^(-n)` into `a^(-n)*b^(-n)` so factor division can see the pieces.
fn flatten_negative_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exponent) => {
            let exponent = flatten_negative_powers(exponent);
            if let Expr::Mul(items) = base.as_ref()
                && as_rat(&exponent).is_some_and(|value| value.is_integer() && value.is_negative())
            {
                return Expr::mul(
                    items
                        .iter()
                        .map(|item| Expr::pow(flatten_negative_powers(item), exponent.clone()))
                        .collect(),
                );
            }
            Expr::pow(flatten_negative_powers(base), exponent)
        }
        Expr::Mul(items) => Expr::mul(items.iter().map(flatten_negative_powers).collect()),
        Expr::Add(items) => Expr::add(items.iter().map(flatten_negative_powers).collect()),
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(flatten_negative_powers).collect())
        }
        other => other.clone(),
    }
}

/// Replaces an exact subexpression, unlike symbol-only substitution helpers.
fn replace(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if expr == target {
        return replacement.clone();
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

/// Extracts the slope and intercept of a linear polynomial in `var`.
pub(crate) fn linear_slope(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let poly = UniPoly::from_expr(expr, var).ok().flatten()?;
    if poly.degree() != Some(1) {
        return None;
    }
    let slope = poly.coeff(1);
    if slope.is_zero() {
        return None;
    }
    Some((slope, poly.coeff(0)))
}

/// Returns a symbol that is not `var` and does not occur in any expression.
pub(crate) fn fresh(var: &SymbolId, expressions: &[&Expr]) -> SymbolId {
    let mut name = String::from("u");
    let mut suffix = 0u32;
    loop {
        let candidate = SymbolId::new(&name);
        if candidate != *var
            && expressions
                .iter()
                .all(|expr| !expr.free_symbols().contains(&candidate))
        {
            return candidate;
        }
        suffix = suffix.saturating_add(1);
        name = format!("u{suffix}");
    }
}
