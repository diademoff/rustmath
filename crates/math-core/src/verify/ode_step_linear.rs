//! Second-order linear-ODE algebra and singular-solution extraction.

use crate::ast::{
    Answer, Expr, MAX_FINITE_SUM_DIRECT, OdeSolution, Solution, Step, SymbolId, VerifyFailure,
};
use crate::poly::unipoly::UniPoly;

use super::diff;
use super::m4_support::{is_zero, same};
use super::ode_step_support::{
    add, is_constant_symbol, mul, neg, residual, split_equations, total_diff, zero,
};

/// Second-order linear ODE with constant coefficients: `a2 y'' + a1 y' + a0 y = rhs`.
pub(super) struct LinearOde {
    a2: Expr,
    a1: Expr,
    a0: Expr,
    rhs: Expr,
}

/// Extracts a second-order linear constant-coefficient operator from `equation`.
pub(super) fn linear_ode(
    equation: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Option<LinearOde> {
    let residual = residual(equation)?;
    let markers = [
        Expr::Symbol(SymbolId::new("#y0")),
        Expr::Symbol(SymbolId::new("#y1")),
        Expr::Symbol(SymbolId::new("#y2")),
    ];
    let value_at =
        |values: &[Expr; 3]| super::ode_verify::substitute_ode(&residual, dependent, values);
    let zero_expr = zero();
    let base = value_at(&[zero_expr.clone(), zero_expr.clone(), zero_expr])?;
    let a0 = value_at(&[Expr::int(1), zero(), zero()])?;
    let a1 = value_at(&[zero(), Expr::int(1), zero()])?;
    let a2 = value_at(&[zero(), zero(), Expr::int(1)])?;
    let a0 = add(vec![a0, neg(base.clone())]);
    let a1 = add(vec![a1, neg(base.clone())]);
    let a2 = add(vec![a2, neg(base.clone())]);
    if is_zero(&a2) {
        return None;
    }
    for coefficient in [&a0, &a1, &a2] {
        let derivative = diff::differentiate(coefficient, independent).ok()?;
        if !is_zero(&derivative) {
            return None;
        }
    }
    let reconstructed = add(vec![
        base.clone(),
        mul(vec![markers[0].clone(), a0.clone()]),
        mul(vec![markers[1].clone(), a1.clone()]),
        mul(vec![markers[2].clone(), a2.clone()]),
    ]);
    let substituted = value_at(&markers)?;
    if !same(&substituted, &reconstructed) {
        return None;
    }
    Some(LinearOde {
        a2,
        a1,
        a0,
        rhs: neg(base),
    })
}

/// Applies `L[y]` and returns the left-hand side.
pub(super) fn apply_linear(
    ode: &LinearOde,
    value: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Option<Expr> {
    let first = total_diff(value, dependent, independent)?;
    let second = total_diff(&first, dependent, independent)?;
    Some(add(vec![
        mul(vec![ode.a2.clone(), second]),
        mul(vec![ode.a1.clone(), first]),
        mul(vec![ode.a0.clone(), value.clone()]),
    ]))
}

/// Returns the right-hand side of the extracted operator.
pub(super) fn ode_rhs(ode: &LinearOde) -> &Expr {
    &ode.rhs
}

/// Extracts the two basis functions `(u1, u2)` from a pure linear combination of two constants.
pub(super) fn basis_pair(
    solution: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Option<(Expr, Expr)> {
    let constants: Vec<SymbolId> = solution
        .free_symbols()
        .into_iter()
        .filter(is_constant_symbol)
        .collect();
    if constants.len() != 2 {
        return None;
    }
    let u1 = diff::differentiate(solution, &constants[0]).ok()?;
    let u2 = diff::differentiate(solution, &constants[1]).ok()?;
    for basis in [&u1, &u2] {
        let syms = basis.free_symbols();
        if syms.contains(dependent) || syms.contains(&constants[0]) || syms.contains(&constants[1])
        {
            return None;
        }
    }
    let rebuilt = add(vec![
        mul(vec![Expr::Symbol(constants[0].clone()), u1.clone()]),
        mul(vec![Expr::Symbol(constants[1].clone()), u2.clone()]),
    ]);
    if !same(solution, &rebuilt) {
        return None;
    }
    let d1 = total_diff(&u1, dependent, independent)?;
    let d2 = total_diff(&u2, dependent, independent)?;
    let wronskian = add(vec![
        mul(vec![u1.clone(), d2]),
        neg(mul(vec![u2.clone(), d1])),
    ]);
    if is_zero(&wronskian) {
        return None;
    }
    Some((u1, u2))
}

/// True when a `Separate` step leaves a singular solution unreported.
pub(super) fn missing_singular_failure(solution: &Solution) -> Option<VerifyFailure> {
    let Answer::Ode(ode) = &solution.answer else {
        return None;
    };
    missing_singular_solution(&solution.problem, &solution.steps, ode)
        .then_some(VerifyFailure::OdeMismatch)
}

fn missing_singular_solution(problem: &Expr, steps: &[Step], ode: &OdeSolution) -> bool {
    let Some((equation, _)) = split_equations(problem) else {
        return false;
    };
    for step in steps {
        let crate::ast::Obligation::OdeStep {
            dependent,
            kind: crate::ast::OdeStepKind::Separate { divisor },
            ..
        } = &step.obligation
        else {
            continue;
        };
        if !divisor.free_symbols().contains(dependent) {
            continue;
        }
        let Some(roots) = constant_roots(divisor, dependent) else {
            return true;
        };
        for root in roots {
            if !solves_constant(&equation, &root, dependent) {
                continue;
            }
            if !ode
                .singular_solutions
                .iter()
                .any(|singular| same(singular, &root))
            {
                return true;
            }
        }
    }
    false
}

fn solves_constant(equation: &Expr, root: &Expr, dependent: &SymbolId) -> bool {
    let Some(residual) = residual(equation) else {
        return false;
    };
    let values = [root.clone(), zero(), zero()];
    super::ode_verify::substitute_ode(&residual, dependent, &values)
        .is_some_and(|value| is_zero(&value))
}

/// Rational roots of a one-variable polynomial, reciprocal, or exponential divisor.
fn constant_roots(divisor: &Expr, variable: &SymbolId) -> Option<Vec<Expr>> {
    if let Expr::Pow(base, exp) = divisor {
        if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)) {
            return Some(Vec::new());
        }
        if let Some(power) = super::m4_support::rat_value(exp)
            && power.is_negative()
        {
            // A reciprocal `base^(-k)` has no finite zeros, only poles where `base = 0`.
            return Some(Vec::new());
        }
    }
    if let Expr::Mul(factors) = divisor {
        let mut out = Vec::new();
        for factor in factors {
            if !factor.free_symbols().contains(variable) {
                if is_zero(factor) {
                    return None;
                }
                continue;
            }
            for root in constant_roots(factor, variable)? {
                if !out.contains(&root) {
                    out.push(root);
                }
            }
        }
        return Some(out);
    }
    poly_constant_roots(divisor, variable)
}

fn poly_constant_roots(divisor: &Expr, variable: &SymbolId) -> Option<Vec<Expr>> {
    let poly = UniPoly::from_expr(divisor, variable).ok()??;
    let (_, integers) = poly.primitive_int_coeffs().ok()?;
    let mut coefficients: Vec<i64> = integers
        .iter()
        .map(|value| value.to_i64())
        .collect::<Option<Vec<_>>>()?;
    let mut roots: Vec<Expr> = Vec::new();
    while coefficients.first() == Some(&0) {
        if !roots.contains(&zero()) {
            roots.push(zero());
        }
        coefficients.remove(0);
    }
    let Some(&constant) = coefficients.first() else {
        return Some(roots);
    };
    let leading = *coefficients.last()?;
    if leading == 0 {
        return None;
    }
    let mut candidates = Vec::new();
    for numerator in divisor_values(constant.abs()) {
        for denominator in divisor_values(leading.abs()) {
            if denominator == 0 {
                continue;
            }
            for sign in [1_i64, -1_i64] {
                let value = Expr::rat(sign * numerator, denominator);
                if !candidates.contains(&value) {
                    candidates.push(value);
                }
            }
        }
    }
    if candidates.len() > MAX_FINITE_SUM_DIRECT as usize {
        return None;
    }
    for candidate in candidates {
        let Some(value) = super::m4_support::rat_value(&candidate) else {
            continue;
        };
        if poly
            .eval_rat(&value)
            .ok()
            .is_some_and(|result| result.is_zero())
            && !roots.contains(&candidate)
        {
            roots.push(candidate);
        }
    }
    // Fail closed when some real root cannot be represented exactly.
    if super::sturm::real_root_count(&poly).ok()? > roots.len() {
        return None;
    }
    Some(roots)
}

fn divisor_values(magnitude: i64) -> Vec<i64> {
    if magnitude == 0 {
        return vec![1];
    }
    let magnitude = magnitude.abs();
    let mut values = Vec::new();
    let mut candidate = 1_i64;
    while candidate <= 64 && candidate * candidate <= magnitude {
        if magnitude % candidate == 0 {
            values.push(candidate);
            let paired = magnitude / candidate;
            if paired != candidate && values.len() < 64 {
                values.push(paired);
            }
        }
        candidate += 1;
    }
    values
}
