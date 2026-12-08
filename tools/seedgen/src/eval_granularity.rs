//! Step-granularity audit: rejects collapsed chains and missing composite substeps.

use math_core::ast::{CalcKind, CalcLine, Expr, FuncKind, RelOp, Step, StepDetail};
use math_core::poly::multivar::MultiPoly;

/// Collects every granularity violation across primary and nested steps.
#[must_use]
pub fn violations(steps: &[Step]) -> Vec<String> {
    let mut failures = Vec::new();
    for step in steps {
        check_step(step, 0, &mut failures);
    }
    failures
}

fn check_step(step: &Step, depth: usize, failures: &mut Vec<String>) {
    if let Some(StepDetail::Calculations(lines)) = &step.detail {
        for line in lines {
            if collapsed_formula(line) {
                failures.push(format!(
                    "axis2-granularity: {} collapses '{}' to a scalar",
                    step.rule.as_str(),
                    line.chain[0]
                ));
            }
            if collapsed_det(line) {
                failures.push(format!(
                    "axis2-granularity: {} determinant chain has {} step(s)",
                    step.rule.as_str(),
                    line.chain.len()
                ));
            }
        }
    }
    if depth == 0 {
        check_composite(step, failures);
    }
    for substep in &step.substeps {
        check_step(substep, depth + 1, failures);
    }
}

fn collapsed_formula(line: &CalcLine) -> bool {
    matches!(line.kind, CalcKind::ExprChain)
        && matches!(line.chain.as_slice(), [first, last]
            if !first.free_symbols().is_empty() && is_closed_scalar(last))
}
fn collapsed_det(line: &CalcLine) -> bool {
    let Some(Expr::Det(inner)) = &line.formula else {
        return false;
    };
    let Expr::Matrix(rows) = inner.as_ref() else {
        return false;
    };
    matches!(line.kind, CalcKind::Det)
        && line.chain.len() < 2
        && matches!(rows.len(), 2 | 3)
        && rows.iter().all(|row| row.len() == rows.len())
        && rows.iter().flatten().all(is_closed_scalar)
}
fn is_closed_scalar(expr: &Expr) -> bool {
    if !expr.free_symbols().is_empty() {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => true,
        Expr::Pow(base, exponent) => is_closed_scalar(base) && is_closed_scalar(exponent),
        Expr::Mul(items) | Expr::Add(items) => items.iter().all(is_closed_scalar),
        Expr::Func(FuncKind::Sqrt, args) => args.len() == 1 && is_closed_scalar(&args[0]),
        _ => false,
    }
}

fn check_composite(step: &Step, failures: &mut Vec<String>) {
    if !step.substeps.is_empty() {
        return;
    }
    let rule = step.rule.as_str();
    if rule == "quad_factor_rational" && quadratic_coefficients(step).is_some_and(has_integer_split)
    {
        failures.push("axis2-granularity: quad_factor_rational has no substeps".to_owned());
    }
    if rule == "quad_complete_square_step"
        && quadratic_coefficients(step).is_some_and(|(_, b, c)| b != 0 && c != 0)
    {
        failures.push("axis2-granularity: quad_complete_square_step has no substeps".to_owned());
    }
    if rule == "kernel_raise_both_sides" && sqrt_count(&step.before) >= 2 {
        failures.push("axis2-granularity: kernel_raise_both_sides has no substeps".to_owned());
    }
}

fn has_integer_split((a, b, c): (i64, i64, i64)) -> bool {
    let discriminant = b * b - 4 * a * c;
    let root = (discriminant.max(0) as f64).sqrt() as i64;
    discriminant > 0 && (root - 1..=root + 1).any(|n| n * n == discriminant)
}
/// Extracts `(a, b, c)` from `a x^2 + b x + c = 0` with a single variable.
fn quadratic_coefficients(step: &Step) -> Option<(i64, i64, i64)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &step.before else {
        return None;
    };
    if !is_zero(rhs) {
        return None;
    }
    // Only the unfactored trinomial `ax^2 + bx + c = 0`, never split/grouped substeps.
    let Expr::Add(items) = lhs.as_ref() else {
        return None;
    };
    if items.len() != 3 {
        return None;
    }
    let poly = MultiPoly::from_expr(lhs).ok().flatten()?;
    let mut coefficients = [0i64; 3];
    let mut variable = None;
    for (monomial, coefficient) in poly.terms() {
        let value = coefficient
            .is_integer()
            .then(|| coefficient.numer().to_i64())
            .flatten()?;
        let Some((symbol, exponent)) = monomial.iter().next() else {
            coefficients[0] = value;
            continue;
        };
        if monomial.len() != 1
            || *exponent > 2
            || variable.as_ref().is_some_and(|seen| seen != symbol)
        {
            return None;
        }
        variable = Some(symbol.clone());
        coefficients[*exponent as usize] = value;
    }
    (coefficients[2] != 0).then_some((coefficients[2], coefficients[1], coefficients[0]))
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}
fn sqrt_count(expr: &Expr) -> usize {
    let own = usize::from(matches!(expr, Expr::Func(FuncKind::Sqrt, _)));
    let children: Vec<&Expr> = match expr {
        Expr::Pow(base, exponent) => vec![base, exponent],
        Expr::Mul(items) | Expr::Add(items) | Expr::Func(_, items) => items.iter().collect(),
        Expr::Rel(_, left, right) => vec![left, right],
        _ => return own,
    };
    own + children.into_iter().map(sqrt_count).sum::<usize>()
}
