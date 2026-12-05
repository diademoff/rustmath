//! M1 linear and quadratic equation kernels extracted from `kernels`.

use crate::ast::{
    Answer, Completeness, Domain, Expr, MethodId, Obligation, RelOp, Root, SymbolId, Unsupported,
};
use crate::canon::canon_expand;

use super::kernels::{KernelOutcome, expression_step, no_solution, outcome};
use super::plan;
use super::poly_extract::{self, rat_expr};

pub(crate) fn formula_named(
    name: &str,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return Ok(None);
    }
    let discriminant = plan::discriminant(&a, &b, &c)?;
    let fires = match name {
        "quadratic_formula_two_real" => !discriminant.is_negative() && !discriminant.is_zero(),
        "quadratic_formula_double_root" => discriminant.is_zero(),
        _ => discriminant.is_negative(),
    };
    if !fires {
        return Ok(None);
    }
    if discriminant.is_negative() {
        return super::kernels::terminal(method, problem, current, target);
    }
    let roots = plan::quadratic_roots(&a, &b, &discriminant)?;
    let after = Expr::rel(RelOp::Eq, plan::surd_product(var, &a, &roots), Expr::int(0));
    if after == *current {
        return Ok(None);
    }
    let mut args = vec![rat_expr(&discriminant)];
    args.push(Expr::func(
        crate::ast::FuncKind::Sqrt,
        vec![rat_expr(&discriminant)],
    ));
    for (root, _) in &roots {
        args.push(root.to_expr());
    }
    Ok(Some(outcome(after, Obligation::EqAddSub, None, args)))
}

pub(crate) fn divide_leading(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(coefficients) = poly_extract::polynomial_coefficients(current, var)? else {
        return Ok(None);
    };
    if poly_extract::coefficient(&coefficients, 1).is_zero()
        || coefficients.keys().any(|degree| *degree > 1)
    {
        return Ok(None);
    }
    let a = poly_extract::coefficient(&coefficients, 1);
    let root = poly_extract::coefficient(&coefficients, 0)
        .neg_val()
        .checked_div(&a)
        .map_err(poly_extract::num_error)?;
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(&root));
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqScale {
            factor: rat_expr(&a),
        },
        None,
        Vec::new(),
    )))
}

pub(crate) fn linear_final(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return constant_final(problem, current);
    };
    let Some(coefficients) = poly_extract::polynomial_coefficients(problem, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let a = poly_extract::coefficient(&coefficients, 1);
    let b = poly_extract::coefficient(&coefficients, 0);
    if a.is_zero() {
        return constant_final(problem, current);
    }
    let root = b
        .neg_val()
        .checked_div(&a)
        .map_err(poly_extract::num_error)?;
    let root_expr = rat_expr(&root);
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: root_expr.clone(),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root_expr.clone());
    Ok(Some(outcome(
        after,
        Obligation::RootIsolation { degree: 1 },
        Some(answer),
        vec![root_expr],
    )))
}

fn constant_final(problem: &Expr, current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = canon_expand(&residual)?;
    if matches!(&expanded, Expr::Int(value) if value.is_zero()) {
        let answer = Answer::Identity(Domain::real());
        return Ok(Some(outcome(
            current.clone(),
            Obligation::IdentityProof,
            Some(answer),
            Vec::new(),
        )));
    }
    Ok(Some(no_solution(current)))
}

pub(crate) fn quadratic_final(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return linear_final(problem, current, Some(var));
    }
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(Some(no_solution(current)));
    }
    let roots = plan::quadratic_roots(&a, &b, &discriminant)?;
    let mut answer_roots: Vec<Root> = roots
        .iter()
        .map(|(value, multiplicity)| Root {
            expr: value.to_expr(),
            multiplicity: *multiplicity,
        })
        .collect();
    answer_roots.sort_by(|left, right| left.expr.cmp(&right.expr));
    let args = answer_roots.iter().map(|root| root.expr.clone()).collect();
    let answer = Answer::RootSet {
        roots: answer_roots,
        completeness: Completeness::Complete,
    };
    Ok(Some(outcome(
        current.clone(),
        Obligation::RootIsolation { degree: 2 },
        Some(answer),
        args,
    )))
}

pub(crate) fn factor_quadratic(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return Ok(None);
    }
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let Some(root) = discriminant
        .checked_exact_sqrt()
        .map_err(poly_extract::num_error)?
    else {
        return Ok(None);
    };
    let roots = plan::rational_roots(&a, &b, &root)?;
    let product = plan::factored_product(var, &a, &roots);
    expression_step(current, Expr::rel(RelOp::Eq, product, Expr::int(0)))
}

pub(crate) fn zero_product_split(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let Some(root) = discriminant
        .checked_exact_sqrt()
        .map_err(poly_extract::num_error)?
    else {
        return Ok(None);
    };
    let Some(mut result) = quadratic_final(problem, current, Some(var))? else {
        return Ok(None);
    };
    let roots = plan::rational_roots(&a, &b, &root)?;
    let equations = roots
        .iter()
        .flat_map(|(root, multiplicity)| {
            let equation = Expr::rel(
                RelOp::Eq,
                Expr::add(vec![Expr::Symbol(var.clone()), rat_expr(&root.neg_val())]),
                Expr::int(0),
            );
            core::iter::repeat_n(equation, usize::from(*multiplicity))
        })
        .collect();
    result.step.after = Expr::system(equations);
    result.step.args = roots.iter().map(|(root, _)| rat_expr(root)).collect();
    Ok(Some(result))
}
