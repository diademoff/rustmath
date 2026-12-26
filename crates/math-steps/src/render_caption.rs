//! Select a caption and a matching theory card for each use of a shared rule.

use crate::render_school_inequalities::distance_ratio;
use math_core::{Expr, FuncKind, Obligation, RelOp, Step, StepDetail, SymbolId};

fn has(expr: &Expr, functions: &[FuncKind]) -> bool {
    matches!(expr, Expr::Func(kind, _) if functions.contains(kind))
        || expr.any_child(|child| has(child, functions))
}

fn variable_log(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Log, args)
        if args.get(1).is_some_and(|base| !base.free_symbols().is_empty()))
        || expr.any_child(variable_log)
}

fn fourth_root_sum(expr: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, left, _) = expr else {
        return false;
    };
    matches!(left.as_ref(), Expr::Add(terms) if terms.len() == 2 && terms.iter().all(|term|
        matches!(term, Expr::Func(FuncKind::Root, args) if args.first() == Some(&Expr::int(4)))))
}

fn trig_caption(expr: &Expr, guarded: bool) -> Option<&'static str> {
    use FuncKind::{Acos, Acot, Asin, Atan, Cos, Cot, Sin, Tan};
    if matches!(expr, Expr::System(_)) && has(expr, &[Sin, Cos, Tan, Cot]) {
        return Some("trig_restricted");
    }
    if guarded {
        return has(expr, &[Sin, Cos, Tan, Cot]).then_some("trig_guarded");
    }
    if has(expr, &[Acot]) {
        return Some("trig_inverse_acot");
    }
    if has(expr, &[Acos, Asin, Atan]) {
        return Some("kernel_trig_inv_range");
    }
    let nested = expr.any_child(|side| {
        matches!(side, Expr::Func(Sin | Cos | Tan | Cot, args)
            if args.iter().any(|arg| has(arg, &[Cos, Sin])))
    });
    nested.then_some("trig_inner_range")
}

fn school_caption(step: &Step, first: bool) -> Option<&'static str> {
    let expr = &step.before;
    match step.rule.as_str() {
        "abs_eq_split_cases" => distance_ratio(expr).map(|_| "abs_distance_ratio"),
        "deriv_eval_terms"
            if matches!(&step.detail, Some(StepDetail::SubProof(proof))
            if proof.method == math_core::MethodId::SystemGaussian && proof.problem == *expr) =>
        {
            Some("system_gaussian_rref")
        }
        "ineq_poly_sign_chart" | "ineq_system_empty" | "param_v43_quad_solve" => {
            crate::render_parameters::quantifier(step)
        }
        "param_eq_case_split" | "ineq_param_case_split" => {
            crate::render_parameters::quadratic(expr)
        }
        "kernel_eval_exact_arith" => match expr {
            Expr::FuncCall {
                name,
                order: 0,
                args,
            } if args.len() == 2 => match name.as_str() {
                "eval_where" => Some("eval_where_conditions"),
                "compare" | "compare_real" => Some("compare_real_exact"),
                _ => None,
            },
            _ => None,
        },
        "log_eq_exponentiate" | "kernel_build_sign_chart" | "exp_eq_same_base"
            if variable_log(expr) =>
        {
            Some("log_variable_base")
        }
        "kernel_build_sign_chart"
            if matches!(expr, Expr::Rel(RelOp::Gt, a, b)
            if **b == Expr::int(1) && matches!(&**a, Expr::Pow(base, _)
                if matches!(&**base, Expr::Func(FuncKind::Abs, _)))) =>
        {
            Some("power_variable_base")
        }
        "kernel_build_sign_chart"
            if first && has(expr, &[FuncKind::Sqrt]) && !has(expr, &[FuncKind::Log]) =>
        {
            Some("ineq_radical_domain")
        }
        "exp_quad_roots" if has(expr, &[FuncKind::Log]) => Some("log_substitution"),
        "rel_linear_no_solution" if step.args.is_empty() && fourth_root_sum(expr) => {
            Some("radical_sum_bound")
        }
        "linear_isolate" | "rel_linear_no_solution"
            if expr.any_child(|part| {
                matches!(part,
                Expr::FuncCall { name, order: 0, .. } if name.as_str() == "area_of")
            }) =>
        {
            Some("area_parameter")
        }
        "trig_eq_basic" => trig_caption(expr, false),
        "kernel_filter_domain_roots" => trig_caption(expr, true),
        _ => None,
    }
}

fn principal_rule(steps: &[Step]) -> Option<&'static str> {
    let principal = steps
        .iter()
        .find(|step| step.rule.as_str() == "trig_eq_principal_angle")?;
    let StepDetail::Calculations(lines) = principal.detail.as_ref()? else {
        return None;
    };
    // The verified inverse also distinguishes cotangent from a reciprocal tangent input.
    lines.iter().find_map(|line| match line.chain.first()? {
        Expr::Func(FuncKind::Acos, _) => Some("trig_eq_cosine"),
        Expr::Func(FuncKind::Atan, _) => Some("trig_eq_tangent"),
        Expr::Func(FuncKind::Acot, _) => Some("trig_eq_cotangent"),
        _ => None,
    })
}

pub(super) fn derivative(steps: &[Step], step: &Step) -> Option<Expr> {
    if step.rule.as_str() != "deriv_higher_order" {
        return None;
    }
    let Expr::Deriv {
        order: total,
        var: Some(var),
        ..
    } = &steps.first()?.before
    else {
        return None;
    };
    let Expr::Deriv { order, .. } = &step.before else {
        return None;
    };
    (1..=*total).contains(order).then(|| {
        Expr::func_call(
            SymbolId::new("f"),
            total - order + 1,
            vec![Expr::Symbol(var.clone())],
        )
    })
}

pub(super) fn keys<'a>(
    steps: &'a [Step],
    index: usize,
    explain_key: &'a str,
    geometric: bool,
) -> (&'a str, &'a str) {
    let step = &steps[index];
    if let Some(key) = school_caption(step, index == 0) {
        return (key, key);
    }
    let input = steps.first().map(|s| &s.before);
    let rule = step.rule.as_str();
    let seen = |key: &str| steps[..index].iter().any(|s| s.rule.as_str() == key);
    let theory = match rule {
        "kernel_normalize_sides"
            if seen("exp_quad_roots")
                && matches!(&step.after, Expr::Rel(RelOp::Eq, lhs, rhs)
                    if **rhs == Expr::int(0) && matches!(&**lhs, Expr::Mul(_))) =>
        {
            "quad_zero_product"
        }
        "abs_eq_split_cases" if seen("abs_sum_critical_points") => "abs_sum_critical_points",
        "trig_eq_principal_angle" | "trig_eq_basic" => principal_rule(steps).unwrap_or(rule),
        "param_eq_case_split"
            if seen("param_quad_discriminant")
                || matches!(step.obligation, Obligation::RootIsolation { degree: 2 })
                || matches!(step.detail, Some(StepDetail::Calculations(_))) =>
        {
            "param_quad_discriminant"
        }
        "add" | "sub" if matches!(step.detail, Some(StepDetail::Calculations(_))) => {
            "kernel_combine_fractions"
        }
        "ineq_find_critical_points" if crate::render_inequality::absolute(step).is_some() => {
            "ineq_abs_split"
        }
        "ineq_find_critical_points" if seen("ineq_radical_domain") => "radical_eq_isolate_square",
        "series_convergence_test" if geometric => "series_geometric_params",
        "powers_logs_abs" => "abs_nonnegative_arg",
        "kernel_trig_evaluate"
            if matches!(step.detail, Some(StepDetail::Calculations(_)))
                && matches!(step.before, Expr::Add(_))
                && index > 0
                && steps[index - 1].rule.as_str() == "trig_eval_special_angles" =>
        {
            "kernel_combine_fractions"
        }
        "comb_factorial_formula" | "comb_cancel_factors" | "comb_choose_perm_eval"
            if matches!(input, Some(Expr::Func(FuncKind::Perm, _))) =>
        {
            "ordered_selection"
        }
        "trig_evaluate_special"
            if step.after == Expr::int(1)
                && crate::render_focus::is_pythagorean_pair(&step.before) =>
        {
            "kernel_trig_pythag_simplify"
        }
        _ => crate::render_focus::calculus_theory(steps, index)
            .unwrap_or_else(|| crate::render_matrix::theory_id(step, input)),
    };
    (title(step, theory, explain_key), theory)
}

fn title<'a>(step: &Step, theory: &'a str, explain_key: &'a str) -> &'a str {
    match (step.rule.as_str(), theory) {
        ("root_nth_exact", _) if matches!(step.before, Expr::Add(_) | Expr::Mul(_)) => {
            "kernel_simplify_radicals"
        }
        ("trig_eq_principal_angle", _)
        | ("kernel_trig_evaluate", "kernel_combine_fractions")
        | ("matrix_arith_expand", "matrix_row_column")
        | ("comb_choose_perm_eval", "ordered_selection") => theory,
        _ => explain_key,
    }
}
