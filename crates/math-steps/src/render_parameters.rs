//! Context-specific captions for verified parameter projections and case splits.
use math_core::display_ast::sort_roots_for_display;
use math_core::poly::MultiPoly;
use math_core::{
    Answer, Completeness, ConditionalBranch, Constraint, Domain, Expr, RelOp, Step, StepKind,
    SymbolId,
};
use std::borrow::Cow;

pub(super) fn call(expr: &Expr) -> Option<(&str, &[Expr])> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } => Some((name.as_str(), args)),
        _ => None,
    }
}

pub(super) fn quantifier(step: &Step) -> Option<&'static str> {
    let (key, x, _, relation) = predicate(step)?;
    Some(if relation.free_symbols().contains(x) {
        key
    } else {
        "quantifier_constant"
    })
}

pub(super) fn is_query(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "param_v43_quad_solve"
            | "param_rad_abs_query"
            | "param_v43_trans_query"
            | "param_v43_sys_deriv_solve"
    ) || quantifier(step).is_some()
}

// A projected RootSet lists parameter values, not the roots of the bound equation.
pub(super) fn display_answer<'a>(
    steps: &[Step],
    targets: &[SymbolId],
    answer: &'a Answer,
) -> Cow<'a, Answer> {
    let (
        [step],
        [var],
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
    ) = (steps, targets, answer)
    else {
        return Cow::Borrowed(answer);
    };
    if !is_query(step) || roots.is_empty() || roots.iter().any(|r| r.multiplicity != 1) {
        return Cow::Borrowed(answer);
    }
    let target = Expr::Symbol(var.clone());
    let expr = if let [root] = roots.as_slice() {
        Expr::rel(RelOp::Eq, target, root.expr.clone())
    } else {
        let points = sort_roots_for_display(roots)
            .into_iter()
            .map(|r| r.expr)
            .collect();
        let set = Expr::func_call(SymbolId::new("set_list"), 0, points);
        Expr::func_call(SymbolId::new("set_in"), 0, vec![target, set])
    };
    Cow::Owned(Answer::Expr(expr))
}

pub(super) fn predicate(step: &Step) -> Option<(&'static str, &SymbolId, bool, &Expr)> {
    if step.kind != StepKind::Conclusion
        || !matches!(
            step.rule.as_str(),
            "ineq_poly_sign_chart" | "ineq_system_empty" | "param_v43_quad_solve"
        )
    {
        return None;
    }
    let (key, args) = if let Expr::Rel(_, left, right) = &step.before {
        let ("card_set", [set]) = call(left)? else {
            return None;
        };
        let ("set_builder", args) = call(set)? else {
            return None;
        };
        if !matches!(&**right, Expr::Int(n) if !n.is_negative()) {
            return None;
        }
        ("quantifier_cardinality", args)
    } else {
        let (name, args) = call(&step.before)?;
        let key = match name {
            "forall_rel" => "quantifier_forall",
            "exists_rel" => "quantifier_exists",
            "exists_uniq_rel" => "quantifier_unique",
            "nexists_rel" => "quantifier_none",
            _ => return None,
        };
        (key, args)
    };
    let [binder, relation @ Expr::Rel(..)] = args else {
        return None;
    };
    if let Expr::Symbol(x) = binder
        && step.rule.as_str() == "param_v43_quad_solve"
    {
        return Some((key, x, false, relation));
    }
    let ("set_in", [Expr::Symbol(x), set]) = call(binder)? else {
        return None;
    };
    let positive_ray = match call(set)? {
        ("set_R", [z]) if *z == Expr::int(0) => false,
        ("interval_oo", [z, inf]) if *z == Expr::int(0) && inf.is_pos_infinity() => true,
        _ => return None,
    };
    Some((key, x, positive_ray, relation))
}

// The mixed square term makes this quadratic in either variable. A square
// of the parameter alone (e.g. a²x=1) must keep its linear explanation.
pub(super) fn quadratic(expr: &Expr) -> Option<&'static str> {
    let Expr::Rel(_, lhs, rhs) = expr else {
        return None;
    };
    let mut vars = expr.free_symbols();
    if vars.len() != 2 {
        return None;
    }
    let (x, a) = (vars.pop_first()?, vars.pop_first()?);
    let p = MultiPoly::from_expr(lhs).ok()??;
    let p = p.checked_sub(&MultiPoly::from_expr(rhs).ok()??).ok()?;
    (p.degree_in(&x) == 2 && p.degree_in(&a) == 2 && p.coeffs_in(&x).get(&2)?.degree_in(&a) == 2)
        .then_some("param_quadratic_degree")
}

/// The branch caption already displays its guards. Keep all other domain restrictions.
pub(super) fn additional_domain(branch: &ConditionalBranch) -> Domain {
    let mut domain = branch.domain.clone();
    for guard in branch.condition.guards() {
        let lhs = guard.lhs().clone();
        let condition = match guard.op() {
            RelOp::Eq => Constraint::zero(lhs),
            RelOp::Neq => Constraint::non_zero(lhs),
            RelOp::Gt => Constraint::positive(lhs),
            RelOp::Ge => Constraint::non_negative(lhs),
            RelOp::Lt => Constraint::negative(lhs),
            RelOp::Le => Constraint::non_negative(Expr::mul(vec![Expr::int(-1), lhs])),
            _ => continue,
        };
        domain.constraints.remove(&condition);
    }
    domain
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Catalog, Locale, TextSpan, render_caption, render_detail, render_inequality};
    use math_core::display_ast::expr_to_display;
    use math_core::{
        Condition, Confidence, Guard, Interval, Obligation, RuleId, SymbolId, parse_protocol,
        to_expr,
    };

    fn conclusion(rule: &str, input: Expr) -> Step {
        Step::conclusion(
            RuleId::new(rule),
            input.clone(),
            input,
            Obligation::IntervalSignProof,
            Confidence::Proved,
            vec![],
        )
    }

    #[test]
    fn explicit_predicates_select_their_own_title_and_theory_even_for_empty_sets()
    -> Result<(), Box<dyn std::error::Error>> {
        let catalog = Catalog::embedded()?;
        for key in [
            "quantifier_forall",
            "quantifier_exists",
            "quantifier_unique",
            "quantifier_none",
            "quantifier_cardinality",
            "quantifier_constant",
        ] {
            let card = catalog.theory_card(key).ok_or_else(|| key.to_owned())?;
            let tree = parse_protocol(&card.example_before).map_err(|e| e.to_string())?;
            let expr = to_expr(&tree).map_err(|e| e.to_string())?;
            for rule in [
                "ineq_poly_sign_chart",
                "ineq_system_empty",
                "param_v43_quad_solve",
            ] {
                let steps = [conclusion(rule, expr.clone())];
                assert_eq!(render_caption::keys(&steps, 0, rule, false), (key, key));
                for locale in [Locale::Ru, Locale::En, Locale::Ar] {
                    let label = render_detail::method_label(
                        "inequality_parametric",
                        &steps,
                        &catalog,
                        locale,
                    )?;
                    assert_eq!(
                        label,
                        catalog.render("method_quantified_parameter", &[], locale)?
                    );
                }
            }
        }
        Ok(())
    }

    #[test]
    fn a_bare_quantifier_is_real_only_on_the_parameter_query_route() {
        let binder = Expr::sym("u");
        let relation = Expr::rel(RelOp::Lt, binder.clone(), Expr::sym("b"));
        let input = Expr::func_call(SymbolId::new("exists_rel"), 0, vec![binder, relation]);
        assert_eq!(
            quantifier(&conclusion("ineq_system_empty", input.clone())),
            None
        );
        assert_eq!(
            quantifier(&conclusion("param_v43_quad_solve", input)),
            Some("quantifier_exists")
        );
    }

    #[test]
    fn ordinary_inequality_and_malformed_binders_keep_their_own_caption() {
        let condition = Expr::rel(RelOp::Gt, Expr::sym("x"), Expr::int(0));
        let name = SymbolId::new("forall_rel");
        for expr in [
            condition.clone(),
            Expr::func_call(name.clone(), 0, vec![condition.clone()]),
            Expr::func_call(name, 0, vec![Expr::sym("x"), condition]),
        ] {
            assert_eq!(quantifier(&conclusion("ineq_poly_sign_chart", expr)), None);
        }
    }

    #[test]
    fn quadratic_captions_require_the_mixed_term_after_cancellation() {
        let sq = |x| Expr::pow(Expr::sym(x), Expr::int(2));
        let mixed = Expr::mul(vec![sq("a"), sq("x")]);
        let linear = Expr::mul(vec![sq("a"), Expr::sym("x")]);
        for op in [RelOp::Eq, RelOp::Lt, RelOp::Ge] {
            let equation = Expr::rel(op, mixed.clone(), sq("x"));
            assert_eq!(quadratic(&equation), Some("param_quadratic_degree"));
            let lhs = Expr::add(vec![mixed.clone(), linear.clone()]);
            assert_eq!(quadratic(&Expr::rel(op, lhs, mixed.clone())), None);
        }
    }

    #[test]
    fn branch_presentation_preserves_constraints_other_than_the_displayed_guards() {
        let mut domain = Domain::real();
        domain.insert(Constraint::positive(Expr::sym("x")));
        domain.insert(Constraint::zero(Expr::sym("a")));
        let branch = ConditionalBranch::new(
            Condition::from_guards([Guard::zero(Expr::sym("a"))]),
            vec![],
            Answer::Identity(Domain::real()),
            domain,
            Confidence::Proved,
        );
        let shown = additional_domain(&branch);
        assert_eq!(branch.domain.constraints.len(), 2);
        assert_eq!(render_detail::render_domain(&shown, Locale::En), "ℝ; x > 0");
    }

    #[test]
    fn a_single_parameter_value_is_an_equality_in_text_and_math() {
        let var = SymbolId::new("a");
        let intervals = [Interval::point(Expr::int(-1))];
        let eq = Expr::rel(RelOp::Eq, Expr::sym("a"), Expr::int(-1));
        assert_eq!(render_inequality::interval_text(&var, &intervals), "a = -1");
        assert_eq!(
            render_inequality::interval_spans(&var, &intervals),
            [TextSpan::math(expr_to_display(&eq))]
        );
        assert_eq!(render_inequality::interval_text(&var, &[]), "a ∈ ∅");
    }
}
