//! Quantifiers range over the declared domains, including at singular fibers.
#![allow(clippy::expect_used)]

use math_core::{
    Answer, BaseSet, Bound, Expr, Interval, Opts, Solution, StepKind, parse_protocol,
    solve_with_report, to_expr, verify,
};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).expect("protocol")).expect("expression")
}

fn solve(input: &str) -> Solution {
    let (sol, report) = solve_with_report(&expr(input), &Opts::default()).expect("solvable");
    assert!(report.passed(), "{input}: {report:?}");
    sol
}

fn replay_on(mut sol: Solution, input: &str) -> bool {
    sol.problem = expr(input);
    for step in &mut sol.steps {
        step.before = sol.problem.clone();
        if step.kind == StepKind::Conclusion {
            step.after = sol.problem.clone();
        }
    }
    verify(&sol).passed()
}

fn quantified(domain: &str, first: &str, second: &str) -> String {
    format!(
        "{{function({{forall_rel}},{{function({{set_in}},{{b}},{{{domain}}})}},{{function({{exists_rel}},{{function({{tuple_expr}},{{x}},{{y}})}},{{system({{{first}}},{{{second}}})}})}})}}"
    )
}

const REAL: &str = "function({set_R},{0})";
const POSITIVE: &str = "function({interval_cc},{1},{2})";

#[test]
fn singular_values_outside_the_binder_do_not_constrain_the_parameter() {
    let problem = |d| quantified(d, "=({x},{0})", "=({b*y},{a})");
    let bounded = problem(POSITIVE);
    let all = solve(&bounded);
    assert!(matches!(&all.answer, Answer::IntervalSet { intervals, .. }
        if intervals == &[Interval::all_reals()]));
    assert!(!replay_on(solve(&problem(REAL)), &bounded));
    assert!(!replay_on(all, &problem(REAL)));
}

#[test]
fn parameter_domain_contributes_its_own_cuts() {
    let core = quantified(POSITIVE, "=({x},{0})", "=({b*y},{a})");
    let restricted = format!(
        "{{function({{set_builder}},{{function({{set_in}},{{a}},{{function({{interval_co}},{{5}},{{8}})}})}},{core})}}"
    );
    let sol = solve(&restricted);
    let iv =
        Interval::new(Bound::closed(Expr::int(5)), Bound::open(Expr::int(8))).expect("interval");
    assert!(matches!(sol.answer, Answer::IntervalSet { intervals, .. } if intervals == [iv]));
    assert!(!replay_on(solve(&core), &restricted));
}

#[test]
fn both_right_hand_sides_must_vanish_at_rank_zero() {
    let lhs = "=({b*x},{0})";
    let rhs = "=({b*y},{a})";
    for problem in [quantified(REAL, lhs, rhs), quantified(REAL, rhs, lhs)] {
        let sol = solve(&problem);
        assert!(matches!(sol.answer, Answer::RootSet { roots, .. }
            if roots.len() == 1 && roots[0].expr == Expr::int(0)));
    }
}

#[test]
fn rank_zero_requires_a_single_witness_for_both_equations() {
    let system = quantified(REAL, "=({b*x},{z^2-1})", "=({b*y},{z-a})")
        .replace("tuple_expr},{x},{y}", "tuple_expr},{x},{y},{z}");
    let sol = solve(&system);
    assert!(matches!(sol.answer, Answer::RootSet { roots, .. }
        if roots.iter().map(|r| &r.expr).eq([&Expr::int(-1), &Expr::int(1)])));
}

#[test]
fn removing_the_singular_point_restores_every_parameter_except_exclusions() {
    let punctured = "function({set_diff},{function({set_R},{0})},{function({set_list},{0})})";
    let core = quantified(punctured, "=({x},{0})", "=({b*y},{a})");
    let wrapped = format!(
        "{{function({{set_builder}},{{function({{set_in}},{{a}},{{{punctured}}})}},{core})}}"
    );
    let hole = Bound::open(Expr::int(0));
    let expected = [
        Interval::new(Bound::neg_inf(), hole.clone()).expect("negative"),
        Interval::new(hole, Bound::pos_inf()).expect("positive"),
    ];
    assert!(
        matches!(solve(&wrapped).answer, Answer::IntervalSet { intervals, .. }
        if intervals == expected)
    );
    assert!(!replay_on(solve(&core), &wrapped));
}

#[test]
fn identically_singular_matrix_cannot_certify_all_parameters() {
    let all = solve(&quantified(REAL, "=({x},{a})", "=({y},{b})"));
    let singular = quantified(REAL, "=({x+y},{a})", "=({2*x+2*y},{b})");
    assert!(!replay_on(all, &singular));
    if let Ok((sol, _)) = solve_with_report(&expr(&singular), &Opts::default()) {
        assert_eq!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        );
    }
}

#[test]
fn a_real_conic_proof_cannot_be_replayed_over_the_integer_lattice() {
    let real = "{function({exists_uniq_rel},{function({set_in},{function({tuple_expr},{x},{y})},{function({set_R2},{0})})},{(2*x-1)^2+y^2=a})}";
    let integer = real.replace("set_R2", "set_Z2");
    assert!(!replay_on(solve(real), &integer));
    // Integer solutions come in distinct pairs (x, y) and (1-x, y).
    if let Ok((sol, _)) = solve_with_report(&expr(&integer), &Opts::default()) {
        assert_eq!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        );
    }
}

#[test]
fn real_tuple_powers_require_the_declared_dimension_and_base() {
    let input = "{function({exists_uniq_rel},{function({set_in},{function({tuple_expr},{x},{y},{z})},{(function({set_R},{0}))^3})},{system({=({x+y+z},{x^2+4y^2})},{=({x+2y+3z},{a})})})}";
    let sol = solve(input);
    assert!(matches!(&sol.answer, Answer::RootSet { roots, .. }
        if roots.len() == 1 && roots[0].expr == Expr::rat(-17, 48)));
    for changed in [
        input.replace("^3", "^2"),
        input.replace("set_R", "set_Z"),
        input.replace("set_R", "set_Q"),
        input.replace("x},{y},{z", "x},{y},{x"),
    ] {
        assert!(!replay_on(sol.clone(), &changed), "{changed}");
    }
}

#[test]
fn unique_conic_parameter_must_lie_in_the_outer_domain() {
    let input = "{function({set_builder},{function({set_in},{a},{function({interval_cc},{1},{2})})},{function({exists_uniq_rel},{function({tuple_expr},{x},{y})},{x^2+y^2=a})})}";
    assert_eq!(
        solve(input).answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    let includes_zero = input.replace("{1},{2}", "{0},{2}");
    assert!(!replay_on(solve(&includes_zero), input));
}

#[test]
fn nested_real_quantifiers_from_the_editor_match_tuple_binders() {
    for (outer, body) in [
        (
            "{function({forall_rel},{function({set_in},{a},{function({set_R},{0})})},{BODY})}",
            "system({=({3x+y},{a})},{=({a x-y},{b})})",
        ),
        (
            "{function({opt_max},{function({set_builder},{z},{BODY})})}",
            "2x^2+2y^2+z^2+x y+x z+y z=4",
        ),
    ] {
        let tuple = outer
            .replace(
                "BODY",
                "function({exists_rel},{function({tuple_expr},{x},{y})},{BODY})",
            )
            .replace("BODY", body);
        let nested = outer
            .replace(
                "BODY",
                "function({exists_rel},{x},{function({exists_rel},{y},{BODY})})",
            )
            .replace("BODY", body);
        let reference = solve(&tuple);
        assert_eq!(solve(&nested).answer, reference.answer);
        assert!(replay_on(reference, &nested));
    }
}

#[test]
fn projection_extrema_must_be_attained_in_the_declared_domain() {
    let full = "{function({opt_max},{function({set_builder},{z},{function({exists_rel},{function({tuple_expr},{x},{y})},{x^2+y^2+z^2=4})})})}";
    let bounded = full.replace(
        "{z}",
        "{function({set_in},{z},{function({interval_cc},{0},{1})})}",
    );
    assert!(!replay_on(solve(full), &bounded));
    assert_eq!(solve(&bounded).answer, Answer::Expr(Expr::int(1)));
    let open = bounded.replace("interval_cc", "interval_co");
    assert!(!replay_on(solve(&bounded), &open));
    assert!(solve_with_report(&expr(&open), &Opts::default()).is_err());
}

#[test]
fn projection_on_integers_uses_the_extreme_feasible_lattice_point() {
    let real = "{function({opt_min},{function({set_builder},{z},{function({exists_rel},{function({tuple_expr},{x},{y})},{x^2+y^2+z^2=5})})})}";
    let integer = real.replace("{z}", "{function({set_in},{z},{function({set_Z},{0})})}");
    assert!(!replay_on(solve(real), &integer));
    assert_eq!(solve(&integer).answer, Answer::Expr(Expr::int(-2)));
    let restricted = integer.replace(
        "function({set_Z},{0})",
        "function({set_diff},{function({set_Z},{0})},{function({set_list},{-2})})",
    );
    assert_eq!(solve(&restricted).answer, Answer::Expr(Expr::int(-1)));
}

#[test]
fn cubic_root_extrema_require_the_roots_to_be_admissible() {
    let all = "{function({opt_max},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{2x^3-a x^2-2 (1-a)^2 x+a*(1-a)^2=0})})}";
    let restricted = all.replace(REAL, "function({interval_cc},{-1},{0})");
    assert!(!replay_on(solve(all), &restricted));
}

#[test]
fn elimination_keeps_outer_bounds_when_every_parameter_is_feasible() {
    for pair in [
        "system({=({y},{x})},{=({x^3},{a})})",
        "system({=({abs({y})},{x})},{=({x},{a^2+1})})",
    ] {
        let body = format!(
            "{{function({{exists_rel}},{{function({{tuple_expr}},{{x}},{{y}})}},{{{pair}}})}}"
        );
        let wrapped = format!(
            "{{function({{set_builder}},{{function({{set_in}},{{a}},{{{POSITIVE}}})}},{body})}}"
        );
        let expected = Interval::new(Bound::closed(Expr::int(1)), Bound::closed(Expr::int(2)))
            .expect("interval");
        let sol = solve(&wrapped);
        assert!(
            matches!(&sol.answer, Answer::IntervalSet { intervals, .. }
            if intervals == &[expected]),
            "{pair}: {:?}",
            sol.answer
        );
        assert!(!replay_on(solve(&body), &wrapped));
    }
}

#[test]
fn singular_values_outside_the_integer_lattice_are_ignored() {
    let real = quantified(REAL, "=({x},{0})", "=({(2*b-1)*y},{a})");
    let integer = real.replace("set_R", "set_Z");
    assert!(!replay_on(solve(&real), &integer));
    assert!(
        matches!(solve(&integer).answer, Answer::IntervalSet { intervals, .. }
        if intervals == [Interval::all_reals()])
    );
}

const INTEGER_X: &str = "function({set_in},{x},{function({set_Z},{0})})";

fn integer_query(tag: &str, body: &str) -> String {
    format!("{{function({{{tag}}},{{{INTEGER_X}}},{{{body}}})}}")
}

#[path = "v43_param_domains/lattice.rs"]
mod lattice;

#[test]
fn a_trigonometric_range_substitution_must_cover_the_declared_domain() {
    let all = "{function({exists_rel},{function({set_in},{x},{function({set_R},{0})})},{system({=({1+a*cos({x})},{(a+1)^2})},{function({set_in},{a},{function({set_Z},{0})})})})}";
    let point = all.replace(REAL, "function({interval_cc},{0},{0})");
    assert!(!replay_on(solve(all), &point));
    let hole = all.replace(
        "function({set_Z},{0})",
        "function({set_diff},{function({set_Z},{0})},{function({set_list},{0})})",
    );
    assert!(!replay_on(solve(all), &hole));
}

fn pair_count(first: &str, second: &str, count: usize) -> String {
    format!(
        "{{function({{card_set}},{{function({{set_builder}},{{function({{tuple_expr}},{{x}},{{y}})}},{{system({{{first}}},{{{second}}})}})}})={count}}}"
    )
}

#[test]
fn elimination_keeps_fibers_where_the_pivot_and_rhs_vanish() {
    let unique = pair_count("=({x*y},{0})", "=({x},{a})", 1);
    let none = pair_count("=({x*y},{0})", "=({x},{a})", 0);
    let pole = pair_count("=({x*y},{1})", "=({x},{a})", 0);
    assert!(!replay_on(solve(&pole), &none));
    assert!(matches!(solve(&none).answer, Answer::NoSolution { .. }));
    assert_eq!(
        solve(&unique).answer,
        solve(&pair_count("=({x},{a})", "=({x*y},{0})", 1)).answer
    );
}

#[test]
fn a_repeated_cubic_can_become_a_triple_root_on_a_single_fiber() {
    let q = pair_count("=({y},{x})", "=({(x-1)^2*(x-a)},{0})", 1);
    assert!(matches!(solve(&q).answer, Answer::RootSet { roots, .. }
        if roots.len() == 1 && roots[0].expr == Expr::int(1)));
}

#[test]
fn cubic_degree_drops_are_checked_at_irrational_parameters() {
    let q = pair_count("=({y},{x})", "=({(a^2-2)*x^3+x^2+1},{0})", 0);
    let expected = pair_count("=({y},{x})", "=({(a^2-2)*x+1},{0})", 0);
    assert!(matches!(solve(&q).answer, Answer::RootSet { roots, .. } if roots.len() == 2));
    assert_eq!(solve(&q).answer, solve(&expected).answer);
}

#[test]
fn shared_quadratic_factor_does_not_hide_the_other_roots_crossing() {
    let left = integer_query("set_builder", "(x+1)*(x-a)=0");
    let right = integer_query("set_builder", "(x+1)*(x-3)=0");
    let problem = format!("{{=({left},{right})}}").replace("set_Z", "set_R");
    assert!(
        matches!(solve(&problem).answer, Answer::RootSet { roots, .. }
        if roots.len() == 1 && roots[0].expr == Expr::int(3))
    );
}

#[path = "v43_param_domains/claims.rs"]
mod claims;

#[path = "v43_param_domains/trees.rs"]
mod trees;
