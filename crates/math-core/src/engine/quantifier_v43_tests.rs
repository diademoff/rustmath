//! Explicit editor quantifiers project onto the free parameter, never the bound variable.
#![allow(clippy::expect_used)]

use crate::{
    Answer, BaseSet, Bound, Constraint, Expr, Interval, Obligation, Opts, Solution, SymbolId,
    Unsupported, parse_protocol, solve_with_report, to_expr, verify,
};

const REAL: &str = "function({set_in},{x},{function({set_R},{0})})";
const POSITIVE: &str = r"function({set_in},{x},{function({interval_oo},{0},{\infty})})";

fn query(name: &str, binder: &str, body: &str) -> String {
    format!("{{function({{{name}}},{{{binder}}},{{{body}}})}}")
}

fn count(binder: &str, body: &str, comparison: &str) -> String {
    let set = query("set_builder", binder, body);
    format!("{{function({{card_set}},{set}){comparison}}}")
}

fn solve(input: &str) -> Solution {
    let expr = to_expr(&parse_protocol(input).expect("protocol")).expect("expression");
    let (sol, report) = solve_with_report(&expr, &Opts::default()).expect("parameter projection");
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.problem, expr);
    sol
}

fn check(input: &str, parameter: &str, intervals: Vec<Interval>) -> Solution {
    let sol = solve(input);
    let var = SymbolId::new(parameter);
    assert_eq!(sol.target_vars.as_slice(), std::slice::from_ref(&var));
    assert_eq!(sol.answer, Answer::IntervalSet { var, intervals });
    sol
}

fn span(lower: Bound, upper: Bound) -> Interval {
    Interval::new(lower, upper).expect("valid interval")
}

#[test]
fn a_constant_predicate_does_not_need_a_dummy_occurrence_of_the_binder() {
    for domain in [REAL, POSITIVE] {
        let half = span(Bound::closed(Expr::int(0)), Bound::pos_inf());
        check(&query("forall_rel", domain, "a>=0"), "a", vec![half]);
        let none = solve(&query("exists_uniq_rel", domain, "a=0"));
        assert_eq!(
            none.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        );
        check(
            &query("nexists_rel", domain, "a=0"),
            "a",
            vec![
                span(Bound::neg_inf(), Bound::open(Expr::int(0))),
                span(Bound::open(Expr::int(0)), Bound::pos_inf()),
            ],
        );
    }
}

#[test]
fn irrelevant_irrational_coefficient_zeros_do_not_block_real_projection() {
    for (name, body) in [
        ("exists_rel", "x^2+(a^2-2)*x-1=0"),
        ("forall_rel", "x^2+2*a*x+a^2+1>0"),
        ("exists_uniq_rel", "x+a^2-2=0"),
    ] {
        check(&query(name, REAL, body), "a", vec![Interval::all_reals()]);
    }
    // The same constant term has actual boundary roots on the positive ray.
    let input = query("exists_rel", POSITIVE, "x+a^2-2=0");
    let expr = to_expr(&parse_protocol(&input).expect("protocol")).expect("expression");
    assert!(solve_with_report(&expr, &Opts::default()).is_err());
}

#[test]
fn positive_ray_minimum_and_tampered_endpoint() {
    let input = query("forall_rel", POSITIVE, "m x^2-4x+3m+1>0");
    let above = span(Bound::open(Expr::int(1)), Bound::pos_inf());
    let mut sol = check(&input, "m", vec![above]);
    let closed = span(Bound::closed(Expr::int(1)), Bound::pos_inf());
    sol.answer = Answer::IntervalSet {
        var: SymbolId::new("m"),
        intervals: vec![closed.clone()],
    };
    assert!(!verify(&sol).passed());
    check(
        &query("forall_rel", POSITIVE, "m*x^2-4*x+3*m+1>=0"),
        "m",
        vec![closed],
    );
}

#[test]
fn unattained_zero_is_allowed_only_on_the_open_ray() {
    let ray = span(Bound::closed(Expr::int(0)), Bound::pos_inf());
    check(&query("forall_rel", POSITIVE, "x^2+a*x>0"), "a", vec![ray]);
    let sol = solve(&query("forall_rel", REAL, "x^2+a*x>0"));
    assert_eq!(
        sol.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
}

#[test]
fn cardinality_one_at_linear_degree_drop() {
    let input = count(REAL, "(1+a) x^2+3a x-1=0", "=1");
    check(&input, "a", vec![Interval::point(Expr::int(-1))]);
}

#[test]
fn cardinality_separates_two_simple_roots_from_one_double_root_and_none() {
    let body = "3x^2-2x+a=0";
    let cut = Expr::rat(1, 3);
    let less = span(Bound::neg_inf(), Bound::open(cut.clone()));
    let more = span(Bound::open(cut.clone()), Bound::pos_inf());
    let mut two = check(&count(REAL, body, "=2"), "a", vec![less.clone()]);
    check(
        &count(REAL, body, "=1"),
        "a",
        vec![Interval::point(cut.clone())],
    );
    check(&count(REAL, body, "=0"), "a", vec![more.clone()]);
    check(&count(REAL, body, "!=1"), "a", vec![less, more]);
    let interval = span(Bound::open(Expr::int(0)), Bound::open(cut));
    check(&count(POSITIVE, body, ">=2"), "a", vec![interval]);
    two.answer = solve(&count(REAL, body, "=0")).answer;
    assert!(!verify(&two).passed());
}

#[test]
fn more_than_two_roots_requires_an_identity_even_with_irrational_discriminant_cuts() {
    let body = "(a^2-6a+8)*x^2+(a^2-4)*x+10-3a-a^2=0";
    for domain in [REAL, POSITIVE] {
        check(
            &count(domain, body, ">2"),
            "a",
            vec![Interval::point(Expr::int(2))],
        );
        let left = span(Bound::neg_inf(), Bound::open(Expr::int(2)));
        let right = span(Bound::open(Expr::int(2)), Bound::pos_inf());
        check(&count(domain, body, "<=2"), "a", vec![left, right]);
    }
}

#[test]
fn counting_a_polynomial_disequality_only_needs_the_identity_locus() {
    for domain in [REAL, POSITIVE] {
        check(
            &count(domain, "x^2+2*a*x+2!=0", ">2"),
            "a",
            vec![Interval::all_reals()],
        );
        let body = "(a-1)*x^2+(a-1)*(2*a*x+2)!=0";
        check(
            &count(domain, body, "=0"),
            "a",
            vec![Interval::point(Expr::int(1))],
        );
    }
    // Universality still requires excluding roots, unlike a cardinality comparison.
    let body = "x^2+2*a*x+1!=0";
    let inside = span(Bound::open(Expr::int(-1)), Bound::open(Expr::int(1)));
    check(&query("forall_rel", REAL, body), "a", vec![inside]);
}

#[test]
fn open_sets_have_infinite_cardinality_but_a_tangency_can_be_a_singleton() {
    let body = "(x-1)^2<=a";
    check(
        &count(REAL, body, ">2"),
        "a",
        vec![span(Bound::open(Expr::int(0)), Bound::pos_inf())],
    );
    check(
        &count(REAL, body, "=1"),
        "a",
        vec![Interval::point(Expr::int(0))],
    );
    check(
        &count(REAL, body, "<1"),
        "a",
        vec![span(Bound::neg_inf(), Bound::open(Expr::int(0)))],
    );
    assert!(matches!(
        solve(&count(REAL, body, "=2")).answer,
        Answer::NoSolution { .. }
    ));
    check(
        &count(REAL, "a=0", ">2"),
        "a",
        vec![Interval::point(Expr::int(0))],
    );
}

#[test]
fn existence_and_nonexistence_are_exact_complements() {
    let body = "a*x^2+2*x+a=0";
    let inside = span(Bound::closed(Expr::int(-1)), Bound::closed(Expr::int(1)));
    check(&query("exists_rel", REAL, body), "a", vec![inside]);
    let left = span(Bound::neg_inf(), Bound::open(Expr::int(-1)));
    let right = span(Bound::open(Expr::int(1)), Bound::pos_inf());
    check(&query("nexists_rel", REAL, body), "a", vec![left, right]);
}

#[test]
fn unique_counts_distinct_roots_and_excludes_identity() {
    let points = [-1, 0, 1].map(|n| Interval::point(Expr::int(n)));
    check(
        &query("exists_uniq_rel", REAL, "a*x^2+2*x+a=0"),
        "a",
        points.to_vec(),
    );
    let left = span(Bound::neg_inf(), Bound::open(Expr::int(0)));
    let right = span(Bound::open(Expr::int(0)), Bound::pos_inf());
    check(
        &query("exists_uniq_rel", REAL, "a*x^2=0"),
        "a",
        vec![left, right],
    );
}

#[test]
fn linear_projection_and_rejected_mutations() {
    let input = query("exists_uniq_rel", POSITIVE, "a*x-1=0");
    let ray = span(Bound::open(Expr::int(0)), Bound::pos_inf());
    let sol = check(&input, "a", vec![ray]);
    let target = Opts::new().with_target_var(SymbolId::new("a"));
    assert!(solve_with_report(&sol.problem, &target).is_ok());
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    assert!(solve_with_report(&sol.problem, &opts).is_err());
    let mut bad = sol.clone();
    bad.target_vars = vec![SymbolId::new("x")];
    assert!(!verify(&bad).passed());
    bad = sol.clone();
    bad.domain.base_set = BaseSet::Complex;
    assert!(!verify(&bad).passed());
    bad = sol;
    bad.answer = Answer::IntervalSet {
        var: SymbolId::new("a"),
        intervals: vec![Interval::point(Expr::int(7))],
    };
    assert!(!verify(&bad).passed());
}

#[test]
fn rejects_unknown_or_partial_domains() {
    for input in [
        query("forall_rel", "x", "x^2+a>0"),
        query("exists_rel", &REAL.replace("set_R", "set_Z"), "x^2=a"),
        query("exists_rel", &REAL.replace("{0}", "{1}"), "x^2=a"),
        query("exists_rel", REAL, "frac({x^2+a},{x})=0"),
        query("forall_rel", REAL, "frac({1},{frac({1},{x-a})})=x-a"),
        query("exists_rel", REAL, "x^2+a+b=0"),
        query("exists_rel", REAL, "x^2+2*a*x+2=0"),
        count(REAL, "x^2=a", "=a"),
        count(REAL, "x^2=a", "=frac({1},{2})"),
    ] {
        let expr = to_expr(&parse_protocol(&input).expect("protocol")).expect("expression");
        assert!(
            solve_with_report(&expr, &Opts::default()).is_err(),
            "{input}"
        );
    }
}

#[test]
fn open_ray_does_not_count_the_origin() {
    let right = span(Bound::open(Expr::int(0)), Bound::pos_inf());
    check(
        &query("exists_uniq_rel", POSITIVE, "x*(x-a)=0"),
        "a",
        vec![right],
    );
    for (name, body) in [("nexists_rel", "x*(x-a)=0"), ("forall_rel", "x*(x-a)>0")] {
        let left = span(Bound::neg_inf(), Bound::closed(Expr::int(0)));
        check(&query(name, POSITIVE, body), "a", vec![left]);
    }
}

#[test]
fn a_double_root_is_unique_but_an_identity_is_not() {
    for (name, body) in [
        ("forall_rel", "a*x^2-a*x^2=0"),
        ("exists_uniq_rel", "(x-a)^2<=0"),
    ] {
        let all = span(Bound::neg_inf(), Bound::pos_inf());
        check(&query(name, REAL, body), "a", vec![all]);
    }
    for body in ["a*x^2-a*x^2=0", "(x-a)^2<0"] {
        let sol = solve(&query("exists_uniq_rel", REAL, body));
        assert!(matches!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        ));
    }
    let left = span(Bound::neg_inf(), Bound::open(Expr::int(0)));
    let right = span(Bound::open(Expr::int(0)), Bound::pos_inf());
    check(
        &query("exists_uniq_rel", REAL, "a*(x-1)^2=0"),
        "a",
        vec![left, right],
    );
}

#[test]
fn projection_is_bound_to_the_query_domain_targets_and_proof() {
    let solution = solve(&query("exists_uniq_rel", REAL, "x-a=0"));
    let mut bad = solution.clone();
    bad.target_vars.push(SymbolId::new("x"));
    assert!(!verify(&bad).passed());
    bad = solution.clone();
    bad.domain
        .insert(Constraint::non_zero(Expr::Symbol(SymbolId::new("a"))));
    assert!(!verify(&bad).passed());
    bad = solution.clone();
    bad.steps[0].obligation = Obligation::NoSolutionProof;
    assert!(!verify(&bad).passed());
    bad = solution.clone();
    let input = query("exists_uniq_rel", REAL, "frac({1},{frac({1},{x-a})})=0");
    let expr = to_expr(&parse_protocol(&input).expect("protocol")).expect("expression");
    bad.problem = expr.clone();
    bad.steps[0].before = expr.clone();
    bad.steps[0].after = expr;
    assert!(!verify(&bad).passed());
    for opts in [
        Opts::new().with_allow_complex(true),
        Opts::new().with_system_vars(vec![SymbolId::new("x")]),
    ] {
        assert!(solve_with_report(&solution.problem, &opts).is_err());
    }
    assert!(matches!(
        solve_with_report(&solution.problem, &Opts::new().with_max_steps(0)),
        Err(Unsupported::StepLimitExceeded { limit: 0, .. })
    ));
}
