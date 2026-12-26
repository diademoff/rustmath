//! Lattice projection, including strict bounds and undefined points.
#![allow(clippy::panic)]

use super::{expr, integer_query, replay_on, solve};
use math_core::canon::interval::cmp_endpoint;
use math_core::{Answer, Bound, Condition, Endpoint, Expr, Interval, Opts, solve_with_report};
use proptest::prelude::*;
use proptest::test_runner::{Config, RngSeed};

#[test]
fn lattice_projections_are_invariant_under_integer_translation() {
    let expected =
        Interval::new(Bound::open(Expr::int(-1)), Bound::open(Expr::int(1))).expect("range");
    for shift in [-4_000_003, -201, 1, 201, 4_000_003] {
        let body = format!("(2*x-({shift}))^2+a^2<2");
        let q = integer_query("exists_rel", &body);
        assert!(
            matches!(solve(&q).answer, Answer::IntervalSet { intervals, .. }
            if intervals == [expected.clone()]),
            "{q}"
        );
        let closed = integer_query("exists_rel", &body.replace("<2", "<=1"));
        assert!(
            matches!(solve(&closed).answer, Answer::RootSet { roots, .. }
            if roots.len() == 1 && roots[0].expr == Expr::int(0)),
            "{closed}"
        );
        assert!(!replay_on(solve(&q), &closed));
    }
}

#[test]
fn lattice_counterexamples_define_universality_and_set_comparison() {
    let nonnegative = integer_query("forall_rel", "(2*x-201)^2+a^2>=2");
    let left = integer_query("set_builder", "(2*x-201)^2+a^2<2");
    let empty = integer_query("set_builder", "x^2<0");
    let expected = [
        Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(-1))).expect("negative"),
        Interval::new(Bound::closed(Expr::int(1)), Bound::pos_inf()).expect("positive"),
    ];
    for q in [
        nonnegative,
        format!("{{function({{set_subset}},{left},{empty})}}"),
        format!("{{=({left},{empty})}}"),
    ] {
        let sol = solve(&q);
        assert!(
            matches!(&sol.answer, Answer::IntervalSet { intervals, .. }
            if intervals == &expected),
            "{q}: {:?}",
            sol.answer
        );
    }
}

#[test]
fn an_unbounded_discrete_projection_cannot_be_filled_in_as_intervals() {
    let q = integer_query("exists_rel", "system({>=({x},{1})},{=({x},{a})})");
    let all = integer_query("exists_rel", "x>=a");
    assert!(!replay_on(solve(&all), &q));
    assert!(solve_with_report(&expr(&q), &Opts::default()).is_err());
}

#[test]
fn integer_counts_with_moving_or_fixed_endpoints_survive_translation() {
    for (body, target) in [
        ("system({>=({x},{2})},{<({x},{a})})", "=3"),
        ("x*(x-4)+a^2*(a+4)<=a*x*(a+1)", "<=4"),
        (
            "system({<=({abs({2*x-a})+abs({x+a})},{6})},{>=({3*x^2+2*x-4*a},{0})})",
            "<=3",
        ),
    ] {
        let normal = count_integers(body, target);
        let shifted = count_integers(&body.replace('x', "(x-100)"), target);
        assert_eq!(solve(&normal).answer, solve(&shifted).answer, "{body}");
    }
}

fn count_integers(body: &str, test: &str) -> String {
    format!(
        "{{function({{card_set}},{}){test}}}",
        integer_query("set_builder", body)
    )
}

#[test]
fn integer_width_equal_to_threshold_distinguishes_open_and_closed_ends() {
    let count = count_integers("system({>({x},{a})},{<({x},{a+4})})", "<=3");
    let q = format!(
        "{{function({{set_builder}},{{function({{set_in}},{{a}},{{function({{interval_cc}},{{-1}},{{1}})}})}},{count})}}"
    );
    let sol = solve(&q);
    assert!(matches!(&sol.answer, Answer::RootSet { roots, .. }
        if roots.iter().map(|r| r.expr.clone()).eq([-1, 0, 1].map(Expr::int))));
    let half_open = q.replace(">({x}", ">=({x}");
    assert!(!replay_on(sol, &half_open));
    assert!(matches!(
        solve(&half_open).answer,
        Answer::NoSolution { .. }
    ));
}

#[test]
fn holes_in_a_rational_predicate_remove_only_the_affected_lattice_points() {
    let pole = "(x-201)^2-a^2";
    let pred = format!(
        "system({{>=({{x}},{{200}})}},{{<=({{x}},{{202}})}},{{=({{frac({{{pole}}},{{{pole}}})}},{{1}})}})"
    );
    let q = count_integers(&pred, "=2");
    let sol = solve(&q);
    assert!(matches!(&sol.answer, Answer::RootSet { roots, .. }
        if roots.len() == 1 && roots[0].expr == Expr::int(0)));
    assert!(!replay_on(sol, &count_integers(&pred, "=1")));
}

#[test]
fn integer_counts_match_the_exact_coverage_of_five_closed_ranges() {
    let body = "system({<=({abs({2*x-a})+abs({x+a})},{6})},{>=({3*x^2+2*x-4*a},{0})})";
    let expected = [
        Interval::new(Bound::neg_inf(), Bound::open(Expr::rat(-5, 2))).expect("left"),
        Interval::new(Bound::open(Expr::rat(1, 4)), Bound::pos_inf()).expect("right"),
    ];
    // |2x-a| + |x+a| = max(3|x|, |x-2a|), so only -2 through 2 can occur.
    for q in [body.to_owned(), body.replace('x', "(x+201)")] {
        assert!(matches!(solve(&count_integers(&q, "<=3")).answer,
             Answer::IntervalSet { intervals, .. } if intervals == expected));
    }
}

fn covers(answer: &Answer, p: i64) -> bool {
    let point = Endpoint::Finite(Expr::rat(p, 2));
    let compare =
        |e: &Endpoint| cmp_endpoint(e, &point, &Condition::empty()).expect("ordered endpoint");
    match answer {
        Answer::IntervalSet { intervals, .. } => intervals.iter().any(|iv| {
            let lo = compare(iv.lower().endpoint());
            let hi = compare(iv.upper().endpoint());
            (lo.is_lt() || lo.is_eq() && iv.lower().is_inclusive())
                && (hi.is_gt() || hi.is_eq() && iv.upper().is_inclusive())
        }),
        Answer::RootSet { roots, .. } => roots
            .iter()
            .any(|r| compare(&Endpoint::Finite(r.expr.clone())).is_eq()),
        Answer::NoSolution { .. } => false,
        _ => panic!("expected a parameter set, got {answer:?}"),
    }
}

proptest! {
    #![proptest_config(Config { cases: 48, rng_seed: RngSeed::Fixed(0x4306_1226), ..Config::default() })]
    #[test]
    fn moving_poles_and_boundary_counts_agree_with_enumeration(
        shift in -5000_i64..=5000,
        left in -4_i64..=0, right in 0_i64..=4,
        slope in prop_oneof![-3_i64..=-1, 1_i64..=3],
        closed in any::<bool>(), target in 0_usize..=6
    ) {
        let op = if closed { "<=" } else { "<" };
        let y = format!("(x-({shift}))");
        let body = format!(
            "system({{>=({{{y}}},{{{left}}})}},{{<=({{{y}}},{{{right}}})}},{{{op}({{{slope}*{y}}},{{a}})}},{{=({{frac({{{y}-a}},{{{y}-a}})}},{{1}})}})"
        );
        let q = count_integers(&body, &format!("={target}"));
        let sol = solve(&q);
        // All transitions are integers in [-12, 12]. Check every one,
        // both exterior rays and a midpoint of each intervening cell.
        for p in -25_i64..=25 {
            let n = (left..=right)
                .filter(|&x| (2*x != p) && (2*slope*x < p || closed && 2*slope*x == p))
                .count();
            prop_assert_eq!(covers(&sol.answer, p), n == target, "{} at a={}/2", q, p);
        }
    }
}
