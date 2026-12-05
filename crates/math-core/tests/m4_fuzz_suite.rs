//! M4-12: deterministic seeded fuzz orchestrator for all seven M4 topics.
//!
//! Default CI runs `500` cases per topic (`3,500`). Setting
//! `RUSTMATH_M4_FULL_FUZZ=1` runs `10,000` per topic (`70,000` cases).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod m4_fuzz;

use m4_fuzz::complex_comb::{run_combinatorics, run_complex};
use m4_fuzz::func_ode::{run_function, run_ode};
use m4_fuzz::matrix_vec::run_matrix_vector;
use m4_fuzz::series_conic::{run_conic, run_series};
use m4_fuzz::{Rng, SEEDS, TOPICS, cases_for, per_topic, report};

type TopicRunner = fn(usize, u64) -> m4_fuzz::TopicStats;
use math_core::ast::{Answer, Completeness, Confidence, Expr, Opts, SymbolId};
use math_core::{solve, verify};

#[test]
fn complex_topic_fuzz() {
    let stats = run_complex(per_topic(), SEEDS[0]);
    report(TOPICS[0], &stats);
}

#[test]
fn combinatorics_topic_fuzz() {
    let stats = run_combinatorics(per_topic(), SEEDS[1]);
    report(TOPICS[1], &stats);
}

#[test]
fn matrix_vector_topic_fuzz() {
    let stats = run_matrix_vector(per_topic(), SEEDS[2]);
    report(TOPICS[2], &stats);
}

#[test]
fn series_topic_fuzz() {
    let stats = run_series(per_topic(), SEEDS[3]);
    report(TOPICS[3], &stats);
}

#[test]
fn conic_topic_fuzz() {
    let stats = run_conic(per_topic(), SEEDS[4]);
    report(TOPICS[4], &stats);
}

#[test]
fn function_topic_fuzz() {
    let stats = run_function(per_topic(), SEEDS[5]);
    report(TOPICS[5], &stats);
}

#[test]
fn ode_topic_fuzz() {
    let stats = run_ode(per_topic(), SEEDS[6]);
    report(TOPICS[6], &stats);
}

#[test]
fn splitmix64_sequence_is_deterministic() {
    let mut left = Rng(SEEDS[0]);
    let mut right = Rng(SEEDS[0]);
    for _ in 0..128 {
        assert_eq!(left.next_u64(), right.next_u64());
    }
    let mut other = Rng(SEEDS[1]);
    assert_ne!(Rng(SEEDS[0]).next_u64(), other.next_u64());
}

#[test]
fn pinned_seed_constants_are_exact() {
    assert_eq!(SEEDS[0], 0x5255_5354_4D34_0001);
    assert_eq!(SEEDS[6], 0x5255_5354_4D34_0007);
    assert_eq!(SEEDS.len(), 7);
}

#[test]
fn smoke_budget_is_three_thousand_five_hundred() {
    assert_eq!(cases_for(false), 3_500);
    assert_eq!(cases_for(false), 500 * 7);
}

#[test]
fn full_budget_is_seventy_thousand() {
    assert_eq!(cases_for(true), 70_000);
    assert_eq!(cases_for(true), 10_000 * 7);
}

#[test]
fn topic_seeds_are_unique() {
    let mut seen = SEEDS.to_vec();
    seen.sort_unstable();
    seen.dedup();
    assert_eq!(seen.len(), SEEDS.len());
}

#[test]
fn topic_labels_match_seed_count() {
    assert_eq!(TOPICS.len(), SEEDS.len());
    assert_eq!(TOPICS[0], "complex");
    assert_eq!(TOPICS[6], "ode");
}

#[test]
fn forged_proved_over_numeric_limit_is_rejected() {
    let n = SymbolId::new("n");
    let body = math_core::ast::Expr::pow(math_core::ast::Expr::rat(1, 2), Expr::Symbol(n.clone()));
    let problem = Expr::sum(body, n, Expr::int(0), Expr::infinity());
    let mut solution = solve(&problem, &Opts::new()).unwrap();
    assert!(verify(&solution).passed());
    solution.confidence = Confidence::Proved;
    if let Some(last) = solution.steps.last_mut() {
        last.confidence = Confidence::Numeric;
    }
    assert!(
        !verify(&solution).passed(),
        "forged Proved must be rejected"
    );
}

#[test]
fn forged_ode_completeness_on_nonlinear_is_rejected() {
    let x = SymbolId::new("x");
    let y = Expr::sym("y");
    let dx = Expr::deriv(y.clone(), Some(x), 1);
    let equation = Expr::rel(math_core::ast::RelOp::Eq, dx, Expr::pow(y, Expr::int(2)));
    let mut solution = solve(&equation, &Opts::new()).unwrap();
    assert!(verify(&solution).passed());
    if let Answer::Ode(ode) = &mut solution.answer {
        assert_eq!(ode.completeness, Completeness::SoundOnly);
        ode.completeness = Completeness::Complete;
    }
    assert!(
        !verify(&solution).passed(),
        "unlicensed ODE completeness must be rejected"
    );
}

#[test]
fn every_topic_generator_produces_cases() {
    let plans: [(&str, TopicRunner); 7] = [
        ("complex", run_complex),
        ("combinatorics", run_combinatorics),
        ("matrix_vector", run_matrix_vector),
        ("series", run_series),
        ("conic", run_conic),
        ("function", run_function),
        ("ode", run_ode),
    ];
    for (index, (name, run)) in plans.into_iter().enumerate() {
        let stats = run(12, SEEDS[index]);
        assert_eq!(stats.generated, 12, "topic {name}");
        assert!(stats.solved > 0, "topic {name} produced no solution");
    }
}
