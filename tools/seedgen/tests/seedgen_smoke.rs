//! Determinism, monotonicity, invariant, and 1,000-seed sweep tests for `seedgen`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use math_core::{Answer, parse_protocol, solve, to_expr, verify};
use math_steps::{Locale, render_solution, render_unsupported};
use seedgen::inspect::inspect_problem;
use seedgen::rng::sample_log_uniform;
use seedgen::{Tier, Topic, difficulty_score, generate, generate_for_topic, sweep_seeds};

#[test]
fn golden_seed_pins_and_replayability() {
    let pins: &[(u64, Tier, Topic, &str, &str)] = &[
        (0, Tier::T0, Topic::Arithmetic, "arith_add_basic", "{2+3}"),
        (7, Tier::T0, Topic::Arithmetic, "arith_sub", "{1-4}"),
        (150, Tier::T1, Topic::Linear, "linear_one_step", "{x-6=3}"),
        (
            3_500,
            Tier::T2,
            Topic::Quadratic,
            "quad_monic_int",
            "{x^2+2*x-8=0}",
        ),
        (
            42_000,
            Tier::T3,
            Topic::Polynomials,
            "rational_simplify",
            "{frac({x^2-x-2},{x^2+4*x+3})}",
        ),
        (
            420_000,
            Tier::T4,
            Topic::Inequalities,
            "ineq_rational_zero",
            "{frac({x+1},{x+4})<0}",
        ),
        (
            3_141_592,
            Tier::T5,
            Topic::Derivatives,
            "deriv_poly",
            "{derivation_diff({x},{2*x^3+2*x^2-2*x+2})}",
        ),
        (
            25_000_000,
            Tier::T6,
            Topic::Integrals,
            "int_usub_exp",
            "{integral({2*x*\\e^(x^2+2)})}",
        ),
        (
            1_500_000_000,
            Tier::T8,
            Topic::Stress,
            "stress_iterated_double",
            "{integral_def({1},{5},{integral_def({1},{5},{5*x^2+5*y+3*x*y})})}",
        ),
    ];
    for &(seed, tier, topic, subfamily, protocol) in pins {
        let p = generate(seed);
        assert_eq!(p.seed, seed);
        assert_eq!(p.tier, tier);
        assert_eq!(p.topic, topic);
        assert_eq!(p.subfamily, subfamily);
        assert_eq!(p.protocol, protocol);
        assert_eq!(p, generate(seed));
    }
}

#[test]
fn tier_bounds_and_difficulty_monotonicity_invariants() {
    for tier in Tier::ALL {
        assert_eq!(Tier::from_seed(tier.start()), tier);
        assert_eq!(Tier::from_seed(tier.sample_end()), tier);
        assert!(tier.start() < tier.sample_end());
    }
    let probes = [
        0,
        1,
        50,
        99,
        100,
        500,
        999,
        1_000,
        5_000,
        9_999,
        10_000,
        50_000,
        99_999,
        100_000,
        500_000,
        999_999,
        1_000_000,
        5_000_000,
        9_999_999,
        10_000_000,
        50_000_000,
        99_999_999,
        100_000_000,
        500_000_000,
        999_999_999,
        1_000_000_000,
        1_500_000_000,
        i32::MAX as u64,
        (i32::MAX as u64) + 1_000_000,
        u64::MAX,
    ];
    let mut prev = 0u8;
    for seed in probes {
        let score = difficulty_score(seed);
        assert!(
            score >= prev && score <= 100,
            "non-monotonic score at {seed}"
        );
        prev = score;
    }
    assert_eq!(difficulty_score(0), 0);
    assert_eq!(difficulty_score(i32::MAX as u64), 100);
    assert_eq!(difficulty_score(u64::MAX), 100);
}

#[test]
fn t7_returns_clean_m4_pending_placeholder() {
    for seed in [100_000_000, 123_456_789, 999_999_999] {
        let problem = generate(seed);
        assert_eq!(problem.tier, Tier::T7);
        assert_eq!(problem.topic, Topic::M4Pending);
        assert_eq!(problem.notes, Some("m4-pending"));
        let ru = inspect_problem(problem.clone(), Locale::Ru);
        let en = inspect_problem(problem, Locale::En);
        assert_eq!(ru.status, "m4_pending");
        assert_eq!(en.status, "m4_pending");
        assert_eq!(ru.locale, "ru");
        assert_eq!(en.locale, "en");
        assert!(ru.error_localized.is_some() && en.error_localized.is_some());
    }
}

#[test]
fn log_uniform_sampler_enforces_tier_and_rejects_disjoint_bounds() {
    for entropy in 1..=64u64 {
        let s = sample_log_uniform(Some(Tier::T6), None, None, entropy);
        assert!(matches!(s, Ok(v) if Tier::from_seed(v) == Tier::T6));
        let r = sample_log_uniform(None, Some(100), Some(9_999), entropy);
        assert!(matches!(r, Ok(v) if (100..=9_999).contains(&v)));
        let any = sample_log_uniform(None, None, None, entropy);
        assert!(matches!(any, Ok(v) if Tier::from_seed(v) != Tier::T7 && v <= i32::MAX as u64));
    }
    assert!(sample_log_uniform(Some(Tier::T0), Some(500), Some(600), 1).is_err());
    assert!(sample_log_uniform(None, Some(200), Some(100), 1).is_err());
}

#[test]
fn pinned_methods_use_canonical_snake_case_slugs() {
    let cases = [
        (0, "arithmetic_standard"),
        (150, "linear_standard"),
        (3_500, "quadratic_factoring"),
        (3_141_592, "deriv_standard"),
        (25_000_000, "integral_substitution"),
        (1_500_000_000, "integral_definite"),
    ];
    for (seed, expected_method) in cases {
        let report = inspect_problem(generate(seed), Locale::En);
        assert_eq!(
            report.status, "ok",
            "seed {seed} failed: {:?}",
            report.error_raw
        );
        assert!(report.verify_passed);
        assert_eq!(report.method, Some(expected_method));
        assert!(!report.steps.is_empty());
        assert!(report.steps.iter().all(|s| !s.explain_key.is_empty()));
    }
}

#[test]
fn topic_focused_is_canonical_replayable_and_metadata_consistent() {
    let sweep = sweep_seeds(16, false);
    assert_eq!(sweep.len(), 16);
    assert!(sweep.windows(2).all(|w| w[0] <= w[1]));

    for &slug in Topic::active_slugs() {
        let topic = Topic::from_name(slug);
        assert!(topic.is_some(), "missing topic slug {slug}");
        let Some(topic) = topic else { continue };
        for local_seed in [0u64, 5, 25, 100] {
            let p = generate_for_topic(topic, local_seed);
            assert_eq!(p.topic, topic);
            assert_eq!(Tier::from_seed(p.seed), p.tier);
            assert_eq!(p.difficulty_score, difficulty_score(p.seed));
            assert_eq!(generate(p.seed), p, "topic seed must replay identically");
            let parsed = parse_protocol(&p.protocol).and_then(|n| to_expr(&n));
            assert!(
                parsed.is_ok(),
                "topic {slug} invalid protocol: {}",
                p.protocol
            );
        }
    }
}

fn check_note_alignment(seed: u64, note: Option<&'static str>, answer: &Answer) {
    match note {
        Some("diverges") => assert!(
            matches!(answer, Answer::Diverges { .. }),
            "seed {seed} tagged diverges but answered {answer:?}"
        ),
        Some("identity") => assert!(
            matches!(answer, Answer::Identity(_)),
            "seed {seed} tagged identity but answered {answer:?}"
        ),
        Some("no-solution") => assert!(
            matches!(answer, Answer::NoSolution { .. }),
            "seed {seed} tagged no-solution but answered {answer:?}"
        ),
        _ => {}
    }
}

fn verify_one_seed(seed: u64, solved_per_tier: &mut BTreeMap<Tier, usize>) {
    let problem = generate(seed);
    let parsed = parse_protocol(&problem.protocol).and_then(|n| to_expr(&n));
    assert!(
        parsed.is_ok(),
        "seed {seed} ({}) invalid protocol: {:?} for {}",
        problem.subfamily,
        parsed.err(),
        problem.protocol
    );
    let Ok(expr) = parsed else { return };
    match solve(&expr, &problem.opts.to_core_opts()) {
        Ok(solution) => {
            let report = verify(&solution);
            assert!(
                report.passed(),
                "seed {seed} ({}) failed verify: {:?} for {}",
                problem.subfamily,
                report,
                problem.protocol
            );
            check_note_alignment(seed, problem.notes, &solution.answer);
            assert!(render_solution(&solution, Locale::Ru).is_ok());
            assert!(render_solution(&solution, Locale::En).is_ok());
            *solved_per_tier.entry(problem.tier).or_insert(0) += 1;
        }
        Err(unsupported) => {
            let ru = render_unsupported(&unsupported, Locale::Ru);
            let en = render_unsupported(&unsupported, Locale::En);
            assert!(!ru.is_empty() && !en.is_empty());
        }
    }
}

#[test]
fn thousand_seed_sweep_meets_per_tier_verification_floors() {
    let mut solved_per_tier = BTreeMap::new();
    for &tier in Tier::active_tiers() {
        let start = tier.start();
        let span = tier.sample_end() - start;
        for k in 0..125u64 {
            let seed = start + (span.saturating_mul(k)) / 124;
            verify_one_seed(seed, &mut solved_per_tier);
        }
    }
    let total: usize = solved_per_tier.values().sum();
    for &tier in Tier::active_tiers() {
        let got = solved_per_tier.get(&tier).copied().unwrap_or(0);
        let floor = match tier {
            Tier::T0 | Tier::T1 | Tier::T2 | Tier::T4 | Tier::T5 | Tier::T8 => 125,
            Tier::T3 | Tier::T6 => 115,
            Tier::T7 => 0,
        };
        assert!(
            got >= floor,
            "tier {} solved {got}/125 (floor {floor})",
            tier.code()
        );
    }
    assert!(total >= 980, "expected >= 980/1000 solved, got {total}");
}
