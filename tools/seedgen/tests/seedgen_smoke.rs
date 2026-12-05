//! Determinism, monotonicity, planted-truth oracle, FD drift, and coverage tests for `seedgen`.

#![forbid(unsafe_code)]

use math_core::ast::Expr;
use math_core::{parse_protocol, to_expr};
use math_steps::Locale;
use seedgen::coverage::{run_coverage, scale_for_sample};
use seedgen::inspect::inspect_case;
use seedgen::known_gaps::match_known_gap;
use seedgen::oracle_check::MismatchCode;
use seedgen::oracle_eval::{approx_eq, eval};
use seedgen::registry::{FamilySpec, GenCtx, all_families, build_family, default_scale_bps};
use seedgen::rng::sample_log_uniform;
use seedgen::{
    BuiltCase, ExpectedOutcome, LADDER_VERSION, PlantedTruth, Tier, Topic, difficulty_score,
    families_in_tier, generate, generate_case, generate_for_family, generate_for_topic,
    progress_bps, route_family, routing_digest, sweep_seeds,
};

type TestResult = Result<(), String>;

#[test]
fn seed_zero_is_pinned_and_replay_triple_is_exact() -> TestResult {
    let p0 = generate(0);
    assert_eq!(p0.ladder_version, LADDER_VERSION);
    assert_eq!(p0.seed, Some(0));
    assert_eq!(p0.tier, Tier::T0);
    assert_eq!(p0.difficulty_score, 0);
    assert_eq!(p0.family_id, "m1_arith_basic");
    assert_eq!(p0.local_seed, 0);
    assert_eq!(p0.scale_bps, 0);
    assert_eq!(p0.protocol, "{2+3}");

    for seed in [
        0,
        7,
        150,
        3_500,
        42_000,
        420_000,
        3_141_592,
        25_000_000,
        1_500_000_000,
    ] {
        let p = generate(seed);
        assert_eq!(p, generate(seed));
        let (replayed, _) =
            generate_for_family(p.family_id, p.local_seed, Some(p.scale_bps), p.var)?;
        assert_eq!(replayed.protocol, p.protocol);
        assert_eq!(replayed.opts, p.opts);
        assert_eq!(replayed.expected, p.expected);
    }
    Ok(())
}

#[test]
fn tier_bounds_progress_and_difficulty_are_monotonic_across_u64() {
    for tier in Tier::ALL {
        assert_eq!(Tier::from_seed(tier.start()), tier);
        assert_eq!(Tier::from_seed(tier.sample_end()), tier);
        assert_eq!(progress_bps(tier, tier.start()), 0);
        assert_eq!(progress_bps(tier, tier.sample_end()), 10_000);
    }
    assert!(route_family(Tier::T0, 0, &[]).is_none());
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
        assert!(score >= prev && score <= 100, "non-monotonic at {seed}");
        prev = score;
    }
    assert_eq!(difficulty_score(0), 0);
    assert_eq!(difficulty_score(i32::MAX as u64), 100);
    assert_eq!(difficulty_score(u64::MAX), 100);
}

#[test]
fn adding_dummy_family_never_changes_existing_family_coordinates() -> TestResult {
    fn dummy_build(_ctx: &mut GenCtx) -> BuiltCase {
        BuiltCase {
            protocol: "{1+1}".to_owned(),
            opts: Default::default(),
            expected: ExpectedOutcome::Pending,
            truth: PlantedTruth::StructuralOnly,
            var: None,
            notes: None,
        }
    }
    static DUMMY: FamilySpec = FamilySpec {
        id: "zzz_dummy_extensibility_probe",
        tier: Tier::T0,
        topic: Topic::Arithmetic,
        difficulty_weight: 999,
        expected_methods: &[],
        tags: &[],
        allowed_vars: &[],
        build: dummy_build,
    };

    let mut before = Vec::new();
    for &f in all_families() {
        let (p, _) = build_family(f, 7, 4_200, None, None)?;
        before.push((f.id, p.protocol, p.opts, p.expected));
    }
    let mut expanded = families_in_tier(Tier::T0);
    expanded.push(&DUMMY);
    assert!(route_family(Tier::T0, 99, &expanded).is_some());
    for (id, proto, opts, exp) in before {
        let (p, _) = generate_for_family(id, 7, Some(4_200), None)?;
        assert_eq!((p.protocol, p.opts, p.expected), (proto, opts, exp));
    }
    Ok(())
}

#[test]
fn non_t7_claiming_pending_is_rejected_by_oracle() {
    let (problem, mut built) = generate_case(0);
    assert_eq!(problem.tier, Tier::T0);
    built.expected = ExpectedOutcome::Pending;
    built.truth = PlantedTruth::StructuralOnly;
    let rep = inspect_case(problem, &built, Locale::En);
    assert!(rep.is_hard_error() && !rep.oracle_passed);
    assert_eq!(
        rep.oracle_mismatch.map(|m| m.code),
        Some(MismatchCode::OutcomeKind)
    );
}

#[test]
fn every_family_passes_shape_soundness_and_var_axis() -> TestResult {
    for &spec in all_families() {
        for k in 0..5usize {
            let scale = scale_for_sample(k, 5);
            let (problem, built) = build_family(spec, k as u64, scale, None, None)?;
            assert_ne!(
                built.expected,
                ExpectedOutcome::Pending,
                "no registered family may claim Pending ({})",
                spec.id
            );
            assert_eq!(
                built.truth.shape_error(built.expected),
                None,
                "malformed plant in {} seed {k}",
                spec.id
            );
            let gap = match_known_gap(&problem, &built);
            let report = inspect_case(problem, &built, Locale::En);
            let ok = !report.is_hard_error() && report.oracle_passed;
            assert_eq!(
                ok,
                gap.is_none(),
                "family {} seed {k} gap={:?}: status={} mismatch={:?} proto={}",
                spec.id,
                gap.map(|g| g.id),
                report.status,
                report.oracle_mismatch,
                report.problem.protocol
            );
        }
        for &var in spec.allowed_vars {
            for seed in 0..3u64 {
                let (problem, built) = build_family(
                    spec,
                    seed,
                    scale_for_sample(seed as usize, 3),
                    Some(var),
                    None,
                )?;
                let gap = match_known_gap(&problem, &built);
                let report = inspect_case(problem, &built, Locale::Ru);
                let ok = !report.is_hard_error() && report.oracle_passed;
                assert_eq!(
                    ok,
                    gap.is_none(),
                    "family {} var {var} seed {seed} gap={:?}: mismatch={:?} proto={}",
                    spec.id,
                    gap.map(|g| g.id),
                    report.oracle_mismatch,
                    report.problem.protocol
                );
            }
        }
    }
    Ok(())
}

#[test]
fn fd_planted_bodies_match_parsed_protocol_bodies() -> TestResult {
    for &spec in all_families() {
        if spec.tier == Tier::T7 {
            continue;
        }
        for k in 0..8u64 {
            let (problem, built) = build_family(spec, k, default_scale_bps(k * 25), None, None)?;
            let (planted, points) = match &built.truth {
                PlantedTruth::DerivFiniteDiff1 { body, points } => (body, points),
                PlantedTruth::AntiderivFiniteDiff { integrand, points } => (integrand, points),
                _ => continue,
            };
            let node = parse_protocol(&problem.protocol).map_err(|e| format!("{e:?}"))?;
            let parsed = to_expr(&node).map_err(|e| format!("{e:?}"))?;
            let inner = match &parsed {
                Expr::Deriv { body, .. } | Expr::Integral { body, .. } => body.as_ref(),
                other => {
                    return Err(format!(
                        "unexpected FD protocol AST in {}: {other:?}",
                        spec.id
                    ));
                }
            };
            let var = built.var.unwrap_or("x");
            let mut matched = 0usize;
            for &pt in points {
                let env = [(var, pt)];
                if let Ok(want) = eval(planted, &env) {
                    let got = eval(inner, &env)
                        .map_err(|e| format!("drift eval error in {} at {pt}: {e:?}", spec.id))?;
                    assert!(
                        approx_eq(got, want, 1e-9),
                        "FD drift in {} at {pt}: parsed={got}, planted={want}",
                        spec.id
                    );
                    matched += 1;
                }
            }
            assert!(matched >= 6, "too few FD drift points in {}", spec.id);
        }
    }
    Ok(())
}

#[test]
fn t7_m4_ladder_version_3_topic_and_digest_invariants() -> TestResult {
    for seed in [100_000_000, 123_456_789, 999_999_999] {
        let (problem, built) = generate_case(seed);
        assert_eq!(problem.tier, Tier::T7);
        assert!(
            families_in_tier(Tier::T7)
                .iter()
                .any(|f| f.topic == problem.topic),
            "{}",
            problem.topic.slug()
        );
        let ru = inspect_case(problem.clone(), &built, Locale::Ru);
        let en = inspect_case(problem, &built, Locale::En);
        assert!(!ru.is_hard_error() && !en.is_hard_error());
        assert!(ru.oracle_passed && en.oracle_passed);
        assert!(ru.status == "ok" || ru.status == "out_of_scope");
    }
    for entropy in 1..=64u64 {
        let s = sample_log_uniform(Some(Tier::T6), None, None, entropy);
        assert!(matches!(s, Ok(v) if Tier::from_seed(v) == Tier::T6));
        let r = sample_log_uniform(None, Some(100), Some(9_999), entropy);
        assert!(matches!(r, Ok(v) if (100..=9_999).contains(&v)));
    }
    assert!(sample_log_uniform(Some(Tier::T0), Some(500), Some(600), 1).is_err());

    for &slug in Topic::active_slugs() {
        let topic = Topic::from_name(slug).ok_or_else(|| format!("missing topic {slug}"))?;
        let p = generate_for_topic(topic, 3)?;
        assert_eq!(p.topic, topic);
    }
    // Two independent generation passes agree bit-for-bit; digest is sensitive to seed slices.
    let seeds = sweep_seeds(64, false);
    assert_eq!(seeds.len(), 64);
    assert!(seeds.windows(2).all(|w| w[0] <= w[1]));
    let pass_a: Vec<_> = seeds.iter().copied().map(generate).collect();
    let pass_b: Vec<_> = seeds.iter().copied().map(generate).collect();
    assert_eq!(pass_a, pass_b);
    assert_ne!(routing_digest(&seeds), routing_digest(&seeds[1..]));

    // Pinned bit-exact 10,000-seed routing+protocol digest for LADDER_VERSION = 3 (zero f64/solve).
    let sweep10k = sweep_seeds(10_000, true);
    assert_eq!(sweep10k.len(), 10_000);
    let digest = routing_digest(&sweep10k);
    assert_eq!(
        (LADDER_VERSION, digest),
        (3, 0xdb67_b48b_186b_c607),
        "10k digest mismatch (got 0x{digest:016x}); bump LADDER_VERSION when family set changes"
    );
    for (seed, scale) in [(116, 5_829), (192, 9_648)] {
        let spec = seedgen::find_family("m2_sys_general").ok_or("missing m2_sys_general")?;
        let (p, b) = build_family(spec, seed, scale, None, None)?;
        let rep = inspect_case(p, &b, Locale::En);
        assert!(
            !rep.is_hard_error() && rep.oracle_passed,
            "m2_sys_general ({seed}, {scale}) failed: {:?}",
            rep.oracle_mismatch
        );
    }
    Ok(())
}

#[test]
fn coverage_audit_16_samples_passes() {
    let report = run_coverage(16, 50, false);
    assert!(
        report.passed,
        "coverage failed:\n  hard_err={} oracle_fail={} var_fail={}\n  unexp_pass={:?} stale_gaps={:?}\n  missing_methods={:?} stale_m={:?} exp_m={:?}\n  unlisted_rules={:?} stale_rules={:?}\n  div={:?} lat={:?}",
        report.hard_errors,
        report.oracle_failures,
        report.var_axis_failures,
        report.xfail_unexpected_passes,
        report.xfail_stale_gaps,
        report.methods_missing,
        report.methods_stale_allowlist,
        report.expected_method_violations,
        report.rules_unlisted_zero_hit,
        report.rules_stale_allowlist,
        report.diversity_violations,
        report.latency_violations,
    );
}
