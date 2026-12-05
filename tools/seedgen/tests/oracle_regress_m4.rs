//! Regression tests for M4 (T7) planted-truth oracles: complex, matrices,
//! series, conics, functions, ODEs, and ladder immutability.

#![forbid(unsafe_code)]

mod oracle_support;

use core::f64::consts::E;
use math_core::ast::{AnalysisMode, ConicKind, ConvergenceVerdict as CV, OdeForm, Parity};
use oracle_support::{TestResult, verdict, verdict_with};
use seedgen::oracle_check::MismatchCode as MC;
use seedgen::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use seedgen::{
    LADDER_VERSION, ProblemOpts, Topic, generate, generate_for_family, generate_for_topic,
};

const P_ADD: &str = "{(1+2*imag({}))+(3-4*imag({}))}";
const P_QUAD: &str = "{x^2+2*x+5=0}";
const P_DET: &str = "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}";
const P_EIG: &str = "{mat({mat_row({2},{0})},{mat_row({0},{3})})}";
const P_GEO: &str = "{sigma_def({n},{0},{inf},{(frac({1},{2}))^n})}";
const P_RAD: &str = "{sigma_def({n},{0},{inf},{(x-2)^n})}";
const P_IVP: &str = "{system({=({derivation_diff({x},{y})},{2*y})},{=({function({y},{0})},{1})})}";

fn ck(p: &str, o: ProblemOpts, k: AnswerKind, t: PlantedTruth, w: Option<MC>) -> TestResult {
    let mut c = BuiltCase::blank();
    c.protocol = p.into();
    c.opts = o;
    c.expected = ExpectedOutcome::Solved(k);
    c.truth = t;
    assert_eq!(verdict(&c)?, w);
    Ok(())
}

fn cxo() -> ProblemOpts {
    ProblemOpts {
        allow_complex: true,
        ..ProblemOpts::default()
    }
}

fn se(v: Option<CV>, r: Option<f64>, s: Option<f64>) -> PlantedTruth {
    PlantedTruth::SeriesExpect {
        verdict: v,
        radius: r,
        sum: s,
    }
}

fn co(k: ConicKind, c: Option<(f64, f64)>) -> PlantedTruth {
    PlantedTruth::ConicExpect { kind: k, center: c }
}

fn fu(p: Parity, xi: Vec<f64>, yi: Option<f64>) -> PlantedTruth {
    PlantedTruth::FuncExpect {
        parity: p,
        x_intercepts: xi,
        y_intercept: yi,
    }
}

fn od(f: OdeForm, ps: Vec<(f64, f64)>, e: Vec<f64>) -> PlantedTruth {
    PlantedTruth::OdeExpect {
        form: f,
        probes: ps,
        singular: e.clone(),
        excluded: e,
    }
}

#[test]
fn ladder_v2_coords_are_immutable_across_t0_t6_and_t8() -> TestResult {
    let pins: &[(&str, &str, u64, u32, &str)] = &[
        ("0", "m1_arith_basic", 0, 0, "{2+3}"),
        ("100", "m1_linear_one_step", 0, 0, "{x-12=9}"),
        ("1000", "m1_quad_monic", 0, 0, "{x^2+5*x+6=0}"),
        ("10000", "m2_poly_expand", 0, 0, "{(2*x-1)*(3*x-3)}"),
        ("100000", "m2_ineq_linear", 0, 0, "{x-4<3*x+2}"),
        ("1000000", "m3_trig_exact", 0, 0, "{cos({frac"),
        ("10000000", "m3_int_poly", 0, 0, "{integral({7*x^2"),
        (
            "1000000000",
            "stress_multi_integrand",
            0,
            0,
            "{integral({3*x^2",
        ),
        (
            "2147483647",
            "stress_system_3x3",
            1147483647,
            10_000,
            "{system({=({x+3*y",
        ),
    ];
    for &(seed, family, local, scale, prefix) in pins {
        let seed: u64 = seed.parse().map_err(|e| format!("{e:?}"))?;
        let p = generate(seed);
        assert_eq!(p.ladder_version, LADDER_VERSION);
        assert_eq!(p.family_id, family, "seed {seed}");
        assert_eq!((p.local_seed, p.scale_bps), (local, scale), "seed {seed}");
        assert!(p.protocol.starts_with(prefix), "seed {seed}");
        let (re, _) = generate_for_family(family, local, Some(scale), p.var)?;
        assert_eq!(re.protocol, p.protocol, "seed {seed}");
    }
    Ok(())
}

#[test]
fn m4_complex_value_pass_and_wrong_fails() -> TestResult {
    let o = ProblemOpts::default();
    let t = PlantedTruth::ComplexValue { re: 4.0, im: -2.0 };
    ck(P_ADD, o, AnswerKind::Expr, t, None)?;
    let t = PlantedTruth::ComplexValue { re: 4.0, im: 0.0 };
    ck(
        P_ADD,
        ProblemOpts::default(),
        AnswerKind::Expr,
        t,
        Some(MC::Value),
    )
}

#[test]
fn m4_complex_polar_pass_and_imag_flip_killed() -> TestResult {
    let o = ProblemOpts {
        analysis_mode: Some(AnalysisMode::ComplexPolar),
        ..ProblemOpts::default()
    };
    let t = PlantedTruth::ComplexValue { re: 3.0, im: 3.0 };
    ck("{3+3*imag({})}", o.clone(), AnswerKind::Complex, t, None)?;
    let t = PlantedTruth::ComplexValue { re: 3.0, im: 4.0 };
    ck("{3+3*imag({})}", o, AnswerKind::Complex, t, Some(MC::Value))
}

#[test]
fn m4_complex_roots_pass_and_count_killed() -> TestResult {
    let o = ProblemOpts {
        allow_complex: true,
        ..ProblemOpts::default()
    };
    let t = PlantedTruth::ComplexRoots(vec![(-1.0, -2.0), (-1.0, 2.0)]);
    ck(P_QUAD, o.clone(), AnswerKind::RootSet, t, None)?;
    let t = PlantedTruth::ComplexRoots(vec![(-1.0, -2.0)]);
    ck(P_QUAD, o, AnswerKind::RootSet, t, Some(MC::RootCount))
}

#[test]
fn m4_matrix_det_and_eigen_pass_and_swap_killed() -> TestResult {
    let t = PlantedTruth::MatrixValues(vec![vec![-2.0]]);
    ck(P_DET, ProblemOpts::default(), AnswerKind::Expr, t, None)?;
    let o = ProblemOpts {
        forced_method: Some("matrix_eigen"),
        ..ProblemOpts::default()
    };
    let t = PlantedTruth::EigenValues(vec![2.0, 3.0]);
    ck(P_EIG, o.clone(), AnswerKind::Eigen, t, None)?;
    let t = PlantedTruth::EigenValues(vec![2.0, 4.0]);
    ck(P_EIG, o, AnswerKind::Eigen, t, Some(MC::Value))
}

#[test]
fn m4_series_expect_pass_and_verdict_flip_killed() -> TestResult {
    let t = se(Some(CV::ConvergesAbsolutely), None, Some(2.0));
    ck(P_GEO, ProblemOpts::default(), AnswerKind::Series, t, None)?;
    let t = se(Some(CV::Diverges), None, None);
    ck(
        P_GEO,
        ProblemOpts::default(),
        AnswerKind::Series,
        t,
        Some(MC::Value),
    )?;
    let o = ProblemOpts {
        forced_method: Some("series_radius"),
        ..ProblemOpts::default()
    };
    let t = se(None, Some(1.0), None);
    ck(P_RAD, o, AnswerKind::Series, t, None)
}

#[test]
fn m4_conic_pass_and_kind_flip_killed() -> TestResult {
    let o = ProblemOpts {
        analysis_mode: Some(AnalysisMode::ConicSection),
        ..ProblemOpts::default()
    };
    let t = co(ConicKind::Circle, Some((0.0, 0.0)));
    ck("{x^2+y^2-1=0}", o.clone(), AnswerKind::Conic, t, None)?;
    let t = co(ConicKind::Ellipse, None);
    ck("{x^2+y^2-1=0}", o, AnswerKind::Conic, t, Some(MC::Value))
}

#[test]
fn m4_func_pass_and_parity_flip_killed() -> TestResult {
    let o = ProblemOpts {
        analysis_mode: Some(AnalysisMode::FunctionProperties),
        ..ProblemOpts::default()
    };
    let t = fu(Parity::Even, vec![-1.0, 1.0], Some(-1.0));
    ck("{x^2-1}", o.clone(), AnswerKind::FunctionAnalysis, t, None)?;
    let t = fu(Parity::Odd, vec![-1.0, 1.0], Some(-1.0));
    ck(
        "{x^2-1}",
        o,
        AnswerKind::FunctionAnalysis,
        t,
        Some(MC::Value),
    )
}

#[test]
fn m4_ode_ivp_pass_and_probe_shift_killed() -> TestResult {
    let o = ProblemOpts::default();
    let t = od(OdeForm::Particular, vec![(0.5, E), (1.0, E * E)], vec![0.0]);
    ck(P_IVP, o, AnswerKind::Ode, t, None)?;
    let t = od(OdeForm::Particular, vec![(0.5, 999.0)], vec![0.0]);
    ck(
        P_IVP,
        ProblemOpts::default(),
        AnswerKind::Ode,
        t,
        Some(MC::Residual),
    )?;
    let t = od(OdeForm::Explicit, vec![], vec![0.0]);
    ck(
        P_IVP,
        ProblemOpts::default(),
        AnswerKind::Ode,
        t,
        Some(MC::Value),
    )
}

#[test]
fn m4_ode_tamper_is_caught() -> TestResult {
    use math_core::ast::RelOp;
    let t = od(OdeForm::Particular, vec![(1.0, E * E)], vec![0.0]);
    let mut c = BuiltCase::blank();
    c.protocol = P_IVP.into();
    c.expected = ExpectedOutcome::Solved(AnswerKind::Ode);
    c.truth = t;
    assert_eq!(verdict(&c)?, None);
    let m = verdict_with(&c, |s| {
        if let math_core::ast::Answer::Ode(ode) = &mut s.answer {
            ode.relation = math_core::ast::Expr::rel(
                RelOp::Eq,
                math_core::ast::Expr::int(0),
                math_core::ast::Expr::int(1),
            );
        }
    })?;
    assert_eq!(m, Some(MC::Residual));
    Ok(())
}

#[test]
fn m4_malformed_plants_are_rejected() -> TestResult {
    let t = PlantedTruth::MatrixValues(vec![vec![1.0], vec![1.0, 2.0]]);
    ck(
        "{1+1}",
        ProblemOpts::default(),
        AnswerKind::Expr,
        t,
        Some(MC::TruthShape),
    )?;
    let t = PlantedTruth::ComplexRoots(vec![(-1.0, 2.0), (-1.0, -2.0)]);
    ck(P_QUAD, cxo(), AnswerKind::RootSet, t, Some(MC::TruthShape))?;
    ck(
        P_GEO,
        ProblemOpts::default(),
        AnswerKind::Series,
        se(None, None, None),
        Some(MC::TruthShape),
    )?;
    let t = od(OdeForm::Particular, vec![], vec![]);
    ck(
        P_IVP,
        ProblemOpts::default(),
        AnswerKind::Ode,
        t,
        Some(MC::TruthShape),
    )
}

#[test]
fn m4_problem_opts_convert_all_flags() -> TestResult {
    let o = cxo();
    assert!(o.to_core_opts().allow_complex());
    assert!(ProblemOpts::default().is_default());
    Ok(())
}

#[test]
fn m4_topics_round_trip_through_names() -> TestResult {
    assert_eq!(Topic::active_slugs().len(), 21);
    assert_eq!(Topic::from_name("matrices"), Some(Topic::Matrices));
    assert_eq!(generate_for_topic(Topic::Odes, 3)?.topic, Topic::Odes);
    assert_eq!(Topic::from_name("m4"), None);
    Ok(())
}
