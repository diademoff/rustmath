//! Regression and adversarial soundness tests for the 8 M1-M3 solver/verifier fixes.

use math_core::ast::{
    Answer, BaseSet, Confidence, Constraint, DivergenceKind, Expr, MethodId, Obligation, Opts,
    Solution, VerifyFailure,
};
use math_core::{parse_protocol, solve, to_expr, verify};

type TestResult = Result<(), String>;

fn solve_verified(proto: &str, opts: &Opts) -> Result<Solution, String> {
    let node = parse_protocol(proto).map_err(|e| format!("parse {proto}: {e:?}"))?;
    let expr = to_expr(&node).map_err(|e| format!("to_expr {proto}: {e:?}"))?;
    let sol = solve(&expr, opts).map_err(|e| format!("solve {proto}: {e:?}"))?;
    let rep = verify(&sol);
    if !rep.passed() {
        return Err(format!("verify failed on {proto}: {rep:?}"));
    }
    Ok(sol)
}

#[test]
fn powers_logs_symbolic_log_emits_domain_guard_and_verifies() -> TestResult {
    let sol = solve_verified("{log({25*(x^2+7)},{5})}", &Opts::new())?;
    assert_eq!(sol.method, MethodId::PowersLogsStandard);
    assert!(!sol.domain.constraints.is_empty());
    Ok(())
}

#[test]
fn radical_linear_rhs_negative_discriminant_proves_no_solution() -> TestResult {
    let sol = solve_verified("{root2({x+1})=x+2}", &Opts::new())?;
    assert!(matches!(sol.answer, Answer::NoSolution { .. }));
    assert_eq!(sol.confidence, Confidence::Proved);
    Ok(())
}

#[test]
fn exp_linear_arg_verifies_substituted_log_root() -> TestResult {
    for proto in ["{\\e^(x+3)=4}", "{\\e^(3*x-2)=8}", "{\\e^(2*x)=9}"] {
        let sol = solve_verified(proto, &Opts::new())?;
        assert!(matches!(sol.answer, Answer::RootSet { roots, .. } if roots.len() == 1));
    }
    Ok(())
}

#[test]
fn scaled_and_large_growth_euler_limits_solve_and_verify() -> TestResult {
    for proto in [
        "{lim({x},{inf},{6*(1+frac({6},{x}))^x})}",
        "{lim({x},{inf},{(1+frac({7},{x}))^x})}",
        "{lim({x},{inf},{(1+frac({8},{x}))^x})}",
    ] {
        let sol = solve_verified(proto, &Opts::new())?;
        assert_eq!(sol.method, MethodId::LimitTaylor);
        assert_eq!(sol.confidence, Confidence::Numeric);
    }
    // Verify O(1/x^2) limit at +inf does not suffer f64 cancellation (which breaks at x=1e8).
    let node = parse_protocol("{lim({x},{inf},{x^2*(\\e^(frac({1},{x^2}))-1)})}")
        .map_err(|e| format!("{e:?}"))?;
    let lim_expr = to_expr(&node).map_err(|e| format!("{e:?}"))?;
    let mut ver_sol = solve_verified("{lim({x},{inf},{(1+frac({2},{x}))^x})}", &Opts::new())?;
    ver_sol.problem = lim_expr.clone();
    ver_sol.answer = Answer::Expr(Expr::int(1));
    let mut step = math_core::verify::fixtures::step(
        "limit_numeric",
        lim_expr.clone(),
        Expr::int(1),
        Obligation::LimitCheck,
    );
    step.confidence = Confidence::Numeric;
    ver_sol.steps = vec![step];
    assert!(
        verify(&ver_sol).passed(),
        "O(1/x^2) limit x^2*(e^(1/x^2)-1) -> 1 must pass numeric limit verifier"
    );
    ver_sol.answer = Answer::Expr(Expr::int(0));
    if let Some(step) = ver_sol.steps.first_mut() {
        step.after = Expr::int(0);
    }
    assert!(
        !verify(&ver_sol).passed(),
        "forged limit 0 for x^2*(e^(1/x^2)-1) must fail verification"
    );
    Ok(())
}

#[test]
fn improper_power_and_exp_integrals_verify_across_scales() -> TestResult {
    let s1 = solve_verified(
        "{integral_def({6},{inf},{frac({23},{x^2})},{x})}",
        &Opts::new(),
    )?;
    assert_eq!(s1.method, MethodId::IntegralImproper);
    let s2 = solve_verified(
        "{integral_def({0},{inf},{14*\\e^(-16*x)},{x})}",
        &Opts::new(),
    )?;
    assert_eq!(s2.method, MethodId::IntegralImproper);
    Ok(())
}

#[test]
fn trig_area_across_multiple_cusps_verifies_accurately() -> TestResult {
    let opts = Opts::new().with_area_mode(true);
    let sol = solve_verified("{integral_def({0},{3*pi},{14*cos({2*x})},{x})}", &opts)?;
    assert_eq!(sol.method, MethodId::AreaSplitZeros);
    assert_eq!(sol.answer, Answer::Expr(Expr::int(84)));
    assert_eq!(sol.confidence, Confidence::Numeric);
    // Exact dyadic grid zero at x=0 (midpoint i=32 on [-pi, pi]) must still split and verify.
    let sym = solve_verified("{integral_def({-pi},{pi},{14*sin({2*x})},{x})}", &opts)?;
    assert_eq!(sym.answer, Answer::Expr(Expr::int(56)));
    Ok(())
}

#[test]
fn forged_solutions_are_still_rejected_by_verifier() -> TestResult {
    // 1. Forging NoSolution (even with an injected extra domain constraint x < 0!) on
    // root2(x+1)=x-1 (valid root x=3) must fail NoSolutionUnproved.
    let mut forged_nosol = solve_verified("{root2({x+1})=x-1}", &Opts::new())?;
    forged_nosol
        .domain
        .constraints
        .insert(Constraint::negative(Expr::sym("x")));
    forged_nosol.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    if let Some(last) = forged_nosol.steps.last_mut() {
        last.obligation = Obligation::NoSolutionProof;
    }
    let rep = verify(&forged_nosol);
    let has_unproved = rep
        .step_reports
        .iter()
        .any(|s| s.failure == Some(VerifyFailure::NoSolutionUnproved));
    assert!(
        !rep.passed() && has_unproved,
        "forged radical NoSolution with injected constraint must fail NoSolutionUnproved: {rep:?}"
    );

    // 2. Forging a wrong area (80 instead of 84) on 14*cos(2x) over [0, 3*pi] must fail.
    let opts = Opts::new().with_area_mode(true);
    let mut area_sol = solve_verified("{integral_def({0},{3*pi},{14*cos({2*x})},{x})}", &opts)?;
    area_sol.answer = Answer::Expr(Expr::int(80));
    if let Some(last) = area_sol.steps.last_mut() {
        last.after = Expr::int(80);
    }
    assert!(
        !verify(&area_sol).passed(),
        "forged trig area 80 != 84 must be rejected"
    );

    // 3. Forging a wrong improper integral value must fail.
    let mut imp_sol = solve_verified(
        "{integral_def({6},{inf},{frac({23},{x^2})},{x})}",
        &Opts::new(),
    )?;
    imp_sol.answer = Answer::Expr(Expr::int(4));
    if let Some(last) = imp_sol.steps.last_mut() {
        last.after = Expr::int(4);
    }
    assert!(
        !verify(&imp_sol).passed(),
        "forged improper integral must be rejected"
    );
    Ok(())
}

#[test]
fn forged_eval_bar_step_cannot_bypass_integral_discontinuity() -> TestResult {
    // Forging an EvalBar(-1/x, -1, 1) -> -2 step on integral_def(-1, 1, 1/x^2) must fail
    // DefiniteIntegralDiscontinuity instead of certifying -2 as Proved.
    let int_expr = to_expr(
        &parse_protocol("{integral_def({-1},{1},{frac({1},{x^2})},{x})}")
            .map_err(|e| format!("{e:?}"))?,
    )
    .map_err(|e| format!("{e:?}"))?;
    let bar_expr = to_expr(
        &parse_protocol("{integralrightdash({frac({-1},{x})},{x},{-1},{1})}")
            .map_err(|e| format!("{e:?}"))?,
    )
    .map_err(|e| format!("{e:?}"))?;
    let mut forged = solve_verified("{integralrightdash({x^2},{x},{0},{2})}", &Opts::new())?;
    forged.problem = int_expr;
    forged.answer = Answer::Expr(Expr::int(-2));
    if let Some(step) = forged.steps.first_mut() {
        step.before = bar_expr;
        step.after = Expr::int(-2);
    }
    let rep = verify(&forged);
    let saw_rejection = rep.step_reports.iter().any(|s| {
        matches!(
            s.failure,
            Some(
                VerifyFailure::DefiniteIntegralDiscontinuity
                    | VerifyFailure::StepChainBroken { .. }
            )
        )
    });
    assert!(
        !rep.passed() && saw_rejection,
        "forged EvalBar step on singular integral must be rejected: {rep:?}"
    );
    // Legitimate EvalBar problems still solve and verify as Proved, and forging Diverges fails.
    let mut legit = solve_verified("{integralrightdash({x^2+2*x},{x},{1},{3})}", &Opts::new())?;
    assert_eq!(legit.answer, Answer::Expr(Expr::int(12)));
    assert_eq!(legit.confidence, Confidence::Proved);
    legit.answer = Answer::Diverges {
        kind: DivergenceKind::PosInfinity,
    };
    let div_rep = verify(&legit);
    let saw_mismatch = div_rep
        .step_reports
        .iter()
        .any(|s| s.failure == Some(VerifyFailure::DefiniteIntegralMismatch));
    assert!(
        !div_rep.passed() && saw_mismatch,
        "forged Diverges answer on EvalBar must fail DefiniteIntegralMismatch: {div_rep:?}"
    );
    Ok(())
}

#[test]
fn zero_base_huge_positive_exponent_short_circuits_soundly() -> TestResult {
    let sol = solve_verified("{0^(5^6431564)}", &Opts::new())?;
    assert_eq!(sol.answer, Answer::Expr(Expr::int(0)));
    assert_eq!(sol.confidence, Confidence::Proved);
    let zero_zero = to_expr(&parse_protocol("{0^0}").map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))?;
    assert!(solve(&zero_zero, &Opts::new()).is_err());
    let zero_neg = to_expr(&parse_protocol("{0^(-5)}").map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))?;
    assert!(solve(&zero_neg, &Opts::new()).is_err());
    Ok(())
}
