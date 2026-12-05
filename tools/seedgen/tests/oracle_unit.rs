//! Unit and end-to-end tests for the independent planted-truth oracle.

#![forbid(unsafe_code)]

mod oracle_support;

use std::collections::BTreeMap;

use math_core::ast::{Answer, Expr, FuncKind};
use oracle_support::{TestResult, case, roots, verdict, verdict_with};
use seedgen::oracle_check::{MismatchCode, Observed, check_case};
use seedgen::oracle_eval::{EvalError, eval};
use seedgen::truth::{
    AnswerKind, ExpectedOutcome, FD_POINTS_DEFAULT, ParamCase, PlantedLinEq, PlantedRoot,
    PlantedTruth,
};

#[test]
fn evaluator_uses_real_conventions() {
    let x = |v: i64| Expr::int(v);
    let cube = Expr::pow(x(-8), Expr::rat(1, 3));
    assert_eq!(eval(&cube, &[]), Ok(-2.0));
    let root = Expr::root(x(3), x(-27));
    assert!(eval(&root, &[]).is_ok_and(|v| (v + 3.0).abs() < 1e-12));
    let acot = Expr::func(FuncKind::Acot, vec![x(-1)]);
    assert!(eval(&acot, &[]).is_ok_and(|v| (v - 0.75 * std::f64::consts::PI).abs() < 1e-12));
    let log = Expr::log(x(8), x(2));
    assert!(eval(&log, &[]).is_ok_and(|v| (v - 3.0).abs() < 1e-12));
    assert_eq!(
        eval(&Expr::func(FuncKind::Sqrt, vec![x(-1)]), &[]),
        Err(EvalError::Domain("sqrt"))
    );
    assert_eq!(
        eval(&Expr::sym("t"), &[("x", 1.0)]),
        Err(EvalError::Unbound("t".to_owned()))
    );
    assert_eq!(
        eval(&Expr::pow(x(0), x(-1)), &[]),
        Err(EvalError::NonFinite)
    );
}

#[test]
fn quadratic_roots_pass_and_mutations_are_killed() -> TestResult {
    let solved = ExpectedOutcome::Solved(AnswerKind::RootSet);
    let good = case("{x^2-5*x+6=0}", solved, roots(&[2.0, 3.0]));
    assert_eq!(verdict(&good)?, None);
    let shifted = case("{x^2-5*x+6=0}", solved, roots(&[2.0, 4.0]));
    assert_eq!(verdict(&shifted)?, Some(MismatchCode::Value));
    let dropped = case("{x^2-5*x+6=0}", solved, roots(&[2.0]));
    assert_eq!(verdict(&dropped)?, Some(MismatchCode::RootCount));
    let wrong_kind = case("{x^2-5*x+6=0}", ExpectedOutcome::NoSolution, roots(&[]));
    assert_eq!(verdict(&wrong_kind)?, Some(MismatchCode::OutcomeKind));
    let perturbed = verdict_with(&good, |s| {
        if let Answer::RootSet { roots, .. } = &mut s.answer
            && let Some(r) = roots.first_mut()
        {
            r.expr = Expr::add(vec![r.expr.clone(), Expr::int(1)]);
        }
    })?;
    assert_eq!(perturbed, Some(MismatchCode::Value));
    Ok(())
}

#[test]
fn double_root_multiplicity_is_checked() -> TestResult {
    let solved = ExpectedOutcome::Solved(AnswerKind::RootSet);
    let planted = |m| {
        PlantedTruth::Roots(vec![PlantedRoot {
            value: 3.0,
            multiplicity: Some(m),
        }])
    };
    assert_eq!(verdict(&case("{x^2-6*x+9=0}", solved, planted(2)))?, None);
    let wrong = verdict(&case("{x^2-6*x+9=0}", solved, planted(1)))?;
    assert_eq!(wrong, Some(MismatchCode::Multiplicity));
    Ok(())
}

#[test]
fn variable_axis_leaks_are_detected() -> TestResult {
    let solved = ExpectedOutcome::Solved(AnswerKind::RootSet);
    let mut on_t = case("{t^2-5*t+6=0}", solved, roots(&[2.0, 3.0]));
    on_t.var = Some("t");
    assert_eq!(verdict(&on_t)?, None);
    let mut leaky = case("{x^2-5*x+6=0}", solved, roots(&[2.0, 3.0]));
    leaky.var = Some("t");
    assert_eq!(verdict(&leaky)?, Some(MismatchCode::VarLeak));
    Ok(())
}

#[test]
fn inequality_boundaries_and_unplanted_endpoints() -> TestResult {
    let solved = ExpectedOutcome::Solved(AnswerKind::IntervalSet);
    let probes = vec![(0.0, true), (3.0, false), (-3.0, false)];
    let truth = |boundaries: Vec<(f64, bool)>| PlantedTruth::Inequality {
        probes: probes.clone(),
        boundaries,
    };
    let good = case(
        "{x^2-4<0}",
        solved,
        truth(vec![(-2.0, false), (2.0, false)]),
    );
    assert_eq!(verdict(&good)?, None);
    let closed = case("{x^2-4<0}", solved, truth(vec![(-2.0, true), (2.0, false)]));
    assert_eq!(verdict(&closed)?, Some(MismatchCode::IntervalBoundary));
    let missing = case("{x^2-4<0}", solved, truth(vec![(2.0, false)]));
    assert_eq!(verdict(&missing)?, Some(MismatchCode::UnplantedEndpoint));
    Ok(())
}

#[test]
fn derivative_and_antiderivative_finite_differences() -> TestResult {
    let x = Expr::sym("x");
    let body = Expr::add(vec![
        Expr::mul(vec![Expr::int(2), Expr::pow(x.clone(), Expr::int(3))]),
        Expr::func(FuncKind::Sin, vec![x.clone()]),
    ]);
    let deriv = PlantedTruth::DerivFiniteDiff1 {
        body: body.clone(),
        points: FD_POINTS_DEFAULT.to_vec(),
    };
    let protocol = "{derivation_diff({x},{2*x^3+sin({x})})}";
    let built = case(protocol, ExpectedOutcome::Solved(AnswerKind::Expr), deriv);
    assert_eq!(verdict(&built)?, None);
    let anti = PlantedTruth::AntiderivFiniteDiff {
        integrand: body,
        points: FD_POINTS_DEFAULT.to_vec(),
    };
    let integral = case(
        "{integral({2*x^3+sin({x})})}",
        ExpectedOutcome::Solved(AnswerKind::Antiderivative),
        anti,
    );
    assert_eq!(verdict(&integral)?, None);
    let negated = verdict_with(&integral, |s| {
        if let Answer::Antiderivative { expr, .. } = &mut s.answer {
            *expr = Expr::mul(vec![Expr::int(-1), expr.clone()]);
        }
    })?;
    assert_eq!(negated, Some(MismatchCode::Value));
    Ok(())
}

#[test]
fn unique_system_values() -> TestResult {
    let mut built = case(
        "{system({=({x+y},{5})},{=({x-y},{1})})}",
        ExpectedOutcome::Solved(AnswerKind::SystemSolution),
        PlantedTruth::SystemValues(BTreeMap::from([("x", 3.0), ("y", 2.0)])),
    );
    built.var = None;
    built.opts.system_vars = Some(vec!["x".to_owned(), "y".to_owned()]);
    assert_eq!(verdict(&built)?, None);
    built.truth = PlantedTruth::SystemValues(BTreeMap::from([("x", 3.0), ("y", 3.0)]));
    assert_eq!(verdict(&built)?, Some(MismatchCode::SystemValue));
    Ok(())
}

#[test]
fn underdetermined_system_residuals() -> TestResult {
    let eq = |coeffs: Vec<(&'static str, i64)>, rhs| PlantedLinEq { coeffs, rhs };
    let mut built = case(
        "{system({=({x+y},{2})},{=({2*x+2*y},{4})})}",
        ExpectedOutcome::Solved(AnswerKind::SystemSolution),
        PlantedTruth::SystemUnderdetermined {
            free_count: 1,
            equations: vec![eq(vec![("x", 1), ("y", 1)], 2)],
        },
    );
    built.var = None;
    built.opts.system_vars = Some(vec!["x".to_owned(), "y".to_owned()]);
    assert_eq!(verdict(&built)?, None);
    built.truth = PlantedTruth::SystemUnderdetermined {
        free_count: 1,
        equations: vec![eq(vec![("x", 1), ("y", 1)], 3)],
    };
    assert_eq!(verdict(&built)?, Some(MismatchCode::Residual));
    Ok(())
}

#[test]
fn parametric_branches_are_selected_and_checked() -> TestResult {
    let solved = ExpectedOutcome::Solved(AnswerKind::RootSet);
    let pcase = |param_value, expected, truth| ParamCase {
        param_value,
        expected,
        truth: Box::new(truth),
    };
    let mut built = case(
        "{a*x=2}",
        ExpectedOutcome::Solved(AnswerKind::Conditional),
        PlantedTruth::Parametric {
            param: "a",
            cases: vec![
                pcase(2.0, solved, roots(&[1.0])),
                pcase(-4.0, solved, roots(&[-0.5])),
                pcase(
                    0.0,
                    ExpectedOutcome::NoSolution,
                    PlantedTruth::StructuralOnly,
                ),
            ],
        },
    );
    built.opts.target_var = Some("x".to_owned());
    assert_eq!(verdict(&built)?, None);
    built.truth = PlantedTruth::Parametric {
        param: "a",
        cases: vec![pcase(2.0, solved, roots(&[2.0]))],
    };
    assert_eq!(verdict(&built)?, Some(MismatchCode::Value));
    Ok(())
}

#[test]
fn x_token_scan_is_identifier_aware() {
    use seedgen::oracle_leak::has_x_token;
    for hit in ["{x}", "{2x+1=5}", "x", "frac({1},{x})", "{x^2}"] {
        assert!(has_x_token(hit), "{hit}");
    }
    for miss in ["{t^2}", "exp", "max", "\\xi", "x_1", "{xy}", "{2*t}"] {
        assert!(!has_x_token(miss), "{miss}");
    }
}

#[test]
fn pending_parse_and_unsupported_outcomes() {
    let pending = case("", ExpectedOutcome::Pending, PlantedTruth::StructuralOnly);
    assert!(check_case(&pending, &Observed::Pending).is_ok());
    let parse = check_case(&pending, &Observed::ParseError)
        .err()
        .map(|m| m.code);
    assert_eq!(parse, Some(MismatchCode::OutcomeKind));
    let refused = math_core::Unsupported::OutOfScope("test");
    let out = case(
        "{1}",
        ExpectedOutcome::OutOfScope,
        PlantedTruth::StructuralOnly,
    );
    assert!(check_case(&out, &Observed::Unsupported(&refused)).is_ok());
    let wrong = check_case(&pending, &Observed::Unsupported(&refused)).err();
    assert_eq!(wrong.map(|m| m.code), Some(MismatchCode::OutcomeKind));
}
