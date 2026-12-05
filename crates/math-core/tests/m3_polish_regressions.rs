//! Regression and adversarial soundness tests for precedence-aware Display,
//! shifted logarithmic verification, and pole-cancelled rational NoSolution proofs.

#![forbid(unsafe_code)]

use math_core::{
    Answer, BaseSet, Confidence, Expr, Obligation, Opts, parse_protocol, solve, to_expr, verify,
};

fn parse_expr(input: &str) -> Expr {
    let node = parse_protocol(input);
    assert!(node.is_ok(), "parse failed for {input}: {:?}", node.err());
    let Ok(node) = node else {
        return Expr::int(0);
    };
    let expr = to_expr(&node);
    assert!(expr.is_ok(), "to_expr failed for {input}: {:?}", expr.err());
    expr.unwrap_or_else(|_| Expr::int(0))
}

#[test]
fn display_parenthesizes_sums_in_products_and_complex_powers() {
    let prod = Expr::mul(vec![
        Expr::add(vec![Expr::sym("x"), Expr::int(-2)]),
        Expr::add(vec![Expr::sym("x"), Expr::int(4)]),
    ]);
    assert_eq!(prod.to_string(), "(x - 2)(x + 4)");

    let recip_poly = Expr::pow(
        Expr::add(vec![Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::int(-1)]),
        Expr::int(-1),
    );
    assert_eq!(recip_poly.to_string(), "1/(x^2 - 1)");

    let exp_prod = Expr::pow(
        Expr::Const(math_core::MathConst::E),
        Expr::mul(vec![Expr::int(2), Expr::sym("x")]),
    );
    assert_eq!(exp_prod.to_string(), "e^(2x)");

    let neg_base = Expr::pow(Expr::int(-2), Expr::sym("x"));
    assert_eq!(neg_base.to_string(), "(-2)^x");
}

#[test]
fn shifted_logarithmic_equations_solve_and_verify_as_proved() {
    for input in [
        "{ln({2*x-6})=2}",
        "{ln({3*x+5})=1}",
        "{ln({x+3})=2}",
        "{ln({2*x+1})=0}",
        "{ln({x+3})=-1}",
    ] {
        let expr = parse_expr(input);
        let solved = solve(&expr, &Opts::new());
        assert!(
            solved.is_ok(),
            "{input} failed to solve: {:?}",
            solved.err()
        );
        let Ok(solution) = solved else { continue };
        let report = verify(&solution);
        assert!(report.passed(), "{input} failed verify: {report:?}");
        assert_eq!(solution.confidence, Confidence::Proved);
        assert!(matches!(solution.answer, Answer::RootSet { ref roots, .. } if roots.len() == 1));
    }
}

#[test]
fn forged_wrong_shifted_log_root_is_rejected_by_verifier() {
    let expr = parse_expr("{ln({2*x-6})=2}");
    let solved = solve(&expr, &Opts::new());
    assert!(solved.is_ok());
    let Ok(mut solution) = solved else { return };
    // Forge x = 1/2 * (6 + e^3) instead of 1/2 * (6 + e^2).
    let wrong_root = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![
            Expr::int(6),
            Expr::pow(Expr::Const(math_core::MathConst::E), Expr::int(3)),
        ]),
    ]);
    if let Answer::RootSet { ref mut roots, .. } = solution.answer
        && let Some(first) = roots.first_mut()
    {
        first.expr = wrong_root;
    }
    assert!(
        !verify(&solution).passed(),
        "forged e^3 root must be rejected"
    );

    // Also forge an out-of-domain root x = 1/2 * (6 - e^2) where 2*x - 6 = -e^2 < 0.
    let neg_arg_root = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![
            Expr::int(6),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::pow(Expr::Const(math_core::MathConst::E), Expr::int(2)),
            ]),
        ]),
    ]);
    if let Answer::RootSet { ref mut roots, .. } = solution.answer
        && let Some(first) = roots.first_mut()
    {
        first.expr = neg_arg_root;
    }
    assert!(
        !verify(&solution).passed(),
        "forged out-of-domain log root (2*x-6 = -e^2 < 0) must be rejected"
    );
}

#[test]
fn degenerate_rational_pole_traps_prove_no_solution() {
    for input in [
        "{frac({x+4},{x+4})=0}",
        "{frac({2*x-4},{x-2})=4}",
        "{frac({(x-1)^2},{x-1})=0}",
    ] {
        let expr = parse_expr(input);
        let solved = solve(&expr, &Opts::new());
        assert!(
            solved.is_ok(),
            "{input} failed to solve: {:?}",
            solved.err()
        );
        let Ok(solution) = solved else { continue };
        let report = verify(&solution);
        assert!(report.passed(), "{input} failed verify: {report:?}");
        assert_eq!(solution.confidence, Confidence::Proved);
        assert!(matches!(
            solution.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        ));
    }
}

#[test]
fn forged_no_solution_on_solvable_cancelled_rational_eq_is_rejected() {
    // (x-1)(x-2)/(x-1) = 0 has a genuine valid root x = 2, so claiming NoSolution is unsound.
    let problem = parse_expr("{frac({(x-1)*(x-2)},{x-1})=0}");
    let solved = solve(&problem, &Opts::new());
    assert!(solved.is_ok());
    let Ok(mut forged) = solved else { return };
    assert!(verify(&forged).passed());
    assert_eq!(forged.confidence, Confidence::Proved);
    assert!(
        matches!(forged.answer, Answer::RootSet { ref roots, .. } if roots.len() == 1 && roots[0].expr == Expr::int(2)),
        "expected unique verified root x = 2 before mutation, got {:?}",
        forged.answer
    );
    forged.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    if let Some(last) = forged.steps.last_mut() {
        last.obligation = Obligation::NoSolutionProof;
    }
    assert!(
        !verify(&forged).passed(),
        "forged NoSolution on equation with real root x=2 must be rejected"
    );
}
