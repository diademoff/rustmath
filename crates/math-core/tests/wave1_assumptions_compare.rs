//! Wave 1 regression tests: exact real comparison, system-carried domain
//! assumptions, extended `eval_at`, and unambiguous indexed systems.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Confidence, Expr, Obligation, Opts, RelOp, RuleId, Solution, Step, parse_protocol,
    solve, solve_with_report, to_expr_for_solve, verify,
};

fn parse_expr(input: &str) -> Expr {
    let node = parse_protocol(input).unwrap_or_else(|e| panic!("parse {input}: {e:?}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("convert {input}: {e:?}"))
}

fn solve_ok(input: &str) -> Solution {
    let expr = parse_expr(input);
    let (sol, rep) =
        solve_with_report(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve {input}: {e:?}"));
    assert!(rep.passed(), "verify failed for {input}: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "not Proved: {input}");
    sol
}

#[test]
fn compare_real_numbers_and_rejects_forged_ordering() {
    let cases = [
        ("{function({compare_real},{2},{root2({3})})}", RelOp::Gt),
        (
            "{function({compare_real},{root({4},{26})},{root2({5})})}",
            RelOp::Gt,
        ),
        (
            "{function({compare_real},{root2({19})},{root2({7})+root2({3})})}",
            RelOp::Lt,
        ),
        (
            "{function({compare_real},{root2({37})-root2({14})},{6-root2({15})})}",
            RelOp::Gt,
        ),
        (
            "{function({compare_real},{3*root2({2})},{root2({18})})}",
            RelOp::Eq,
        ),
    ];
    let mut base_sol = None;
    for (input, want_op) in cases {
        let sol = solve_ok(input);
        match sol.answer {
            Answer::Expr(Expr::Rel(op, _, _)) => assert_eq!(op, want_op, "case {input}"),
            other => panic!("expected Rel answer for {input}, got {other:?}"),
        }
        if base_sol.is_none() {
            base_sol = Some(sol);
        }
    }

    // Forgery check: claiming `2 < sqrt(3)` must be rejected by the independent TCB verifier.
    let mut forged = base_sol.expect("base solution");
    let forged_rel = Expr::rel(RelOp::Lt, Expr::int(2), parse_expr("{root2({3})}"));
    forged.steps = vec![Step::transform(
        RuleId::new("kernel_eval_exact_arith"),
        forged.problem.clone(),
        forged_rel.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    )];
    forged.answer = Answer::Expr(forged_rel);
    assert!(
        !verify(&forged).passed(),
        "forged compare ordering passed TCB!"
    );
}

#[test]
fn system_carried_sign_assumptions_resolve_abs_and_even_roots() {
    let pos = solve_ok("{system({root2({a^2})},{>=({a},{0})})}");
    assert_eq!(pos.answer, Answer::Expr(Expr::sym("a")));

    let neg = solve_ok("{system({root2({a^2})},{<=({a},{0})})}");
    assert_eq!(
        neg.answer,
        Answer::Expr(Expr::mul(vec![Expr::int(-1), Expr::sym("a")]))
    );

    let root4 = solve_ok("{system({root({4},{16*a^4})},{<=({a},{0})})}");
    assert_eq!(
        root4.answer,
        Answer::Expr(Expr::mul(vec![Expr::int(-2), Expr::sym("a")]))
    );
}

#[test]
fn eval_at_supports_higher_order_trig_and_bare_expressions() {
    let bare = solve_ok("{function({eval_at},{a^2+3*a+1},{a},{5})}");
    assert_eq!(bare.answer, Answer::Expr(Expr::int(41)));

    let d1 = solve_ok(
        "{function({eval_at},{derivation_diff({x},{sin({4*x})*cos({4*x})})},{x},{frac({\\pi},{3})})}",
    );
    assert!(matches!(d1.answer, Answer::Expr(_)));

    let d2 = solve_ok("{function({eval_at},{nderivation_diff({x},{2},{x^3+2*x^2})},{x},{1})}");
    assert_eq!(d2.answer, Answer::Expr(Expr::int(10)));
}

#[test]
fn multivar_symbolic_exponent_simplifies_without_needs_assumption() {
    let expr = parse_expr("{frac({a^(n+1)},{a^n})}");
    let sol = solve(&expr, &Opts::new()).expect("solve");
    assert!(verify(&sol).passed());
}
