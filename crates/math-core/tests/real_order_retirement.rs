//! Regression tests confirming retired variable-base and exp-log handlers
//! are completely covered by checked `RealOrder` replay with exact domain guards.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    ast::{Answer, Confidence, Constraint, Obligation, Opts, StepDetail},
    engine::solve_with_report,
    parse_protocol, to_expr,
};

fn assert_real_order_case(src: &str, expected: &str) {
    let node = parse_protocol(src).unwrap_or_else(|e| panic!("parse {src}: {e:?}"));
    let expr = to_expr(&node).unwrap_or_else(|e| panic!("convert {src}: {e:?}"));
    let (sol, rep) =
        solve_with_report(&expr, &Opts::default()).unwrap_or_else(|e| panic!("solve {src}: {e:?}"));
    assert!(rep.passed(), "verify failed for {src}: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{src}");
    assert!(
        sol.steps
            .iter()
            .any(|s| matches!(s.obligation, Obligation::RealOrder(_))),
        "expected RealOrder obligation for {src}: {:?}",
        sol.steps
    );
    let got = match &sol.answer {
        Answer::NoSolution { .. } => "NoSolution".to_owned(),
        Answer::IntervalSet { intervals, .. } => intervals
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(" ∪ "),
        other => panic!("{src}: unexpected answer {other:?}"),
    };
    assert_eq!(got, expected, "{src}");
}

#[test]
fn retired_varbase_and_exp_log_cases_verify_via_real_order() {
    for (src, expected) in [
        ("{(x^2-2*x+2)^(x-5)>=1}", "[1, 1] ∪ [5, +inf)"),
        ("{(x^2-2*x+2)^(x^2+1)<=1}", "[1, 1]"),
        ("{(x^2+1)^(x^2+1)<1}", "NoSolution"),
        ("{abs({x})^(x^2-x-2)<1}", "(1, 2)"),
        ("{abs({x-2})^(x-5)>1}", "(1, 2) ∪ (2, 3) ∪ (5, +inf)"),
        (
            "{abs({x-1})^(frac({1},{x-2}))>=1}",
            "[0, 1) ∪ (1, 2) ∪ (2, +inf)",
        ),
        ("{x^(log({x-1},{2}))<=x}", "(1, 3]"),
        (
            "{log({x+1},{2})+1>=log({4},{x+1})}",
            "[-3/4, 0) ∪ [1, +inf)",
        ),
        ("{log({2^(x-3)},{x-1})>=0}", "(1, 2) ∪ [3, +inf)"),
        ("{log({log({x},{2})},{x})>=0}", "[2, +inf)"),
        ("{log({x-1},{x})^2>0}", "(1, 2) ∪ (2, +inf)"),
        ("{2^(log({x-1},{3}))>-5}", "(1, +inf)"),
        ("{5^(log({frac({x-2},{x})},{3}))<1}", "(2, +inf)"),
        (
            "{2^(log({x},{frac({2},{5})})*log({frac({5*x},{2})},{frac({2},{5})}))>1}",
            "(0, 2/5) ∪ (1, +inf)",
        ),
        (
            "{frac({2},{5})^(log({x^2-5*x+8},{frac({1},{4})}))<=frac({5},{2})}",
            "[1, 4]",
        ),
        ("{root2({1-log({x+2},{2})})<1+log({x+2},{2})}", "(-1, 0]"),
        ("{abs({log({x},{2})-1})<=2}", "[1/2, 8]"),
        ("{4^x-5*2^x+4<=0}", "[0, 2]"),
        ("{log({x},{2})+log({x-2},{2})<=3}", "(2, 4]"),
        ("{4^x+2^x+1<=0}", "NoSolution"),
        ("{log({x},{2})+log({1-x},{2})>=1}", "NoSolution"),
        ("{log({2^x-1},{2})<=x-1}", "(0, 1]"),
        // Retired ineq_exp_subst*, exp_subst_eq, and exp_eq_v43 surd/factorable routes:
        ("{25*2^x-10^x+5^x>25}", "(0, 2)"),
        (
            "{(frac({1},{6}))^x-4*(frac({1},{3}))^x-9*(frac({1},{2}))^x+36>0}",
            "(-inf, -2) ∪ (-2, +inf)",
        ),
        (
            "{(root2({2-root2({3})}))^x+(root2({2+root2({3})}))^x=4}",
            "[-2, -2] ∪ [2, 2]",
        ),
        (
            "{x^2*3^(x-2)+3^(root2({x})+2)=3^x+x^2*3^root2({x})}",
            "[3, 3] ∪ [4, 4]",
        ),
        ("{3^(3^x)+(frac({1},{3}))^(3^x-1)=4}", "[0, 0]"),
        (
            "{log({25*2^x-10^x+5^x},{2})=log({25},{2})}",
            "[0, 0] ∪ [2, 2]",
        ),
        (
            "{log({(root2({2-root2({3})}))^x+(root2({2+root2({3})}))^x},{2})=2}",
            "[-2, -2] ∪ [2, 2]",
        ),
    ] {
        assert_real_order_case(src, expected);
    }
}

#[test]
fn retired_monotone_eq_cases_verify_via_real_order() {
    for (src, expected) in [
        ("{x^1991+1=root2({5-x})}", "[1, 1]"),
        ("{x^1991+1<=root2({5-x})}", "(-inf, 1]"),
        ("{root2({x^2+3*x+6})+root2({x+1})=2}", "[-1, -1]"),
        ("{2^x+x=3}", "[1, 1]"),
        ("{x^2000+x^1998=2}", "[-1, -1] ∪ [1, 1]"),
    ] {
        assert_real_order_case(src, expected);
    }
}

#[test]
fn retired_varbase_guards_and_sign_chart() {
    for (src, expected, need_nonzero) in [
        ("{abs({x-2})^(x-5)>1}", "(1, 2) ∪ (2, 3) ∪ (5, +inf)", true),
        ("{x^(2*x-1)>=x^(x+2)}", "(0, 1] ∪ [3, +inf)", false),
        (
            "{log({x},{2})>=log({16},{x})}",
            "[1/4, 1) ∪ [4, +inf)",
            false,
        ),
    ] {
        let node = parse_protocol(src).unwrap_or_else(|e| panic!("parse {src}: {e:?}"));
        let expr = to_expr(&node).unwrap_or_else(|e| panic!("convert {src}: {e:?}"));
        let (sol, rep) = solve_with_report(&expr, &Opts::default())
            .unwrap_or_else(|e| panic!("solve {src}: {e:?}"));
        assert!(rep.passed(), "verify failed for {src}: {rep:?}");
        assert_eq!(sol.confidence, Confidence::Proved, "{src}");
        assert!(
            matches!(
                sol.steps.last().map(|s| &s.detail),
                Some(Some(StepDetail::SignChart { .. }))
            ),
            "expected SignChart for {src}: {:?}",
            sol.steps
        );
        if need_nonzero {
            assert!(
                sol.domain
                    .constraints
                    .iter()
                    .any(|c| matches!(c, Constraint::NonZero(_))),
                "expected canonical NonZero guard for {src}: {:?}",
                sol.domain
            );
        }
        let Answer::IntervalSet { intervals, .. } = &sol.answer else {
            panic!("{src}: expected IntervalSet");
        };
        let got = intervals
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(" ∪ ");
        assert_eq!(got, expected, "{src}");
    }
}

#[test]
fn homogeneous_powers_replay_on_every_preimage_branch() {
    // Dividing by the positive 9^f gives (2^f - 1)(2^f - 2).
    for (f, op, expected) in [
        ("frac({x-1},{x+1})", ">=", "(-inf, -1) ∪ (-1, 1]"),
        ("root2({x+2})", "<=", "[-2, -1]"),
        ("root({6},{x})", "<=", "[0, 1]"),
        ("root2({x})*root({6},{x})", "<=", "[0, 1]"),
        ("(root({3},{x}))^2", ">=", "(-inf, -1] ∪ [0, 0] ∪ [1, +inf)"),
    ] {
        let source = format!("{{36^({f})-3*18^({f})+2*9^({f}){op}0}}");
        assert_real_order_case(&source, expected);
    }
}

#[test]
fn homogeneous_cuts_keep_negative_odd_roots_and_repeated_levels() {
    for (f, a, b, expected) in [
        ("x^2-1", 9, 8, "[-2, -1] ∪ [1, 2]"),
        ("x-root2({x})", 2, 1, "[0, 0] ∪ [1, 1]"),
        ("root2({x})+root({3},{x})", 5, 4, "[0, 1]"),
    ] {
        let source = format!("{{4^({f})-{a}*2^({f})+{b}<=0}}");
        assert_real_order_case(&source, expected);
    }
    let f = "root({3},{x})";
    let source = format!("{{3*9^({f})-5*6^({f})+2*4^({f})<=0}}");
    assert_real_order_case(&source, "[-1, 0]");
}

#[test]
fn cancelled_exponents_preserve_their_original_domain() {
    let f = "frac({x^2-1},{x-1})";
    let at_pole = format!("{{4^({f})-5*2^({f})+4<=0}}");
    assert_real_order_case(&at_pole, "[-1, 1)");

    let f = "root2({x})-root2({x})+root({3},{x})";
    let nonnegative = format!("{{3*9^({f})-5*6^({f})+2*4^({f})<=0}}");
    assert_real_order_case(&nonnegative, "[0, 0]");

    let inverse = "{frac({1},{4})^(x^2-1)-3*frac({1},{2})^(x^2-1)+2<=0}";
    assert_real_order_case(inverse, "[-1, 1]");
}

#[test]
fn finite_sum_dominance_replaces_the_three_term_shift_scan() {
    for src in [
        "{15*2^x+6*5^x=10*3^x}",
        "{3*3^x=2*2^x+5*5^x}",
        "{15*2^(1+x^2)+6*5^(1+x^2)=10*3^(1+x^2)}",
        "{frac({15*2^x+6*5^x},{10*3^x})=1}",
        "{frac({10*3^x},{15*2^x+6*5^x})=1}",
        "{frac({15625*5^x},{729*3^x+117649*7^x})=1}",
        "{15*2^(frac({1},{x}))+6*5^(frac({1},{x}))=10*3^(frac({1},{x}))}",
        "{1155*2^x-770*3^x+462*5^x-330*7^x+210*11^x=0}",
    ] {
        assert_real_order_case(src, "NoSolution");
    }
}
