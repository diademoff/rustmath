#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Expr, MethodId, Opts, RelOp, parse_protocol, solve_with_report, to_expr_for_solve,
};

fn parse_expr(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse {proto}: {e:?}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr {proto}: {e:?}"))
}

fn solve_ok(proto: &str) -> math_core::Solution {
    let expr = parse_expr(proto);
    let (sol, rep) =
        solve_with_report(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve {proto}: {e:?}"));
    assert!(rep.passed(), "verify failed for {proto}: {rep:?}");
    sol
}

#[test]
fn explicit_y_function_auto_analyzes() {
    let s1 = solve_ok("{y=root2({3-5*x})}");
    assert_eq!(s1.method, MethodId::FunctionAnalyze);
    assert!(matches!(s1.answer, Answer::FunctionAnalysis(_)));

    let s2 = solve_ok("{y=x^(frac({1},{2}))}");
    assert_eq!(s2.method, MethodId::FunctionAnalyze);
}

#[test]
fn negated_nested_root_compare_works() {
    let s = solve_ok("{function({compare_real},{-root({10},{10})},{-root({4},{root({5},{99})})})}");
    assert!(matches!(s.answer, Answer::Expr(Expr::Rel(RelOp::Lt, _, _))));
}

#[test]
fn perfect_square_and_bounded_assumptions_simplify() {
    // sqrt((a-2)^2) + sqrt((a-4)^2) for 2 <= a <= 4 => 2
    let s1 = solve_ok("{system({root2({(a-2)^2})+root2({(a-4)^2})},{2<=a},{a<=4})}");
    assert_eq!(s1.answer, Answer::Expr(Expr::int(2)));

    // sqrt(a^2+a+4+sqrt(a^2-6a+9)) for a >= 3 => a + 1
    let s2 = solve_ok("{system({root2({a^2+a+4+root2({a^2-6*a+9})})},{a>=3})}");
    assert!(matches!(s2.answer, Answer::Expr(_)));

    // root(4, 243*a^4*b^12*c^8), a <= 0 => -3*a*|b^3|*c^2*root(4,3)
    let s3 = solve_ok("{system({root({4},{243*a^4*b^12*c^8})},{a<=0})}");
    assert!(matches!(s3.answer, Answer::Expr(_)));

    // root(6, a^6*b^7), a <= 0, b >= 0 => -a*b*root(6, b)
    let s4 = solve_ok("{system({root({6},{a^6*b^7})},{a<=0},{b>=0})}");
    assert!(matches!(s4.answer, Answer::Expr(_)));
}

#[test]
fn abs_2x2_system_with_inconsistent_branch_solves() {
    let s1 = solve_ok("{system({y-x=1},{x+abs({y})=1})}");
    assert!(matches!(s1.answer, Answer::SolutionTuples { .. }));

    let s2 = solve_ok("{system({x+abs({y})=3},{abs({x})-y=-1})}");
    assert!(matches!(s2.answer, Answer::SolutionTuples { .. }));
}

#[test]
fn nested_union_inside_ineq_system_solves() {
    let s = solve_ok("{system({x>0},{x<=3},{function({union_ineq},{x<=1},{x>2})})}");
    let Answer::IntervalSet { intervals, .. } = &s.answer else {
        panic!("expected IntervalSet, got {:?}", s.answer);
    };
    assert_eq!(intervals.len(), 2);
}

#[test]
fn affine_peeled_exp_and_nested_log_const_inequalities() {
    let s1 = solve_ok("{2^(1-2^(frac({1},{x})))<frac({1},{8})}");
    assert!(matches!(s1.answer, Answer::IntervalSet { .. }));

    let s2 =
        solve_ok("{frac({4*x^2-1},{log({frac({1},{2})*(1-log({3},{7}))},{frac({17},{10})})})<=0}");
    assert!(matches!(s2.answer, Answer::IntervalSet { .. }));

    let s3 = solve_ok(
        "{frac({log({frac({10},{7})*(log({5},{2})-1)},{frac({3},{10})})},{(x-8)*(2-x)})>0}",
    );
    assert!(matches!(s3.answer, Answer::IntervalSet { .. }));
}
