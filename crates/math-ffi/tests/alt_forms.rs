//! Alternative-form rendering coverage for M4 answers.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::MathConst;
use math_core::ast::{Answer, Expr, FuncKind};
use math_core::verify::fixtures::{root, root_set};
use math_ffi::alt_forms::alternative_forms;

fn f(e: Expr, r: &str) -> Vec<String> {
    alternative_forms(&Answer::Expr(e), r)
}
fn rs(es: Vec<Expr>, r: &str) -> Vec<String> {
    alternative_forms(&root_set(es.into_iter().map(|e| root(e, 1)).collect()), r)
}
fn sq(n: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![Expr::int(n)])
}
fn half(e: Expr) -> Expr {
    Expr::mul(vec![Expr::rat(1, 2), e])
}
#[test]
fn improper_pos() {
    assert_eq!(f(Expr::rat(7, 2), "7/2"), ["3 1/2", "3.5"]);
}
#[test]
fn improper_neg() {
    assert_eq!(f(Expr::rat(-7, 2), "-7/2"), ["-3 1/2", "-3.5"]);
}
#[test]
fn proper_exact() {
    assert_eq!(f(Expr::rat(1, 8), "1/8"), ["0.125"]);
    assert_eq!(f(Expr::rat(1, 40), "1/40"), ["0.025"]);
}
#[test]
fn repeating() {
    assert_eq!(f(Expr::rat(1, 3), "1/3"), ["≈ 0.333333"]);
    assert_eq!(f(Expr::rat(-2, 3), "-2/3"), ["≈ -0.666667"]);
}
#[test]
fn improper_rep() {
    assert_eq!(f(Expr::rat(10, 3), "10/3"), ["3 1/3", "≈ 3.333333"]);
}
#[test]
fn int_and_sym() {
    assert!(f(Expr::int(5), "5").is_empty());
    assert!(f(Expr::mul(vec![Expr::int(2), Expr::sym("x")]), "2x").is_empty());
}
#[test]
fn sqrt_two() {
    assert_eq!(f(sq(2), "sqrt(2)"), ["≈ 1.414214"]);
}
#[test]
fn golden_ratio() {
    assert_eq!(
        f(half(Expr::add(vec![Expr::int(1), sq(5)])), "phi"),
        ["≈ 1.618034"]
    );
}
#[test]
fn pi_and_ln() {
    assert_eq!(
        f(half(Expr::constant(MathConst::Pi)), "pi/2"),
        ["≈ 1.570796"]
    );
    assert_eq!(f(Expr::ln(Expr::int(2)), "ln(2)"), ["≈ 0.693147"]);
}
#[test]
fn single_root() {
    assert_eq!(rs(vec![Expr::rat(7, 2)], "7/2"), ["3 1/2", "3.5"]);
}
#[test]
fn multi_root_exact() {
    assert_eq!(
        rs(vec![Expr::rat(3, 2), Expr::int(-2)], "3/2, -2"),
        ["1 1/2, -2", "1.5, -2"]
    );
}
#[test]
fn multi_root_irrat() {
    let (r1, r2) = (
        half(Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), sq(5)]),
        ])),
        half(Expr::add(vec![Expr::int(1), sq(5)])),
    );
    assert_eq!(rs(vec![r1, r2], "r"), ["≈ -0.618034, 1.618034"]);
}
#[test]
fn dedup_and_non_real() {
    assert!(rs(vec![Expr::int(-2), Expr::int(3)], "-2, 3").is_empty());
    assert_eq!(f(Expr::rat(7, 2), "3 1/2"), ["3.5"]);
    assert!(f(sq(-1), "sqrt(-1)").is_empty());
    assert!(f(Expr::constant(MathConst::I), "i").is_empty());
}
