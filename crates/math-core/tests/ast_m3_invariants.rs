//! Regression tests for M3 AST invariants, infinity arithmetic, and reports.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Confidence, CoreNode, CoreNodeType, Expr, MathConst, Report, RuleId, StepReport, SymbolId,
    Unsupported, VerifyFailure,
};
use math_core::{canon, to_core_node, to_expr};

#[test]
fn deriv_of_bare_variable_with_order_roundtrips_without_swapping() {
    let original = Expr::deriv(Expr::sym("x"), None, 3);
    let wire = to_core_node(&original);
    assert_eq!(wire.kind, CoreNodeType::Derivation);
    let parsed = to_expr(&wire).unwrap();
    assert_eq!(parsed, original);
}

#[test]
fn deriv_explicit_var_and_order_roundtrips() {
    let original = Expr::deriv(Expr::sym("x"), Some(SymbolId::new("x")), 3);
    let wire = to_core_node(&original);
    assert_eq!(wire.kind, CoreNodeType::DerivationDiff);
    assert_eq!(to_expr(&wire).unwrap(), original);
}

#[test]
fn trig_node_rejects_extra_children() {
    let malformed = CoreNode::branch(
        CoreNodeType::Sin,
        vec![
            CoreNode::leaf(CoreNodeType::Variable, "x"),
            CoreNode::leaf(CoreNodeType::Constant, "2"),
        ],
    );
    assert!(to_expr(&malformed).is_err());
}

#[test]
fn deriv_diff_rejects_wrong_arity() {
    let malformed = CoreNode::branch(
        CoreNodeType::Derivation1Diff,
        vec![
            CoreNode::leaf(CoreNodeType::Variable, "x"),
            CoreNode::leaf(CoreNodeType::Variable, "x"),
            CoreNode::leaf(CoreNodeType::Constant, "1"),
        ],
    );
    assert!(to_expr(&malformed).is_err());
}

#[test]
fn canon_infinity_arithmetic_and_indeterminates() {
    let pos = Expr::infinity();
    let neg = Expr::neg_infinity();

    assert_eq!(
        canon(&Expr::mul(vec![Expr::int(-1), neg.clone()])).unwrap(),
        pos
    );
    assert_eq!(
        canon(&Expr::mul(vec![Expr::int(5), pos.clone()])).unwrap(),
        pos
    );
    assert_eq!(
        canon(&Expr::mul(vec![Expr::int(-3), pos.clone()])).unwrap(),
        neg
    );
    assert_eq!(
        canon(&Expr::add(vec![pos.clone(), pos.clone()])).unwrap(),
        pos
    );
    assert_eq!(
        canon(&Expr::add(vec![Expr::int(7), pos.clone()])).unwrap(),
        pos
    );
    assert_eq!(
        canon(&Expr::add(vec![Expr::int(7), neg.clone()])).unwrap(),
        neg
    );
    assert_eq!(canon(&Expr::pow(pos.clone(), Expr::int(2))).unwrap(), pos);
    assert_eq!(
        canon(&Expr::pow(pos.clone(), Expr::int(-1))).unwrap(),
        Expr::int(0)
    );
    assert_eq!(
        canon(&Expr::pow(Expr::constant(MathConst::E), neg.clone())).unwrap(),
        Expr::int(0)
    );
    assert_eq!(
        canon(&Expr::pow(Expr::constant(MathConst::E), pos.clone())).unwrap(),
        pos
    );

    assert_eq!(
        canon(&Expr::mul(vec![Expr::int(0), pos.clone()])),
        Err(Unsupported::OutOfScope("indeterminate_infinity"))
    );
    assert_eq!(
        canon(&Expr::add(vec![pos.clone(), neg.clone()])),
        Err(Unsupported::OutOfScope("indeterminate_infinity"))
    );
    assert_eq!(
        canon(&Expr::pow(pos.clone(), Expr::int(0))),
        Err(Unsupported::OutOfScope("indeterminate_infinity"))
    );
    assert_eq!(
        canon(&Expr::pow(Expr::int(1), pos)),
        Err(Unsupported::OutOfScope("indeterminate_infinity"))
    );
}

#[test]
fn report_overall_confidence_matrix() {
    let r = RuleId::new("test_rule");
    let proved = StepReport::new(0, r.clone(), Some(Confidence::Proved));
    let numeric = StepReport::new(1, r.clone(), Some(Confidence::Numeric));
    let uncertified = StepReport::new(2, r.clone(), None);

    assert_eq!(
        Report::new(vec![proved.clone()], vec![]).overall_confidence(),
        Some(Confidence::Proved)
    );
    assert_eq!(
        Report::new(vec![proved.clone(), numeric.clone()], vec![]).overall_confidence(),
        Some(Confidence::Numeric)
    );
    assert_eq!(
        Report::new(vec![numeric, uncertified], vec![]).overall_confidence(),
        None
    );
    assert_eq!(
        Report::new(vec![proved], vec![VerifyFailure::FalseProvedDowngrade]).overall_confidence(),
        None
    );
    assert_eq!(Report::new(vec![], vec![]).overall_confidence(), None);
}
