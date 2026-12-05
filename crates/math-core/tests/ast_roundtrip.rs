//! Conformance and round-trip tests for the M1 AST (M1-02).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::cmp::Ordering;
use std::collections::BTreeSet;

use math_core::{
    ALL_NODE_TYPES, BaseSet, Confidence, Constraint, CoreNode, CoreNodeType, Domain, Expr,
    FuncKind, MAX_EXPR_DEPTH, MathConst, MethodId, Opts, ParseError, RelOp, Report, RuleId,
    StepReport, SymbolId, VerifyFailure, to_core_node, to_expr,
};

const FIXTURE: &str = include_str!("fixtures/node_types_143.txt");

fn fixture_names() -> Vec<&'static str> {
    FIXTURE
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect()
}
fn leaf(kind: CoreNodeType, value: &str) -> CoreNode {
    CoreNode::leaf(kind, value)
}
fn branch(kind: CoreNodeType, children: Vec<CoreNode>) -> CoreNode {
    CoreNode::branch(kind, children)
}
fn num(value: &str) -> CoreNode {
    leaf(CoreNodeType::Constant, value)
}
fn sym(name: &str) -> CoreNode {
    leaf(CoreNodeType::Variable, name)
}
fn expr_of(node: &CoreNode) -> Expr {
    to_expr(node).unwrap()
}
fn variants() -> Vec<Expr> {
    vec![
        Expr::int(-2),
        Expr::rat(1, 2),
        Expr::constant(MathConst::Pi),
        Expr::sym("x"),
        Expr::pow(Expr::int(2), Expr::int(3)),
        Expr::mul(vec![Expr::int(2), Expr::sym("x")]),
        Expr::add(vec![Expr::int(1), Expr::sym("x")]),
        Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
        Expr::rel(RelOp::Eq, Expr::int(1), Expr::int(2)),
        Expr::opaque(leaf(CoreNodeType::Sin, "x")),
    ]
}
fn nested_brackets(depth: usize) -> CoreNode {
    let mut node = num("1");
    for _ in 0..depth {
        node = branch(CoreNodeType::Bracket, vec![node]);
    }
    node
}

#[rustfmt::skip]
mod compact {
    use super::*;

    #[test] fn fixture_has_143_names() { let names = fixture_names(); assert_eq!(names.len(), 143); assert_eq!(names.first(), Some(&"CONSTANT")); assert_eq!(names.last(), Some(&"STRING")); }
    #[test] fn fixture_matches_contract_order() { let names = fixture_names(); for (index, kind) in ALL_NODE_TYPES.iter().enumerate() { assert_eq!(kind.as_str(), names[index]); } }
    #[test] fn as_str_roundtrip_all() { for kind in ALL_NODE_TYPES { assert_eq!(CoreNodeType::from_contract_str(kind.as_str()), Some(kind)); } }
    #[test] fn from_contract_str_rejects_unknown() { for text in ["", "add", "ADDX", " ADD", "ADD "] { assert_eq!(CoreNodeType::from_contract_str(text), None); } }
    #[test] fn all_node_types_are_unique() { let unique: BTreeSet<CoreNodeType> = ALL_NODE_TYPES.into_iter().collect(); assert_eq!(unique.len(), 143); }
    #[test] fn contract_samples() {
        assert_eq!(CoreNodeType::Constant.as_str(), "CONSTANT");
        assert_eq!(CoreNodeType::MultiplyImplicit.as_str(), "MULTIPLY_IMPLICIT");
        assert_eq!(CoreNodeType::PartialPermutationLeftSubscriptRightSubscript.as_str(), "PARTIAL_PERMUTATION_LEFT_SUBSCRIPT_RIGHT_SUBSCRIPT");
        assert_eq!(CoreNodeType::String.as_str(), "STRING");
    }
    #[test] fn contract_strings_are_uppercase() { for kind in ALL_NODE_TYPES { assert!(kind.as_str().bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')); } }

    #[test] fn expr_rank_order() { let ordered = variants(); for pair in ordered.windows(2) { assert!(pair[0] < pair[1]); } }
    #[test] fn ord_reflexive() { for expr in variants() { assert_eq!(expr.cmp(&expr), Ordering::Equal); } }
    #[test] fn ord_antisymmetric() { let ordered = variants(); for left in &ordered { for right in &ordered { assert_eq!(left.cmp(right), right.cmp(left).reverse()); } } }
    #[test] fn ord_transitive() {
        let mut ordered = variants(); ordered.sort();
        for first in 0..ordered.len() { for middle in first..ordered.len() { for last in middle..ordered.len() { assert!(ordered[first] <= ordered[last]); } } }
    }
    #[test] fn int_rat_numeric_order() { assert!(Expr::int(-5) < Expr::int(2)); assert!(Expr::rat(1, 3) < Expr::rat(1, 2)); assert!(Expr::int(99) < Expr::rat(-99, 2)); }
    #[test] fn const_symbol_order() {
        assert!(Expr::constant(MathConst::Pi) < Expr::constant(MathConst::E));
        assert!(Expr::constant(MathConst::E) < Expr::constant(MathConst::I));
        assert!(Expr::sym("a") < Expr::sym("b"));
        assert!(Expr::constant(MathConst::I) < Expr::sym("a"));
    }
    #[test] fn pow_mul_add_order() {
        assert!(Expr::pow(Expr::int(2), Expr::int(3)) < Expr::mul(vec![Expr::int(1)]));
        assert!(Expr::pow(Expr::int(2), Expr::int(3)) < Expr::pow(Expr::int(2), Expr::int(4)));
        assert!(Expr::mul(vec![Expr::int(1)]) < Expr::mul(vec![Expr::int(2)]));
        assert!(Expr::add(vec![Expr::int(1)]) < Expr::add(vec![Expr::int(2)]));
    }
    #[test] fn func_rel_order() { assert!(Expr::func(FuncKind::Sqrt, vec![]) < Expr::func(FuncKind::Abs, vec![])); assert!(Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(0)) < Expr::rel(RelOp::Neq, Expr::int(0), Expr::int(0))); assert!(Expr::rel(RelOp::Neq, Expr::int(0), Expr::int(0)) < Expr::rel(RelOp::Lt, Expr::int(0), Expr::int(0))); }
    #[test] fn opaque_ord() {
        assert!(Expr::opaque(leaf(CoreNodeType::Sin, "x")) < Expr::opaque(leaf(CoreNodeType::Text, "x")));
        assert!(Expr::opaque(leaf(CoreNodeType::Text, "a")) < Expr::opaque(leaf(CoreNodeType::Text, "b")));
        assert!(Expr::opaque(branch(CoreNodeType::Add, vec![num("1")])) < Expr::opaque(branch(CoreNodeType::Add, vec![num("2")])));
    }
    #[test] fn btreeset_is_deterministic() { let mut set = BTreeSet::new(); for expr in variants().into_iter().rev() { set.insert(expr); } assert_eq!(set.into_iter().collect::<Vec<Expr>>(), variants()); }

    #[test] fn convert_int_and_decimal() { assert_eq!(expr_of(&num("42")), Expr::int(42)); assert_eq!(expr_of(&num("-7")), Expr::int(-7)); assert_eq!(expr_of(&num("1.5")), Expr::rat(3, 2)); assert_eq!(expr_of(&num("-0.25")), Expr::rat(-1, 4)); assert_eq!(expr_of(&num("2.0")), Expr::int(2)); }
    #[test] fn convert_pi_aliases() { for text in ["pi", "\\pi", "π"] { assert_eq!(expr_of(&num(text)), Expr::constant(MathConst::Pi)); } }
    #[test] fn convert_e_and_i() { assert_eq!(expr_of(&num("e")), Expr::constant(MathConst::E)); assert_eq!(expr_of(&num("\\i")), Expr::constant(MathConst::I)); }
    #[test] fn convert_variable() { assert_eq!(expr_of(&sym("x")), Expr::sym("x")); }
    #[test] fn convert_add() { let node = branch(CoreNodeType::Add, vec![num("1"), sym("x")]); assert_eq!(expr_of(&node), Expr::add(vec![Expr::int(1), Expr::sym("x")])); }
    #[test] fn convert_subtract() { let node = branch(CoreNodeType::Subtract, vec![num("3"), num("2")]); assert_eq!(expr_of(&node), Expr::add(vec![Expr::int(3), Expr::mul(vec![Expr::int(-1), Expr::int(2)])])); }
    #[test] fn convert_unary_forms() {
        assert_eq!(expr_of(&branch(CoreNodeType::Positive, vec![sym("x")])), Expr::sym("x"));
        assert_eq!(expr_of(&branch(CoreNodeType::Bracket, vec![sym("x")])), Expr::sym("x"));
        assert_eq!(expr_of(&branch(CoreNodeType::Negative, vec![sym("x")])), Expr::mul(vec![Expr::int(-1), Expr::sym("x")]));
    }
    #[test] fn convert_multiply_forms() {
        let expected = Expr::mul(vec![Expr::int(2), Expr::sym("x")]);
        assert_eq!(expr_of(&branch(CoreNodeType::Multiply, vec![num("2"), sym("x")])), expected);
        assert_eq!(expr_of(&branch(CoreNodeType::MultiplyImplicit, vec![num("2"), sym("x")])), expected);
    }
    #[test] fn convert_divide_exact() { assert_eq!(expr_of(&branch(CoreNodeType::Divide, vec![num("4"), num("2")])), Expr::int(2)); assert_eq!(expr_of(&branch(CoreNodeType::Fraction, vec![num("3"), num("2")])), Expr::rat(3, 2)); }
    #[test] fn convert_non_integer_divide() {
        let node = branch(CoreNodeType::Divide, vec![sym("x"), num("2")]);
        assert_eq!(expr_of(&node), Expr::mul(vec![Expr::sym("x"), Expr::pow(Expr::int(2), Expr::int(-1))]));
    }
    #[test] fn convert_mixed_fraction() { let node = branch(CoreNodeType::FractionMixed, vec![num("1"), num("1"), num("2")]); assert_eq!(expr_of(&node), Expr::add(vec![Expr::int(1), Expr::rat(1, 2)])); }
    #[test] fn convert_power_and_functions() {
        assert_eq!(expr_of(&branch(CoreNodeType::Power, vec![sym("x"), num("2")])), Expr::pow(Expr::sym("x"), Expr::int(2)));
        assert_eq!(expr_of(&branch(CoreNodeType::Root2, vec![sym("x")])), Expr::func(FuncKind::Sqrt, vec![Expr::sym("x")]));
        assert_eq!(expr_of(&branch(CoreNodeType::Abs, vec![sym("x")])), Expr::func(FuncKind::Abs, vec![Expr::sym("x")]));
    }
    #[test] fn convert_relations() {
        let cases = [(CoreNodeType::Equals, RelOp::Eq), (CoreNodeType::NotEquals, RelOp::Neq), (CoreNodeType::LessThan, RelOp::Lt), (CoreNodeType::LessThanEqual, RelOp::Le), (CoreNodeType::GreaterThan, RelOp::Gt), (CoreNodeType::GreaterThanEqual, RelOp::Ge)];
        for (kind, op) in cases { assert_eq!(expr_of(&branch(kind, vec![sym("x"), num("1")])), Expr::rel(op, Expr::sym("x"), Expr::int(1))); }
    }
    #[test] fn unknown_node_is_opaque() { let node = branch(CoreNodeType::Order, vec![sym("x")]); assert_eq!(expr_of(&node), Expr::opaque(node.clone())); assert!(expr_of(&node).contains_opaque()); }
    #[test] fn opaque_roundtrip_is_byte_identical() {
        for node in [leaf(CoreNodeType::Text, "hi"), branch(CoreNodeType::Matrix, vec![num("1")]), branch(CoreNodeType::Integral, vec![])] {
            assert_eq!(to_core_node(&Expr::opaque(node.clone())), node);
        }
    }
    #[test] fn typed_expr_roundtrip() {
        let exprs = [
            Expr::int(5), Expr::rat(3, 2), Expr::constant(MathConst::Pi), Expr::constant(MathConst::E),
            Expr::constant(MathConst::I), Expr::sym("y"), Expr::pow(Expr::sym("x"), Expr::int(2)),
            Expr::mul(vec![Expr::int(2), Expr::sym("x")]), Expr::add(vec![Expr::int(1), Expr::sym("x")]),
            Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]), Expr::func(FuncKind::Abs, vec![Expr::int(-2)]),
            Expr::rel(RelOp::Ge, Expr::sym("x"), Expr::int(1)),
        ];
        for expr in exprs { assert_eq!(expr_of(&to_core_node(&expr)), expr); }
    }
    #[test] fn depth_budget_rejects() { assert_eq!(to_expr(&nested_brackets(MAX_EXPR_DEPTH + 1)).unwrap_err().code, "max_depth"); }
    #[test] fn depth_budget_boundary() { assert!(to_expr(&nested_brackets(MAX_EXPR_DEPTH)).is_ok()); }
    #[test] fn invalid_constant_error() { assert_eq!(to_expr(&num("abc")).unwrap_err().code, "invalid_constant"); }
    #[test] fn missing_value_and_child() { assert_eq!(to_expr(&branch(CoreNodeType::Constant, vec![])).unwrap_err().code, "missing_value"); assert_eq!(to_expr(&branch(CoreNodeType::Divide, vec![num("1")])).unwrap_err().code, "missing_child"); }
    #[test] fn mixed_fraction_arity_error() { assert_eq!(to_expr(&branch(CoreNodeType::FractionMixed, vec![num("1")])).unwrap_err().code, "fraction_mixed_arity"); }

    #[test] fn opts_defaults() { let opts = Opts::default(); assert_eq!(opts, Opts::new()); assert_eq!(opts.max_steps(), 128); assert!(!opts.allow_complex()); assert!(opts.target_var().is_none()); assert!(opts.method().is_none()); }
    #[test] fn opts_builder() {
        let opts = Opts::new().with_target_var(SymbolId::new("x")).with_method(MethodId::LinearStandard).with_max_steps(7).with_allow_complex(true);
        assert_eq!(opts.target_var().map(SymbolId::as_str), Some("x"));
        assert_eq!(opts.method(), Some(MethodId::LinearStandard));
        assert_eq!(opts.max_steps(), 7);
        assert!(opts.allow_complex());
    }
    #[test] fn domain_default_and_insert() {
        let mut domain = Domain::default();
        assert_eq!(domain, Domain::real());
        assert_eq!(domain.base_set, BaseSet::Real);
        domain.insert(Constraint::non_zero(Expr::sym("x")));
        domain.insert(Constraint::positive(Expr::int(1)));
        assert_eq!(domain.constraints.len(), 2);
    }
    #[test] fn report_passed() { let report = Report::new(vec![StepReport::new(0, RuleId::new("r"), Some(Confidence::proved()))], vec![]); assert!(report.passed()); assert_eq!(report.overall_confidence(), Some(Confidence::Proved)); }
    #[test] fn report_failed_step() { let report = Report::new(vec![StepReport::failed(0, RuleId::new("r"))], vec![]); assert!(!report.passed()); assert_eq!(report.overall_confidence(), None); }
    #[test] fn report_failed_cross_step() {
        let mut report = Report::new(vec![StepReport::new(0, RuleId::new("r"), Some(Confidence::proved()))], vec![]);
        report.cross_step_failures.push(VerifyFailure::VietaMismatch);
        assert!(!report.passed());
    }
    #[test] fn report_numeric_confidence() { let report = Report::new(vec![StepReport::new(0, RuleId::new("r"), Some(Confidence::numeric()))], vec![]); assert!(report.passed()); assert_eq!(report.overall_confidence(), Some(Confidence::Numeric)); }
    #[test] fn report_empty_has_no_confidence() { assert_eq!(Report::new(vec![], vec![]).overall_confidence(), None); }
    #[test] fn parse_error_display() { assert_eq!(ParseError::new("bad", 3, "oops").to_string(), "bad at byte 3: oops"); }
    #[test] fn contains_opaque_recurses() {
        assert!(!Expr::add(vec![Expr::int(1), Expr::sym("x")]).contains_opaque());
        let inner = Expr::opaque(leaf(CoreNodeType::Sin, "x"));
        assert!(Expr::add(vec![Expr::int(1), inner]).contains_opaque());
    }
    #[test] fn free_symbols_are_sorted_and_unique() {
        let expr = Expr::add(vec![Expr::sym("y"), Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::sym("x")]);
        let names: Vec<String> = expr.free_symbols().into_iter().map(|symbol| symbol.as_str().to_owned()).collect();
        assert_eq!(names, vec!["x".to_owned(), "y".to_owned()]);
    }
    #[test] fn depth_metric() {
        assert_eq!(Expr::int(1).depth(), 1);
        assert_eq!(Expr::add(vec![Expr::sym("x"), Expr::int(1)]).depth(), 2);
        assert_eq!(Expr::pow(Expr::add(vec![Expr::sym("x"), Expr::int(1)]), Expr::int(2)).depth(), 3);
    }
    #[test] fn display_is_deterministic() {
        assert_eq!(Expr::add(vec![Expr::sym("x"), Expr::int(1)]).to_string(), "x + 1");
        assert_eq!(Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(1)).to_string(), "x = 1");
        assert_eq!(Expr::rat(3, 2).to_string(), "3/2");
    }
}
