//! Vendored 144-input parser corpus tests (M1-03a + M1-03b).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeSet;

use math_core::{
    CoreNode, CoreNodeType, Expr, FuncKind, MAX_PARSE_DEPTH, RelOp, parse_protocol, to_core_node,
    to_expr,
};

const FIXTURE: &str = include_str!("fixtures/inputs_144.json");

#[derive(Clone, Debug)]
struct Entry {
    id: String,
    proto: String,
}

fn unescape(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(next) = chars.next() {
                out.push(next);
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn field(entry: &str, key: &str) -> Option<String> {
    let pattern = format!("\"{key}\": \"");
    let start = entry.find(&pattern)? + pattern.len();
    let rest = &entry[start..];
    let end = rest.find('"')?;
    Some(unescape(&rest[..end]))
}

fn fixtures() -> Vec<Entry> {
    let mut entries = Vec::new();
    let mut current = String::new();
    let mut active = false;
    for line in FIXTURE.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("\"id\":") {
            current.clear();
            active = true;
        }
        if active {
            current.push_str(line);
            current.push('\n');
        }
        if active && (trimmed == "}," || trimmed == "}") {
            entries.push(Entry {
                id: field(&current, "id").unwrap(),
                proto: field(&current, "proto").unwrap(),
            });
            active = false;
            current.clear();
        }
    }
    entries
}

fn proto(id: &str) -> String {
    fixtures()
        .into_iter()
        .find(|entry| entry.id == id)
        .unwrap()
        .proto
}

fn parsed(id: &str) -> CoreNode {
    parse_protocol(&proto(id)).unwrap()
}

fn leaf(kind: CoreNodeType, value: &str) -> CoreNode {
    CoreNode::leaf(kind, value)
}

fn num(value: &str) -> CoreNode {
    leaf(CoreNodeType::Constant, value)
}

fn sym(name: &str) -> CoreNode {
    leaf(CoreNodeType::Variable, name)
}

fn branch(kind: CoreNodeType, children: Vec<CoreNode>) -> CoreNode {
    CoreNode::branch(kind, children)
}

fn imp(children: Vec<CoreNode>) -> CoreNode {
    branch(CoreNodeType::MultiplyImplicit, children)
}

#[rustfmt::skip]
mod corpus {
    use super::*;

    #[test] fn fixture_has_144_entries() { assert_eq!(fixtures().len(), 144); }
    #[test] fn fixture_ids_are_unique() { let ids: BTreeSet<String> = fixtures().into_iter().map(|entry| entry.id).collect(); assert_eq!(ids.len(), 144); }
    #[test] fn fixture_ids_cover_m1_topics() { let ids: BTreeSet<String> = fixtures().into_iter().map(|entry| entry.id).collect(); for id in ["arith_order", "lin_basic", "quad_factor", "quad_lead", "frac_add"] { assert!(ids.contains(id), "{id}"); } }
    #[test] fn all_entries_parse() { for entry in fixtures() { let node = parse_protocol(&entry.proto).unwrap_or_else(|error| panic!("{} failed: {error}", entry.id)); assert!(!node.kind.as_str().is_empty()); } }
    #[test] fn all_entries_convert_to_expr() { for entry in fixtures() { let node = parse_protocol(&entry.proto).unwrap(); to_expr(&node).unwrap_or_else(|error| panic!("{} failed: {error}", entry.id)); } }
    #[test] fn m4_roots_roundtrip_through_typed_ir() { for id in ["mat_det", "sum_i", "perm_52"] { let node = parsed(id); let expr = to_expr(&node).unwrap(); assert!(!expr.contains_opaque(), "{id}"); let wired = to_core_node(&expr); assert_eq!(to_expr(&wired).unwrap(), expr, "{id}"); } }
    #[test] fn system_entry_is_typed() { let node = parsed("sys_lin"); let expr = to_expr(&node).unwrap(); assert!(matches!(expr, Expr::System(_))); assert!(!expr.contains_opaque()); let wired = to_core_node(&expr); assert_eq!(wired.kind, CoreNodeType::System); assert_eq!(to_expr(&wired).unwrap(), expr); }

    #[test] fn representative_arith_order_ast() { let expected = branch(CoreNodeType::Add, vec![num("2"), branch(CoreNodeType::Multiply, vec![num("3"), num("4")])]); assert_eq!(parsed("arith_order"), expected); }
    #[test] fn representative_arith_paren_ast() { let expected = branch(CoreNodeType::Multiply, vec![num("2"), branch(CoreNodeType::Bracket, vec![branch(CoreNodeType::Add, vec![num("3"), num("4")])])]); assert_eq!(parsed("arith_paren"), expected); }
    #[test] fn representative_frac_add_ast() { let expected = branch(CoreNodeType::Add, vec![branch(CoreNodeType::Fraction, vec![num("1"), num("2")]), branch(CoreNodeType::Fraction, vec![num("1"), num("3")])]); assert_eq!(parsed("frac_add"), expected); }
    #[test] fn representative_root_perfect_ast() { assert_eq!(parsed("root_perfect"), branch(CoreNodeType::Root2, vec![num("16")])); }
    #[test] fn representative_lin_basic_ast() { let expected = branch(CoreNodeType::Equals, vec![branch(CoreNodeType::Add, vec![imp(vec![num("2"), sym("x")]), num("3")]), num("7")]); assert_eq!(parsed("lin_basic"), expected); }
    #[test] fn representative_lin_both_ast() { let expected = branch(CoreNodeType::Equals, vec![branch(CoreNodeType::Subtract, vec![imp(vec![num("3"), sym("x")]), num("1")]), branch(CoreNodeType::Add, vec![imp(vec![num("2"), sym("x")]), num("4")])]); assert_eq!(parsed("lin_both"), expected); }
    #[test] fn representative_lin_frac_ast() { let expected = branch(CoreNodeType::Equals, vec![branch(CoreNodeType::Fraction, vec![sym("x"), num("2")]), num("5")]); assert_eq!(parsed("lin_frac"), expected); }
    #[test] fn representative_quad_factor_ast() { let power = branch(CoreNodeType::Power, vec![sym("x"), num("2")]); let expected = branch(CoreNodeType::Equals, vec![branch(CoreNodeType::Add, vec![branch(CoreNodeType::Subtract, vec![power, imp(vec![num("5"), sym("x")])]), num("6")]), num("0")]); assert_eq!(parsed("quad_factor"), expected); }
    #[test] fn representative_quad_lead_ast() { let power = branch(CoreNodeType::Power, vec![sym("x"), num("2")]); let expected = branch(CoreNodeType::Equals, vec![branch(CoreNodeType::Subtract, vec![branch(CoreNodeType::Add, vec![imp(vec![num("2"), power]), imp(vec![num("3"), sym("x")])]), num("2")]), num("0")]); assert_eq!(parsed("quad_lead"), expected); }

    #[test] fn to_expr_arith_order() { let expected = Expr::add(vec![Expr::int(2), Expr::mul(vec![Expr::int(3), Expr::int(4)])]); assert_eq!(to_expr(&parsed("arith_order")).unwrap(), expected); }
    #[test] fn to_expr_arith_paren() { let expected = Expr::mul(vec![Expr::int(2), Expr::add(vec![Expr::int(3), Expr::int(4)])]); assert_eq!(to_expr(&parsed("arith_paren")).unwrap(), expected); }
    #[test] fn to_expr_fraction_sum() { let expected = Expr::add(vec![Expr::rat(1, 2), Expr::rat(1, 3)]); assert_eq!(to_expr(&parsed("frac_add")).unwrap(), expected); }
    #[test] fn to_expr_root_perfect() { let expected = Expr::func(FuncKind::Sqrt, vec![Expr::int(16)]); assert_eq!(to_expr(&parsed("root_perfect")).unwrap(), expected); }
    #[test] fn to_expr_linear_relation() { let expected = Expr::rel(RelOp::Eq, Expr::add(vec![Expr::mul(vec![Expr::int(2), Expr::sym("x")]), Expr::int(3)]), Expr::int(7)); assert_eq!(to_expr(&parsed("lin_basic")).unwrap(), expected); }
    #[test] fn to_expr_quadratic_is_relation() { let expr = to_expr(&parsed("quad_factor")).unwrap(); assert!(matches!(expr, Expr::Rel(RelOp::Eq, _, _))); let names: Vec<String> = expr.free_symbols().into_iter().map(|symbol| symbol.as_str().to_owned()).collect(); assert_eq!(names, vec!["x".to_owned()]); }

    #[test] fn m4_entries_are_typed() { for id in ["mat_det", "sum_i", "cplx_mul"] { let expr = to_expr(&parsed(id)).unwrap(); assert!(!expr.contains_opaque(), "{id}"); } }
    #[test] fn m3_entries_are_typed() { for id in ["d_x2", "int_x2", "lim_x2", "trig_value"] { let expr = to_expr(&parsed(id)).unwrap(); assert!(!expr.contains_opaque(), "{id}"); } }
    #[test] fn m4_nodes_inside_typed_tree() { let expr = to_expr(&parsed("mat_add")).unwrap(); assert!(matches!(expr, Expr::Add(_))); assert!(!expr.contains_opaque()); let product = to_expr(&parsed("cplx_mul")).unwrap(); assert!(matches!(product, Expr::Mul(_))); assert!(!product.contains_opaque()); }

    #[test] fn empty_input_error() { assert_eq!(parse_protocol("").unwrap_err().code, "empty_input"); }
    #[test] fn whitespace_input_error() { assert_eq!(parse_protocol("  \n\t").unwrap_err().code, "empty_input"); }
    #[test] fn malformed_braces_error() { for source in ["{1+2", "1+2", "{{1}}", "{=({1},{2})"] { assert!(parse_protocol(source).is_err(), "{source}"); } }
    #[test] fn malformed_parens_error() { for source in ["{2*(3+4}", "{2*({3+4})}", "{(3+4}"] { assert!(parse_protocol(source).is_err(), "{source}"); } }
    #[test] fn trailing_tokens_error() { assert_eq!(parse_protocol("{1}2").unwrap_err().code, "trailing_tokens"); assert_eq!(parse_protocol("{1}{2}").unwrap_err().code, "trailing_tokens"); }
    #[test] fn max_depth_is_enforced() { let source = format!("{{{}1{}}}", "(".repeat(MAX_PARSE_DEPTH + 1), ")".repeat(MAX_PARSE_DEPTH + 1)); assert_eq!(parse_protocol(&source).unwrap_err().code, "max_depth"); }
    #[test] fn max_depth_boundary_parses() { let source = format!("{{{}1{}}}", "(".repeat(MAX_PARSE_DEPTH), ")".repeat(MAX_PARSE_DEPTH)); assert!(parse_protocol(&source).is_ok()); }

    #[test] fn unary_minus_versus_parenthesised_base() { assert_eq!(parsed("neg_arith").kind, CoreNodeType::Subtract); let plain = parse_protocol("{-x^2}").unwrap(); let bracketed = parse_protocol("{(-x)^2}").unwrap(); assert_eq!(plain.kind, CoreNodeType::Negative); assert_eq!(bracketed.kind, CoreNodeType::Power); }
    #[test] fn power_right_associativity() { let node = parse_protocol("{2^3^2}").unwrap(); assert_eq!(node.kind, CoreNodeType::Power); assert_eq!(node.children[0].value.as_deref(), Some("2")); assert_eq!(node.children[1].kind, CoreNodeType::Power); }
    #[test] fn implicit_product_xy() { let node = parse_protocol("{xy}").unwrap(); assert_eq!(node.kind, CoreNodeType::MultiplyImplicit); assert_eq!(node.children[0].value.as_deref(), Some("x")); assert_eq!(node.children[1].value.as_deref(), Some("y")); }
    #[test] fn subscript_identifier_is_single_variable() { let node = parse_protocol("{a_1}").unwrap(); assert_eq!(node.kind, CoreNodeType::Variable); assert_eq!(node.value.as_deref(), Some("a_1")); }
    #[test] fn constant_escapes() { for (source, expected) in [("{\\i}", "i"), ("{\\e}", "e"), ("{pi}", "π"), ("{inf}", "∞")] { let node = parse_protocol(source).unwrap(); assert_eq!(node.kind, CoreNodeType::Constant, "{source}"); assert_eq!(node.value.as_deref(), Some(expected), "{source}"); } }
    #[test] fn implicit_number_prefixes() { for source in ["{2x}", "{2xy}", "{2\\pi}", "{0.5x}", "{.5x}"] { assert!(parse_protocol(source).is_ok(), "{source}"); } }
    #[test] fn system_shape() { let node = parse_protocol("system({=({x+y},{3})},{=({x-y},{1})})").unwrap(); assert_eq!(node.kind, CoreNodeType::System); assert_eq!(node.children.len(), 2); }
    #[test] fn relational_operand_lists() { for sign in ["=", "<", "<=", ">", ">=", "!="] { let source = format!("{{{sign}({{1}},{{2}})}}"); let node = parse_protocol(&source).unwrap(); assert_eq!(node.children.len(), 2, "{sign}"); } }
    #[test] fn arithmetic_operand_list_is_rejected() { assert_eq!(parse_protocol("{*({1},{2})}").unwrap_err().code, "operand_list_after_arithmetic"); }
    #[test] fn nested_brackets_parse() { let node = parse_protocol("{((x))}").unwrap(); assert_eq!(node.kind, CoreNodeType::Bracket); assert_eq!(node.children[0].kind, CoreNodeType::Bracket); }
}
