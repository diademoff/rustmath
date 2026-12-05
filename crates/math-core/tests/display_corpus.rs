//! Golden corpus for precedence-aware, parser-friendly `Expr::Display`.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::{Expr, canon, parse_protocol, to_expr};
use serde::Deserialize;
use std::collections::BTreeSet;
const CORPUS: &str = include_str!("fixtures/display_corpus.json");
const CATEGORIES: &str =
    "arithmetic negative products fractions powers functions complex systems calculus matrices ode";
#[derive(Deserialize)]
struct Corpus {
    cases: Vec<Case>,
}
#[derive(Deserialize)]
struct Case {
    id: String,
    category: String,
    input: String,
    display: String,
    roundtrip: bool,
}
fn corpus() -> Corpus {
    serde_json::from_str(CORPUS).expect("display corpus must be valid JSON")
}
fn parse(input: &str) -> Expr {
    let node = parse_protocol(input).expect("corpus input must parse");
    to_expr(&node).expect("corpus input must convert")
}
fn find<'a>(corpus: &'a Corpus, id: &str) -> &'a Case {
    corpus
        .cases
        .iter()
        .find(|case| case.id == id)
        .expect("known case")
}
fn category_count(corpus: &Corpus, category: &str) -> usize {
    corpus
        .cases
        .iter()
        .filter(|case| case.category == category)
        .count()
}
fn checked_display(case: &Case) -> String {
    assert_eq!(parse(&case.input).to_string(), case.display);
    case.display.clone()
}
fn roundtrip(case: &Case) -> bool {
    let first = parse(&case.input);
    let shown = format!("{{{}}}", case.display);
    let Ok(second) = to_expr(&parse_protocol(&shown).expect("repr parses")) else {
        return false;
    };
    first == second || matches!((canon(&first), canon(&second)), (Ok(a), Ok(b)) if a == b)
}
macro_rules! pin {
    ($id:literal, $expected:literal) => {
        assert_eq!(find(&corpus(), $id).display, $expected, "case {}", $id)
    };
}
#[test]
fn corpus_has_at_least_300_cases() {
    assert!(corpus().cases.len() >= 300);
}
#[test]
fn corpus_ids_are_unique() {
    let corpus = corpus();
    let ids: BTreeSet<&str> = corpus.cases.iter().map(|case| case.id.as_str()).collect();
    assert_eq!(ids.len(), corpus.cases.len());
}
#[test]
fn corpus_covers_every_required_category() {
    for category in CATEGORIES.split_whitespace() {
        assert!(category_count(&corpus(), category) > 0);
    }
}
#[test]
fn every_required_category_has_several_cases() {
    let corpus = corpus();
    for category in CATEGORIES.split_whitespace() {
        let count = category_count(&corpus, category);
        assert!(count >= 5, "category {category} has only {count} cases");
    }
}
#[test]
fn every_case_matches_pinned_display() {
    for case in &corpus().cases {
        assert_eq!(parse(&case.input).to_string(), case.display);
    }
}
#[test]
fn every_display_avoids_adjacent_additive_signs() {
    for case in &corpus().cases {
        let shown = checked_display(case);
        for bad in ["+-", "+ -", "- -", "+ +", "--"] {
            assert!(!shown.contains(bad), "case {} contains {bad}", case.id);
        }
    }
}
#[test]
fn every_display_avoids_legacy_markers() {
    for case in &corpus().cases {
        let shown = checked_display(case);
        for bad in ["matrix(", "y^0(", "y^1(", "y^2(", "y^3("] {
            assert!(!shown.contains(bad), "case {} contains {bad}", case.id);
        }
    }
}
#[test]
fn every_roundtrip_case_roundtrips() {
    let corpus = corpus();
    let count = corpus.cases.iter().filter(|case| case.roundtrip).count();
    assert!(count >= 180, "only {count} roundtrip cases");
    for case in corpus.cases.iter().filter(|case| case.roundtrip) {
        assert!(roundtrip(case), "case {} does not roundtrip", case.id);
    }
}
#[test]
fn display_is_idempotent_for_roundtrip_cases() {
    for case in corpus().cases.iter().filter(|case| case.roundtrip) {
        let shown = parse(&case.input).to_string();
        let again = parse(&format!("{{{shown}}}"));
        assert_eq!(again.to_string(), shown, "case {}", case.id);
    }
}
#[test]
fn arithmetic_uses_spaced_operators() {
    pin!("arithmetic_08", "2 + 3 + 4");
    pin!("arithmetic_10", "2 - 3 - 4");
    pin!("arithmetic_32", "2 + 3*4 - 5");
}
#[test]
fn negative_terms_render_as_subtraction() {
    pin!("negative_01", "x - 3");
    pin!("negative_09", "2x - 3");
    pin!("negative_11", "x^2 - 2x + 1");
    pin!("negative_15", "-a - b - c");
}
#[test]
fn leading_negative_terms_keep_one_minus() {
    pin!("negative_03", "-x + 3");
    pin!("negative_27", "-1 - x");
    pin!("arithmetic_23", "-3/4 + 1/2");
}
#[test]
fn double_negatives_collapse_to_addition() {
    pin!("negative_07", "x + 3");
    pin!("negative_08", "x + y");
}
#[test]
fn subtraction_never_leaves_a_plus_minus_pair() {
    let corpus = corpus();
    for id in ["negative_01", "negative_04", "negative_19", "negative_23"] {
        assert!(!find(&corpus, id).display.contains("+ -"));
        assert!(!find(&corpus, id).display.contains("+-"));
    }
}
#[test]
fn product_of_groups_uses_juxtaposition() {
    pin!("products_03", "(x - 3)(x - 2)");
    pin!("products_08", "(x + 1)(x + 2)(x + 3)");
    pin!("products_18", "(a + b)(a - b)");
}
#[test]
fn numeric_coefficient_juxtaposes_symbols_and_groups() {
    pin!("products_01", "3(x + 1)");
    pin!("products_06", "2(x + 1)");
    pin!("negative_09", "2x - 3");
    pin!("products_14", "2x*y");
}
#[test]
fn numeric_literals_keep_explicit_multiplication() {
    pin!("products_11", "2*3*4");
    pin!("products_09", "2x*3");
    pin!("arithmetic_12", "2*3");
}
#[test]
fn additive_factors_inside_products_are_parenthesized() {
    pin!("products_19", "(x + 1)*y");
    pin!("products_20", "y*(x + 1)");
    pin!("products_17", "x*(x + 1)");
}
#[test]
fn fractions_use_slash_form() {
    pin!("fractions_01", "1/x");
    pin!("fractions_02", "1/(x + 1)");
    pin!("fractions_04", "(x + 1)/(x - 1)");
}
#[test]
fn fraction_denominators_parenthesize_sums_and_products() {
    pin!("fractions_05", "2x/(x + 1)");
    pin!("fractions_16", "(2x + 1)/(3x - 2)");
    pin!("fractions_17", "1/(x*y)");
}
#[test]
fn rational_factors_are_parenthesized_inside_products() {
    pin!("products_25", "3*(1/2)");
    pin!("products_26", "(1/2)*x");
    pin!("products_27", "x*(1/2)");
}
#[test]
fn powers_parenthesize_sum_bases() {
    pin!("powers_04", "(x + 1)^2");
    pin!("powers_21", "(a - b)^2");
    pin!("powers_22", "(a + b + c)^2");
}
#[test]
fn powers_parenthesize_compound_exponents() {
    pin!("powers_07", "x^(a + b)");
    pin!("powers_17", "e^(x + 1)");
    pin!("powers_23", "a^(b^c)");
}
#[test]
fn negative_exponents_render_as_fractions() {
    pin!("powers_03", "1/x");
    pin!("powers_19", "1/x^2");
    pin!("powers_18", "1/(1 + x)^2");
}
#[test]
fn radicals_wrap_sum_radicands() {
    pin!("functions_02", "sqrt(x)");
    pin!("functions_03", "sqrt(x + 1)");
    pin!("functions_04", "sqrt(x^2 + 1)");
    pin!("functions_06", "root(3,x + 1)");
}
#[test]
fn trig_and_log_wrap_sum_arguments() {
    pin!("functions_11", "ln(x + 1)");
    pin!("functions_16", "sin(x + 1)");
    pin!("functions_14", "log(x + 1,2)");
}
#[test]
fn complex_values_keep_explicit_star_before_i() {
    pin!("complex_01", "2 + 3*i");
    pin!("complex_02", "2 - 3*i");
    pin!("complex_17", "2*i");
    pin!("complex_11", "(2 + 3*i)^2");
}
#[test]
fn systems_keep_their_equation_list() {
    pin!("systems_01", "system(x + y = 3, x - y = 1)");
    pin!("systems_03", "system(x + y + z = 6, x - y = 0, y - z = 0)");
}
#[test]
fn calculus_nodes_use_call_forms() {
    pin!("calculus_04", "d/dx(x^2 + 1)");
    pin!("calculus_20", "lim(1/x, ->inf)");
    pin!("calculus_11", "integral(x^2, 0, 1)");
    pin!("calculus_15", "sum(n^2, n, 1, 5)");
}
#[test]
fn matrices_use_the_keyboard_protocol_form() {
    pin!("matrices_01", "mat({mat_row({1},{2})},{mat_row({3},{4})})");
    pin!(
        "matrices_16",
        "det(mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})}))"
    );
}
#[test]
fn matrix_rows_and_cells_are_braced() {
    let shown = find(&corpus(), "matrices_03").display.clone();
    assert!(shown.starts_with("mat({mat_row({"));
    assert!(shown.ends_with("})})"));
    assert!(!shown.contains("matrix("));
    assert!(!shown.contains('['));
}
#[test]
fn matrix_display_never_uses_bracketed_rows() {
    let corpus = corpus();
    for case in corpus
        .cases
        .iter()
        .filter(|case| case.category == "matrices")
    {
        assert!(!case.display.contains('['), "case {}", case.id);
        assert!(!case.display.contains("matrix("), "case {}", case.id);
    }
}
#[test]
fn ode_values_use_prime_notation() {
    pin!("ode_01", "y(0)");
    pin!("ode_03", "y'(0)");
    pin!("ode_04", "y''(0)");
    pin!("ode_05", "y'''(0)");
}
#[test]
fn ode_zero_order_never_uses_a_caret() {
    let corpus = corpus();
    for id in ["ode_01", "ode_02", "ode_07", "ode_19"] {
        assert!(!find(&corpus, id).display.contains('^'));
    }
}
#[test]
fn display_is_deterministic_for_every_case() {
    for case in &corpus().cases {
        let expr = parse(&case.input);
        assert_eq!(expr.to_string(), expr.to_string(), "case {}", case.id);
    }
}
#[test]
fn parenthesized_factor_count_is_balanced() {
    for case in &corpus().cases {
        let shown = checked_display(case);
        let (opens, closes) = (shown.matches('(').count(), shown.matches(')').count());
        assert_eq!(opens, closes, "case {} has unbalanced parentheses", case.id);
    }
}
#[test]
fn arithmetic_division_reduces_exact_values() {
    pin!("arithmetic_18", "3");
    pin!("arithmetic_19", "12/5");
    pin!("fractions_19", "1/2");
}
#[test]
fn corpus_has_at_least_180_roundtrip_cases() {
    assert!(corpus().cases.iter().filter(|case| case.roundtrip).count() >= 180);
}
#[test]
fn display_avoids_empty_multiplication_units() {
    for case in &corpus().cases {
        let shown = checked_display(case);
        assert!(!shown.contains("1*1"), "case {}", case.id);
        assert!(!shown.contains("*1*"), "case {}", case.id);
    }
}
#[test]
fn every_display_is_nonempty() {
    for case in &corpus().cases {
        assert!(!case.display.trim().is_empty(), "case {}", case.id);
    }
}
