//! Keyboard input protocol parser.
//!
//! The protocol is a brace-delimited S-expression whose groups contain infix
//! expressions: `{=({2x+3},{7})}`, `{frac({1},{2})}`, `system({...},{...})`.

pub(crate) mod grammar;
pub(crate) mod infix;
pub(crate) mod keywords;
pub(crate) mod lexer;

use crate::ast::{CoreNode, ParseError};

/// Maximum recursive nesting depth accepted by [`parse_protocol`].
pub const MAX_PARSE_DEPTH: usize = 64;

/// Separator used internally for an adjacency product such as `2x`.
pub(crate) const IMPLICIT_MUL: &str = "·";

/// Parses one keyboard-protocol string into its wire [`CoreNode`] tree.
///
/// # Errors
///
/// Returns a [`ParseError`] for empty input, malformed delimiters, unknown
/// operators, trailing tokens, or nesting deeper than [`MAX_PARSE_DEPTH`].
pub fn parse_protocol(input: &str) -> Result<CoreNode, ParseError> {
    let tokens = lexer::lex(input)?;
    if tokens.is_empty() {
        return Err(ParseError::new("empty_input", 0, "empty input"));
    }
    grammar::parse(tokens)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use crate::ast::CoreNodeType;
    use crate::parser::{MAX_PARSE_DEPTH, parse_protocol};

    fn parse(source: &str) -> crate::ast::CoreNode {
        parse_protocol(source).unwrap()
    }

    #[test]
    fn max_depth_constant() {
        assert_eq!(MAX_PARSE_DEPTH, 64);
    }

    #[test]
    fn simple_arithmetic() {
        let node = parse("{2+3}");
        assert_eq!(node.kind, CoreNodeType::Add);
        assert_eq!(node.children.len(), 2);
    }

    #[test]
    fn equality_protocol() {
        let node = parse("{=({2x+3},{7})}");
        assert_eq!(node.kind, CoreNodeType::Equals);
        assert_eq!(node.children[0].kind, CoreNodeType::Add);
    }

    #[test]
    fn empty_input_is_rejected() {
        assert_eq!(parse_protocol("").unwrap_err().code, "empty_input");
    }

    #[test]
    fn whitespace_only_input_is_rejected() {
        assert_eq!(parse_protocol(" \t\n").unwrap_err().code, "empty_input");
    }

    #[test]
    fn implicit_multiplication() {
        let node = parse("{2x}");
        assert_eq!(node.kind, CoreNodeType::MultiplyImplicit);
        assert_eq!(node.children[0].value.as_deref(), Some("2"));
        assert_eq!(node.children[1].value.as_deref(), Some("x"));
    }

    #[test]
    fn multi_letter_identifier_splits() {
        let node = parse("{xy}");
        assert_eq!(node.kind, CoreNodeType::MultiplyImplicit);
        assert_eq!(node.children[0].value.as_deref(), Some("x"));
        assert_eq!(node.children[1].value.as_deref(), Some("y"));
    }

    #[test]
    fn subscript_identifier_stays_whole() {
        let node = parse("{a_1}");
        assert_eq!(node.kind, CoreNodeType::Variable);
        assert_eq!(node.value.as_deref(), Some("a_1"));
    }

    #[test]
    fn function_name_with_parens_stays_whole() {
        let node = parse("{sin({x})}");
        assert_eq!(node.kind, CoreNodeType::Sin);
    }

    #[test]
    fn unary_minus_binds_weaker_than_power() {
        let node = parse("{-x^2}");
        assert_eq!(node.kind, CoreNodeType::Negative);
        assert_eq!(node.children[0].kind, CoreNodeType::Power);
    }

    #[test]
    fn parenthesised_negative_base() {
        let node = parse("{(-x)^2}");
        assert_eq!(node.kind, CoreNodeType::Power);
        assert_eq!(node.children[0].kind, CoreNodeType::Bracket);
    }

    #[test]
    fn power_is_right_associative() {
        let node = parse("{2^3^2}");
        assert_eq!(node.kind, CoreNodeType::Power);
        assert_eq!(node.children[1].kind, CoreNodeType::Power);
    }

    #[test]
    fn constants_are_recognised() {
        for (source, expected) in [
            ("{pi}", "π"),
            ("{\\pi}", "π"),
            ("{inf}", "∞"),
            ("{infty}", "∞"),
            ("{\\i}", "i"),
            ("{\\e}", "e"),
        ] {
            let node = parse(source);
            assert_eq!(node.kind, CoreNodeType::Constant, "{source}");
            assert_eq!(node.value.as_deref(), Some(expected), "{source}");
        }
    }

    #[test]
    fn plain_letters_are_variables() {
        assert_eq!(parse("{e}").kind, CoreNodeType::Variable);
        assert_eq!(parse("{i}").kind, CoreNodeType::Variable);
        assert_eq!(parse("{p}").kind, CoreNodeType::Variable);
    }

    #[test]
    fn decimal_number() {
        let node = parse("{2.5}");
        assert_eq!(node.value.as_deref(), Some("2.5"));
    }

    #[test]
    fn malformed_braces() {
        assert!(parse_protocol("{1+2").is_err());
        assert!(parse_protocol("1+2}").is_err());
        assert!(parse_protocol("{{1}}").is_err());
    }

    #[test]
    fn trailing_tokens() {
        assert_eq!(parse_protocol("{1}2").unwrap_err().code, "trailing_tokens");
    }

    #[test]
    fn deep_parentheses() {
        let source = format!(
            "{{{}1{}}}",
            "(".repeat(MAX_PARSE_DEPTH + 1),
            ")".repeat(MAX_PARSE_DEPTH + 1)
        );
        assert_eq!(parse_protocol(&source).unwrap_err().code, "max_depth");
    }

    #[test]
    fn bounded_parentheses_still_parse() {
        let source = format!("{{{}1{}}}", "(".repeat(8), ")".repeat(8));
        assert_eq!(parse(&source).kind, CoreNodeType::Bracket);
    }
}
