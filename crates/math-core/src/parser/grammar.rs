//! Recursive-descent grammar for the keyboard protocol.

use crate::ast::{CoreNode, CoreNodeType, ParseError};

use super::MAX_PARSE_DEPTH;
use super::infix::Item;
use super::keywords;
use super::lexer::{Kind, Token};

/// Parses a non-empty token stream and rejects trailing tokens.
pub(crate) fn parse(tokens: Vec<Token>) -> Result<CoreNode, ParseError> {
    let mut parser = Parser { tokens, index: 0 };
    let node = parser.parse_expression(0)?;
    match parser.peek() {
        Some(token) => Err(ParseError::new(
            "trailing_tokens",
            token.pos,
            format!("unexpected trailing token {:?}", token.value),
        )),
        None => Ok(node),
    }
}

fn check_depth(depth: usize) -> Result<(), ParseError> {
    if depth > MAX_PARSE_DEPTH {
        Err(ParseError::new(
            "max_depth",
            0,
            format!("parse depth exceeds {MAX_PARSE_DEPTH}"),
        ))
    } else {
        Ok(())
    }
}

pub(super) fn push_node(items: &mut Vec<Item>, node: CoreNode) {
    if matches!(items.last(), Some(Item::Node(_))) {
        items.push(Item::Sign(super::IMPLICIT_MUL.to_string()));
    }
    items.push(Item::Node(node));
}

/// Splits a multi-letter identifier into single letters and numeric suffixes.
///
/// Digits must stay numeric: treating `x2` as `x * variable("2")` silently
/// produced a variable named "2" instead of the number.
fn push_split_identifier(items: &mut Vec<Item>, chunk: &str) {
    let mut chars = chunk.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch.is_ascii_digit() {
            let mut digits = String::from(ch);
            while let Some(digit) = chars.peek().filter(|next| next.is_ascii_digit()) {
                digits.push(*digit);
                chars.next();
            }
            push_node(items, CoreNode::leaf(CoreNodeType::Constant, digits));
        } else {
            push_node(
                items,
                CoreNode::leaf(CoreNodeType::Variable, ch.to_string()),
            );
        }
    }
}

struct Parser {
    tokens: Vec<Token>,
    index: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.index)
    }

    fn take(&mut self) -> Option<Token> {
        let token = self.tokens.get(self.index).cloned();
        if token.is_some() {
            self.index += 1;
        }
        token
    }

    fn expect(&mut self, expected: &str) -> Result<Token, ParseError> {
        let offset = self.peek().map_or(0, |token| token.pos);
        match self.take() {
            Some(token) if token.value == expected => Ok(token),
            Some(token) => Err(ParseError::new(
                "unexpected_token",
                token.pos,
                format!("expected {expected:?}, got {:?}", token.value),
            )),
            None => Err(ParseError::new(
                "unexpected_end",
                offset,
                format!("expected {expected:?}, found end of input"),
            )),
        }
    }

    fn parse_expression(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        match self.peek() {
            None => Err(ParseError::new("empty_input", 0, "empty input")),
            Some(token) if token.value == "system" => self.parse_system(depth),
            Some(token) if token.value == "{" => self.parse_group(depth),
            Some(token) => Err(ParseError::new(
                "expected_expression",
                token.pos,
                format!("expected '{{' or 'system(', got {:?}", token.value),
            )),
        }
    }

    fn parse_system(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        self.expect("system")?;
        self.expect("(")?;
        let mut rows = vec![self.parse_group(depth + 1)?];
        while self.peek().is_some_and(|token| token.value == ",") {
            self.take();
            rows.push(self.parse_group(depth + 1)?);
        }
        self.expect(")")?;
        Ok(CoreNode::branch(CoreNodeType::System, rows))
    }

    fn parse_group(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        let open = self.expect("{")?;
        let items = self.collect_items("}", depth, open.pos)?;
        super::infix::items_to_node(items)
    }

    fn collect_items(
        &mut self,
        terminator: &str,
        depth: usize,
        open_pos: usize,
    ) -> Result<Vec<Item>, ParseError> {
        check_depth(depth)?;
        let mut items = Vec::new();
        loop {
            let value = match self.peek() {
                None => {
                    return Err(ParseError::new(
                        "unclosed_group",
                        open_pos,
                        format!("missing closing {terminator:?}"),
                    ));
                }
                Some(token) => token.value.clone(),
            };
            if value == terminator {
                self.take();
                return Ok(items);
            }
            if keywords::is_symbol(&value) {
                self.take();
                items.push(Item::Sign(value));
                continue;
            }
            if value == "(" {
                let part = self.parse_paren(&mut items, depth + 1)?;
                push_node(&mut items, part);
                continue;
            }
            if let Some(constant) = keywords::constant_value(&value) {
                self.take();
                push_node(&mut items, CoreNode::leaf(CoreNodeType::Constant, constant));
                continue;
            }
            if value == "mod" && matches!(items.last(), Some(Item::Node(_))) {
                let is_call = self.next_paren_has_comma();
                if !is_call {
                    self.take();
                    items.push(Item::Sign(value));
                    continue;
                }
            }
            if let Some(chunk) = self.take_split_identifier() {
                push_split_identifier(&mut items, &chunk);
                continue;
            }
            let part = self.parse_name(depth)?;
            push_node(&mut items, part);
        }
    }

    fn next_paren_has_comma(&self) -> bool {
        if !self
            .tokens
            .get(self.index + 1)
            .is_some_and(|token| token.value == "(")
        {
            return false;
        }
        let mut depth = 0usize;
        for token in self.tokens.iter().skip(self.index + 1) {
            match token.value.as_str() {
                "(" | "{" | "[" => depth += 1,
                ")" | "}" | "]" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return false;
                    }
                }
                "," if depth == 1 => return true,
                _ => {}
            }
        }
        false
    }

    fn parse_paren(&mut self, items: &mut Vec<Item>, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        let last_sign = match items.last() {
            Some(Item::Sign(sign)) => Some(sign.clone()),
            _ => None,
        };
        let next_is_brace = self
            .tokens
            .get(self.index + 1)
            .is_some_and(|token| token.value == "{");
        if let Some(sign) = last_sign {
            if keywords::is_relational(&sign) && next_is_brace {
                items.pop();
                return self.parse_operand_list(&sign, depth);
            }
            if next_is_brace {
                let next_pos = self.tokens.get(self.index + 1).map(|token| token.pos);
                return Err(ParseError::new(
                    "operand_list_after_arithmetic",
                    next_pos.unwrap_or(0),
                    format!("operand lists are only valid after a relation, not {sign:?}"),
                ));
            }
        }
        self.parse_bracket(depth)
    }

    fn parse_operand_list(&mut self, sign: &str, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        self.expect("(")?;
        let mut args = vec![self.parse_argument(depth + 1)?];
        while self.peek().is_some_and(|token| token.value == ",") {
            self.take();
            args.push(self.parse_argument(depth + 1)?);
        }
        self.expect(")")?;
        let kind = keywords::symbol_type(sign).ok_or_else(|| {
            ParseError::new("unknown_operator", 0, format!("unknown operator {sign:?}"))
        })?;
        Ok(CoreNode::branch(kind, args))
    }

    /// Parses a braced argument or a bare signed integer such as `(-360)`.
    fn parse_argument(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        let signed_number = self.peek().is_some_and(|token| token.value == "-")
            && self
                .tokens
                .get(self.index + 1)
                .is_some_and(|token| keywords::is_number(&token.value));
        if signed_number {
            self.take();
            let Some(number) = self.take() else {
                return Err(ParseError::new(
                    "unexpected_end",
                    0,
                    "expected a number after '-'",
                ));
            };
            let constant = CoreNode::leaf(CoreNodeType::Constant, number.value);
            return Ok(CoreNode::branch(CoreNodeType::Negative, vec![constant]));
        }
        self.parse_group(depth)
    }

    fn parse_bracket(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        let open = self.expect("(")?;
        let items = self.collect_items(")", depth, open.pos)?;
        let inner = super::infix::items_to_node(items)?;
        Ok(CoreNode::branch(CoreNodeType::Bracket, vec![inner]))
    }

    fn take_split_identifier(&mut self) -> Option<String> {
        let token = self.peek()?;
        if !keywords::is_identifier(&token.value)
            || token.value.chars().count() < 2
            || token.value.contains('_')
            || token.value == "square"
        {
            return None;
        }
        if self
            .tokens
            .get(self.index + 1)
            .is_some_and(|next| next.value == "(")
        {
            return None;
        }
        let value = token.value.clone();
        self.index += 1;
        Some(value)
    }

    fn parse_name(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        let offset = self.peek().map_or(0, |token| token.pos);
        let Some(token) = self.take() else {
            return Err(ParseError::new("unexpected_end", offset, "expected a name"));
        };
        if token.kind != Kind::Name {
            return Err(ParseError::new(
                "expected_name",
                token.pos,
                format!("expected a name, got {:?}", token.value),
            ));
        }
        let has_args = self.peek().is_some_and(|next| next.value == "(");
        if has_args
            && keywords::constant_value(&token.value).is_none()
            && !keywords::is_number(&token.value)
        {
            return self.parse_call(&token, depth);
        }
        if let Some(kind) = keywords::symbol_type(&token.value) {
            return Ok(CoreNode::leaf(kind, token.value));
        }
        leaf(&token.value, token.pos)
    }

    fn parse_call(&mut self, token: &Token, depth: usize) -> Result<CoreNode, ParseError> {
        self.expect("(")?;
        let mut args = vec![self.parse_argument(depth + 1)?];
        while self.peek().is_some_and(|next| next.value == ",") {
            self.take();
            args.push(self.parse_argument(depth + 1)?);
        }
        self.expect(")")?;
        call(&token.value, args, token.pos)
    }
}

pub(super) fn call(name: &str, args: Vec<CoreNode>, pos: usize) -> Result<CoreNode, ParseError> {
    let kind = keywords::resolve_keyword(name).ok_or_else(|| {
        ParseError::new(
            "unknown_operator",
            pos,
            format!("unknown operator {name:?}"),
        )
    })?;
    // `gcd`, `lcm` and `mod` all map to `SEQUENCE`; keep the call name.
    if (kind == CoreNodeType::Sequence && matches!(name, "gcd" | "lcm" | "mod"))
        || (kind == CoreNodeType::Function
            && matches!(
                name,
                "prime_factor"
                    | "factor"
                    | "polydiv"
                    | "grad"
                    | "taylor"
                    | "maclaurin"
                    | "laplace"
                    | "ilaplace"
                    | "lu"
                    | "qr"
                    | "gram_schmidt"
                    | "nullspace"
                    | "colspace"
                    | "dot"
                    | "cross"
                    | "erf"
                    | "Si"
                    | "Ci"
                    | "Ei"
                    | "li"
                    | "fresnels"
                    | "fresnelc"
            ))
    {
        let mut node = CoreNode::branch(kind, args);
        node.value = Some(name.to_owned());
        return Ok(node);
    }
    Ok(CoreNode::branch(kind, args))
}

fn leaf(text: &str, pos: usize) -> Result<CoreNode, ParseError> {
    if keywords::is_number(text) {
        return Ok(CoreNode::leaf(CoreNodeType::Constant, text));
    }
    if let Some(value) = keywords::constant_value(text) {
        return Ok(CoreNode::leaf(CoreNodeType::Constant, value));
    }
    if keywords::keyword_type(text).is_some() && keywords::symbol_type(text).is_none() {
        let Some(kind) = keywords::keyword_type(text) else {
            return Err(missing_keyword(text, pos));
        };
        return Ok(CoreNode::empty(kind));
    }
    if keywords::is_identifier(text) || keywords::is_greek_command(text) {
        return Ok(CoreNode::leaf(CoreNodeType::Variable, text));
    }
    Err(ParseError::new(
        "unrecognized_token",
        pos,
        format!("unable to parse token {text:?}"),
    ))
}

fn missing_keyword(text: &str, pos: usize) -> ParseError {
    ParseError::new(
        "unrecognized_token",
        pos,
        format!("unable to parse token {text:?}"),
    )
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#[rustfmt::skip]
mod tests {
    use super::*;
    use crate::parser::parse_protocol;

    fn parse(source: &str) -> CoreNode { parse_protocol(source).unwrap() }

    #[test] fn empty_group_is_empty_node() { assert_eq!(parse("{}").kind, CoreNodeType::Empty); }
    #[test] fn single_number_group() { let node = parse("{42}"); assert_eq!(node.kind, CoreNodeType::Constant); assert_eq!(node.value.as_deref(), Some("42")); }
    #[test] fn function_call_arguments() { let node = parse("{frac({1},{2})}"); assert_eq!(node.kind, CoreNodeType::Fraction); assert_eq!(node.children.len(), 2); }
    #[test] fn bare_signed_function_argument() { let node = parse("{prime_factor(-360)}"); assert_eq!(node.children.len(), 1); assert_eq!(node.children[0].kind, CoreNodeType::Negative); }
    #[test] fn nested_function_calls() { let node = parse("{root2({frac({1},{2})})}"); assert_eq!(node.kind, CoreNodeType::Root2); assert_eq!(node.children[0].kind, CoreNodeType::Fraction); }
    #[test] fn keyword_without_arguments() { let node = parse("{sin}"); assert_eq!(node.kind, CoreNodeType::MultiplyImplicit); assert_eq!(node.children.len(), 2); }
    #[test] fn keyword_with_empty_group_argument() { let node = parse("{imag({})}"); assert_eq!(node.kind, CoreNodeType::Imaginary); assert_eq!(node.children[0].kind, CoreNodeType::Empty); }
    #[test] fn system_rows() { let node = parse("system({=({x},{1})},{=({y},{2})})"); assert_eq!(node.kind, CoreNodeType::System); assert_eq!(node.children.len(), 2); }
    #[test] fn relational_operand_list() { for sign in ["=", "<", "<=", ">", ">=", "!="] { let source = format!("{{{sign}({{1}},{{2}})}}"); assert_eq!(parse(&source).children.len(), 2, "{sign}"); } }
    #[test] fn infix_relation_followed_by_parenthesized_rhs() { for sign in ["=", "<", "<=", ">", ">=", "!="] { let node = parse(&format!("{{x{sign}(2+3)^2}}")); assert_eq!(node.children.len(), 2, "{sign}"); } let eq = parse("{frac({x+23},{6})=(frac({5},{root2({3})}))^2}"); assert_eq!(eq.kind, CoreNodeType::Equals); }
    #[test] fn arithmetic_operand_list_is_rejected() { assert_eq!(parse_protocol("{*({1},{2})}").unwrap_err().code, "operand_list_after_arithmetic"); }
    #[test] fn arithmetic_paren_then_brace_is_rejected() { assert_eq!(parse_protocol("{2*({3+4})}").unwrap_err().code, "operand_list_after_arithmetic"); }
    #[test] fn bracket_grouping() { let node = parse("{2*(3+4)}"); assert_eq!(node.kind, CoreNodeType::Multiply); assert_eq!(node.children[1].kind, CoreNodeType::Bracket); }
    #[test] fn bracket_inside_group_after_operand_is_implicit() { let node = parse("{(x+1)(x-1)}"); assert_eq!(node.kind, CoreNodeType::MultiplyImplicit); assert_eq!(node.children.len(), 2); }
    #[test] fn unclosed_brace_is_rejected() { assert_eq!(parse_protocol("{1+2").unwrap_err().code, "unclosed_group"); }
    #[test] fn missing_closure_inside_parens() { assert_eq!(parse_protocol("{2*(3+4}").unwrap_err().code, "expected_name"); }
    #[test] fn unexpected_closing_brace() { assert_eq!(parse_protocol("}").unwrap_err().code, "expected_expression"); }
    #[test] fn trailing_tokens_are_rejected() { assert_eq!(parse_protocol("{1} {2}").unwrap_err().code, "trailing_tokens"); assert_eq!(parse_protocol("{1}x").unwrap_err().code, "trailing_tokens"); }
    #[test] fn expression_must_start_with_group() { assert_eq!(parse_protocol("1+2").unwrap_err().code, "expected_expression"); }
    #[test] fn unknown_call_is_rejected() { assert_eq!(parse_protocol("{nope({1})}").unwrap_err().code, "unknown_operator"); }
    #[test] fn unrecognized_leaf_is_rejected() { assert_eq!(parse_protocol("{#}").unwrap_err().code, "unrecognized_token"); }
    #[test] fn missing_system_paren() { assert_eq!(parse_protocol("system({=({x},{1})}").unwrap_err().code, "unexpected_end"); }
    #[test] fn deep_nesting_is_rejected() { let source = format!("{{{}1{}}}", "(".repeat(80), ")".repeat(80)); assert_eq!(parse_protocol(&source).unwrap_err().code, "max_depth"); }
}
