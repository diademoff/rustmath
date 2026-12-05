//! Precedence-climbing infix builder over collected operands and signs.

use crate::ast::{CoreNode, CoreNodeType, ParseError};

use super::IMPLICIT_MUL;
use super::MAX_PARSE_DEPTH;
use super::keywords;

/// One item of an infix sequence: an operand or an operator sign.
#[derive(Clone, Debug)]
pub(crate) enum Item {
    Node(CoreNode),
    Sign(String),
}

/// Maps an operator to its binding power, from weak to strong.
fn precedence(op: &str) -> Option<u8> {
    Some(match op {
        "=" | "<" | "<=" | ">" | ">=" | "!=" => 1,
        "+" | "-" => 2,
        "*" | "/" => 3,
        IMPLICIT_MUL => 4,
        "^" => 5,
        _ => return None,
    })
}

fn operator_type(op: &str) -> Option<CoreNodeType> {
    if op == IMPLICIT_MUL {
        return Some(CoreNodeType::MultiplyImplicit);
    }
    keywords::symbol_type(op)
}

/// Builds a node from an empty, single-operand or full infix sequence.
pub(crate) fn items_to_node(items: Vec<Item>) -> Result<CoreNode, ParseError> {
    match items.len() {
        0 => Ok(CoreNode::empty(CoreNodeType::Empty)),
        1 => match items.into_iter().next() {
            Some(Item::Node(node)) => Ok(node),
            Some(Item::Sign(sign)) => build_infix(vec![Item::Sign(sign)]),
            None => Ok(CoreNode::empty(CoreNodeType::Empty)),
        },
        _ => build_infix(items),
    }
}

fn build_infix(items: Vec<Item>) -> Result<CoreNode, ParseError> {
    let mut parser = Infix {
        items: &items,
        pos: 0,
    };
    let node = parser.parse(1, 0)?;
    if parser.pos != items.len() {
        return Err(ParseError::new(
            "unparsed_expression",
            0,
            format!("unparsed expression from item {}", parser.pos),
        ));
    }
    Ok(node)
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

struct Infix<'a> {
    items: &'a [Item],
    pos: usize,
}

impl Infix<'_> {
    fn parse_unary(&mut self, depth: usize) -> Result<CoreNode, ParseError> {
        let unary_sign = if self.pos + 1 < self.items.len() {
            match &self.items[self.pos] {
                Item::Sign(sign) if sign == "-" || sign == "+" => Some(sign.clone()),
                _ => None,
            }
        } else {
            None
        };
        if let Some(sign) = unary_sign {
            self.pos += 1;
            // Unary signs bind weaker than `^`: `-x^2` is `-(x^2)`.
            let operand = self.parse(5, depth + 1)?;
            let kind = if sign == "-" {
                CoreNodeType::Negative
            } else {
                CoreNodeType::Positive
            };
            return Ok(CoreNode::branch(kind, vec![operand]));
        }
        match self.items.get(self.pos) {
            Some(Item::Node(node)) => {
                let node = node.clone();
                self.pos += 1;
                Ok(node)
            }
            _ => Err(ParseError::new(
                "expected_operand",
                0,
                "expected an operand",
            )),
        }
    }

    fn parse(&mut self, min_prec: u8, depth: usize) -> Result<CoreNode, ParseError> {
        check_depth(depth)?;
        let mut left = self.parse_unary(depth)?;
        while self.pos < self.items.len() {
            let Item::Sign(op) = &self.items[self.pos] else {
                break;
            };
            let prec = precedence(op).ok_or_else(|| {
                ParseError::new("unknown_operator", 0, format!("unknown operator {op:?}"))
            })?;
            if prec < min_prec {
                break;
            }
            let op = op.clone();
            self.pos += 1;
            // `^` is right-associative: `2^3^2` is `2^(3^2)`.
            let next_min = if op == "^" { prec } else { prec + 1 };
            let right = self.parse(next_min, depth + 1)?;
            let kind = operator_type(&op).ok_or_else(|| {
                ParseError::new("unknown_operator", 0, format!("unknown operator {op:?}"))
            })?;
            left = CoreNode::branch(kind, vec![left, right]);
        }
        Ok(left)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::parser::parse_protocol;

    fn parse(source: &str) -> CoreNode {
        parse_protocol(source).unwrap()
    }

    fn sign(value: &str) -> Item {
        Item::Sign(value.to_string())
    }

    fn num(value: &str) -> Item {
        Item::Node(CoreNode::leaf(CoreNodeType::Constant, value))
    }

    #[test]
    fn empty_items_are_empty_node() {
        assert_eq!(items_to_node(vec![]).unwrap().kind, CoreNodeType::Empty);
    }

    #[test]
    fn single_node_passes_through() {
        let node = CoreNode::leaf(CoreNodeType::Variable, "x");
        assert_eq!(items_to_node(vec![Item::Node(node.clone())]).unwrap(), node);
    }

    #[test]
    fn single_sign_is_rejected() {
        assert_eq!(
            items_to_node(vec![sign("-")]).unwrap_err().code,
            "expected_operand"
        );
    }

    #[test]
    fn addition_and_multiplication_precedence() {
        let node = parse("{2+3*4}");
        assert_eq!(node.kind, CoreNodeType::Add);
        assert_eq!(node.children[1].kind, CoreNodeType::Multiply);
    }

    #[test]
    fn multiplication_is_left_associative() {
        let node = parse("{2*3*4}");
        assert_eq!(node.kind, CoreNodeType::Multiply);
        assert_eq!(node.children[0].kind, CoreNodeType::Multiply);
        assert_eq!(node.children[1].value.as_deref(), Some("4"));
    }

    #[test]
    fn subtraction_is_left_associative() {
        let node = parse("{1-2-3}");
        assert_eq!(node.kind, CoreNodeType::Subtract);
        assert_eq!(node.children[0].kind, CoreNodeType::Subtract);
    }

    #[test]
    fn power_is_right_associative() {
        let node = parse("{2^3^2}");
        assert_eq!(node.kind, CoreNodeType::Power);
        assert_eq!(node.children[0].value.as_deref(), Some("2"));
        assert_eq!(node.children[1].kind, CoreNodeType::Power);
    }

    #[test]
    fn unary_minus_is_weaker_than_power() {
        let node = parse("{-x^2}");
        assert_eq!(node.kind, CoreNodeType::Negative);
        assert_eq!(node.children[0].kind, CoreNodeType::Power);
    }

    #[test]
    fn unary_plus_is_weaker_than_power() {
        let node = parse("{+x^2}");
        assert_eq!(node.kind, CoreNodeType::Positive);
        assert_eq!(node.children[0].kind, CoreNodeType::Power);
    }

    #[test]
    fn parenthesised_unary_then_power() {
        let node = parse("{(-x)^2}");
        assert_eq!(node.kind, CoreNodeType::Power);
        assert_eq!(node.children[0].kind, CoreNodeType::Bracket);
    }

    #[test]
    fn relation_has_lowest_precedence() {
        let node = parse("{2*x=6}");
        assert_eq!(node.kind, CoreNodeType::Equals);
        assert_eq!(node.children[0].kind, CoreNodeType::Multiply);
    }

    #[test]
    fn implicit_multiplication_binds_tighter_than_explicit() {
        let node = items_to_node(vec![
            num("2"),
            sign(IMPLICIT_MUL),
            num("3"),
            sign("*"),
            num("4"),
        ])
        .unwrap();
        assert_eq!(node.kind, CoreNodeType::Multiply);
        assert_eq!(node.children[0].kind, CoreNodeType::MultiplyImplicit);
    }

    #[test]
    fn precedence_table() {
        assert_eq!(precedence("="), Some(1));
        assert_eq!(precedence("+"), Some(2));
        assert_eq!(precedence("*"), Some(3));
        assert_eq!(precedence(IMPLICIT_MUL), Some(4));
        assert_eq!(precedence("^"), Some(5));
        assert_eq!(precedence("%"), None);
    }

    #[test]
    fn operator_type_table() {
        assert_eq!(
            operator_type(IMPLICIT_MUL),
            Some(CoreNodeType::MultiplyImplicit)
        );
        assert_eq!(operator_type("-"), Some(CoreNodeType::Subtract));
        assert_eq!(operator_type("@"), None);
    }

    #[test]
    fn dangling_operator_is_rejected() {
        assert_eq!(
            items_to_node(vec![num("1"), sign("+")]).unwrap_err().code,
            "expected_operand"
        );
    }
}
