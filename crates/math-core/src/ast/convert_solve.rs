//! Solve-oriented conversion that keeps reducible integer fractions open.

use super::{CoreNode, CoreNodeType, Expr, MAX_EXPR_DEPTH, MAX_EXPR_NODES, ParseError, RelOp};
use crate::num::{Int, Rat};

/// Converts a `CoreNode` for solving, keeping reducible integer fractions open.
pub(super) fn to_expr_for_solve(node: &CoreNode) -> Result<Expr, ParseError> {
    let expr = if is_pure_constant_arith(node) {
        convert_arith(node, 0)?
    } else if contains_fraction_mixed(node) {
        convert_preserving_mixed(node, 0)?
    } else {
        super::convert::convert(node, 0)?
    };
    check_limits(expr)
}

fn check_limits(expr: Expr) -> Result<Expr, ParseError> {
    if expr.node_count() > MAX_EXPR_NODES {
        return Err(ParseError::new(
            "too_many_nodes",
            0,
            format!("expression exceeds {MAX_EXPR_NODES} nodes"),
        ));
    }
    Ok(expr)
}

/// True when the whole tree is constant M1 arithmetic with numeric leaves.
fn is_pure_constant_arith(node: &CoreNode) -> bool {
    match node.kind {
        CoreNodeType::Constant => node.value.as_deref().is_some_and(is_numeric),
        CoreNodeType::Positive | CoreNodeType::Negative | CoreNodeType::Bracket => {
            node.children.len() == 1 && is_pure_constant_arith(&node.children[0])
        }
        CoreNodeType::Add | CoreNodeType::Multiply | CoreNodeType::MultiplyImplicit => {
            !node.children.is_empty() && node.children.iter().all(is_pure_constant_arith)
        }
        CoreNodeType::Subtract
        | CoreNodeType::Divide
        | CoreNodeType::Fraction
        | CoreNodeType::Power => {
            node.children.len() == 2 && node.children.iter().all(is_pure_constant_arith)
        }
        CoreNodeType::FractionMixed => {
            matches!(node.children.len(), 2 | 3) && node.children.iter().all(is_pure_constant_arith)
        }
        _ => false,
    }
}

/// True when the tree contains a mixed-fraction node.
fn contains_fraction_mixed(node: &CoreNode) -> bool {
    node.kind == CoreNodeType::FractionMixed || node.children.iter().any(contains_fraction_mixed)
}

fn is_numeric(text: &str) -> bool {
    Rat::parse_decimal(text).is_ok() || Int::parse_decimal(text).is_ok()
}

fn convert_arith(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ParseError::new(
            "max_depth",
            0,
            format!("expression depth exceeds {MAX_EXPR_DEPTH}"),
        ));
    }
    let next = depth + 1;
    match node.kind {
        CoreNodeType::Constant => super::convert::convert(node, depth),
        CoreNodeType::Add => Ok(Expr::add(convert_children(node, next)?)),
        CoreNodeType::Subtract => Ok(Expr::add(vec![
            child(node, 0, next)?,
            super::convert::negate(child(node, 1, next)?),
        ])),
        CoreNodeType::Multiply | CoreNodeType::MultiplyImplicit => {
            Ok(Expr::mul(convert_children(node, next)?))
        }
        CoreNodeType::Divide | CoreNodeType::Fraction => divide_node(node, next),
        CoreNodeType::FractionMixed => mixed_node(node, |child| convert_arith(child, next)),
        CoreNodeType::Positive | CoreNodeType::Bracket => child(node, 0, next),
        CoreNodeType::Negative => Ok(super::convert::negate(child(node, 0, next)?)),
        CoreNodeType::Power => Ok(Expr::pow(child(node, 0, next)?, child(node, 1, next)?)),
        _ => super::convert::convert(node, depth),
    }
}

fn convert_children(node: &CoreNode, depth: usize) -> Result<Vec<Expr>, ParseError> {
    node.children
        .iter()
        .map(|child| convert_arith(child, depth))
        .collect()
}

fn child(node: &CoreNode, index: usize, depth: usize) -> Result<Expr, ParseError> {
    let child = node.children.get(index).ok_or_else(|| {
        ParseError::new(
            "missing_child",
            0,
            format!("{} has no child {index}", node.kind.as_str()),
        )
    })?;
    convert_arith(child, depth)
}

/// Canonical conversion that still preserves three-part mixed fractions.
fn convert_preserving_mixed(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ParseError::new(
            "max_depth",
            0,
            format!("expression depth exceeds {MAX_EXPR_DEPTH}"),
        ));
    }
    let next = depth + 1;
    match node.kind {
        CoreNodeType::FractionMixed => {
            mixed_node(node, |child| convert_preserving_mixed(child, next))
        }
        CoreNodeType::Add => Ok(Expr::add(children_preserving(node, next)?)),
        CoreNodeType::Subtract => Ok(Expr::add(vec![
            child_preserving(node, 0, next)?,
            super::convert::negate(child_preserving(node, 1, next)?),
        ])),
        CoreNodeType::Multiply | CoreNodeType::MultiplyImplicit => {
            Ok(Expr::mul(children_preserving(node, next)?))
        }
        CoreNodeType::Divide | CoreNodeType::Fraction => Ok(super::convert::divide(
            child_preserving(node, 0, next)?,
            child_preserving(node, 1, next)?,
        )),
        CoreNodeType::Positive | CoreNodeType::Bracket => child_preserving(node, 0, next),
        CoreNodeType::Negative => Ok(super::convert::negate(child_preserving(node, 0, next)?)),
        CoreNodeType::Power => Ok(Expr::pow(
            child_preserving(node, 0, next)?,
            child_preserving(node, 1, next)?,
        )),
        CoreNodeType::Equals => relation_preserving(node, RelOp::Eq, next),
        CoreNodeType::NotEquals => relation_preserving(node, RelOp::Neq, next),
        CoreNodeType::LessThan => relation_preserving(node, RelOp::Lt, next),
        CoreNodeType::LessThanEqual => relation_preserving(node, RelOp::Le, next),
        CoreNodeType::GreaterThan => relation_preserving(node, RelOp::Gt, next),
        CoreNodeType::GreaterThanEqual => relation_preserving(node, RelOp::Ge, next),
        CoreNodeType::System => Ok(Expr::system(children_preserving(node, next)?)),
        _ => super::convert::convert(node, depth),
    }
}

fn children_preserving(node: &CoreNode, depth: usize) -> Result<Vec<Expr>, ParseError> {
    node.children
        .iter()
        .map(|child| convert_preserving_mixed(child, depth))
        .collect()
}

fn child_preserving(node: &CoreNode, index: usize, depth: usize) -> Result<Expr, ParseError> {
    let child = node.children.get(index).ok_or_else(|| {
        ParseError::new(
            "missing_child",
            0,
            format!("{} has no child {index}", node.kind.as_str()),
        )
    })?;
    convert_preserving_mixed(child, depth)
}

fn relation_preserving(node: &CoreNode, op: RelOp, depth: usize) -> Result<Expr, ParseError> {
    Ok(Expr::rel(
        op,
        child_preserving(node, 0, depth)?,
        child_preserving(node, 1, depth)?,
    ))
}

/// Converts a `FRACTION_MIXED` node while preserving its mixed structure.
fn mixed_node(
    node: &CoreNode,
    convert_child: impl Fn(&CoreNode) -> Result<Expr, ParseError> + Copy,
) -> Result<Expr, ParseError> {
    match node.children.len() {
        2 => {
            let numer = convert_child(
                node.children
                    .first()
                    .ok_or_else(|| missing_child(node, 0))?,
            )?;
            let denom = convert_child(node.children.get(1).ok_or_else(|| missing_child(node, 1))?)?;
            Ok(super::convert::divide(numer, denom))
        }
        3 => {
            let whole = convert_child(
                node.children
                    .first()
                    .ok_or_else(|| missing_child(node, 0))?,
            )?;
            let num = convert_child(node.children.get(1).ok_or_else(|| missing_child(node, 1))?)?;
            let den = convert_child(node.children.get(2).ok_or_else(|| missing_child(node, 2))?)?;
            let negative = node
                .children
                .first()
                .and_then(integer_literal)
                .is_some_and(|value| {
                    value.is_negative()
                        && node
                            .children
                            .get(1)
                            .and_then(integer_literal)
                            .is_some_and(|num| !num.is_negative())
                });
            if negative {
                let magnitude = node
                    .children
                    .first()
                    .and_then(integer_literal)
                    .map_or(whole, |value| Expr::Int(value.abs()));
                Ok(super::convert::negate(Expr::mixed(magnitude, num, den)))
            } else {
                Ok(Expr::mixed(whole, num, den))
            }
        }
        _ => Err(ParseError::new(
            "fraction_mixed_arity",
            0,
            format!(
                "FRACTION_MIXED expects 2 or 3 children, got {}",
                node.children.len()
            ),
        )),
    }
}

fn missing_child(node: &CoreNode, index: usize) -> ParseError {
    ParseError::new(
        "missing_child",
        0,
        format!("{} has no child {index}", node.kind.as_str()),
    )
}

/// Reads a signed integer literal, unwrapping unary signs and brackets.
fn integer_literal(node: &CoreNode) -> Option<Int> {
    match node.kind {
        CoreNodeType::Constant => Int::parse_decimal(node.value.as_deref()?).ok(),
        CoreNodeType::Positive | CoreNodeType::Bracket => integer_literal(node.children.first()?),
        CoreNodeType::Negative => Some(integer_literal(node.children.first()?)?.neg_val()),
        _ => None,
    }
}

fn divide_node(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if let (Some(numer), Some(denom)) = (
        node.children.first().and_then(integer_literal),
        node.children.get(1).and_then(integer_literal),
    ) && !denom.is_zero()
    {
        if !numer.abs().gcd(&denom.abs()).is_one() || denom.is_negative() {
            return Ok(Expr::mul(vec![
                Expr::Int(numer),
                Expr::pow(Expr::Int(denom), Expr::int(-1)),
            ]));
        }
        return Ok(divide(Expr::Int(numer), Expr::Int(denom)));
    }
    Ok(divide(child(node, 0, depth)?, child(node, 1, depth)?))
}

fn divide(left: Expr, right: Expr) -> Expr {
    if let (Expr::Int(numer), Expr::Int(denom)) = (&left, &right)
        && !denom.is_zero()
        && let Ok(value) = Rat::new(numer.clone(), denom.clone())
    {
        return if value.is_integer() {
            Expr::Int(value.numer())
        } else {
            Expr::Rat(value)
        };
    }
    Expr::mul(vec![left, Expr::pow(right, Expr::int(-1))])
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::{Expr, to_expr_for_solve};
    use crate::ast::to_expr;
    use crate::parser::parse_protocol;

    fn solved(input: &str) -> Expr {
        to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap()
    }

    fn canonical(input: &str) -> Expr {
        to_expr(&parse_protocol(input).unwrap()).unwrap()
    }

    #[test]
    fn canonical_conversion_still_reduces_fractions() {
        assert_eq!(canonical("{frac({6},{8})}"), Expr::rat(3, 4));
    }

    #[test]
    fn solve_conversion_keeps_reducible_fractions_unreduced() {
        assert_eq!(
            solved("{frac({6},{8})}"),
            Expr::mul(vec![Expr::int(6), Expr::pow(Expr::int(8), Expr::int(-1))])
        );
        assert_eq!(
            solved("{frac({-6},{8})}"),
            Expr::mul(vec![Expr::int(-6), Expr::pow(Expr::int(8), Expr::int(-1))])
        );
        assert_eq!(
            solved("{frac({6},{-8})}"),
            Expr::mul(vec![Expr::int(6), Expr::pow(Expr::int(-8), Expr::int(-1))])
        );
        assert_eq!(
            solved("{frac({-6},{-8})}"),
            Expr::mul(vec![Expr::int(-6), Expr::pow(Expr::int(-8), Expr::int(-1))])
        );
        assert_eq!(
            solved("{-frac({6},{8})}"),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::mul(vec![Expr::int(6), Expr::pow(Expr::int(8), Expr::int(-1))]),
            ])
        );
        assert_eq!(
            solved("{frac({6},{8})+frac({2},{3})}"),
            Expr::add(vec![
                Expr::mul(vec![Expr::int(6), Expr::pow(Expr::int(8), Expr::int(-1))]),
                Expr::rat(2, 3),
            ])
        );
    }

    #[test]
    fn solve_conversion_keeps_irreducible_fractions_canonical() {
        assert_eq!(solved("{frac({2},{3})}"), Expr::rat(2, 3));
        assert_eq!(solved("{frac({5},{6})}"), Expr::rat(5, 6));
        assert_eq!(
            solved("{frac({2},{3})+frac({5},{6})}"),
            Expr::add(vec![Expr::rat(2, 3), Expr::rat(5, 6)])
        );
    }

    #[test]
    fn solve_conversion_ignores_non_constant_arithmetic() {
        let input = "{frac({x},{8})}";
        assert_eq!(solved(input), canonical(input));
    }
}
