//! M3 wire promotions for calculus and trigonometric nodes.

use super::convert::convert as convert_node;
use super::{CoreNode, CoreNodeType, Expr, FuncKind, LimitDir, MathConst, ParseError, SymbolId};

/// Converts one promoted M3 node, or returns `None` for other kinds.
pub(super) fn convert(node: &CoreNode, depth: usize) -> Result<Option<Expr>, ParseError> {
    if let Some(kind) = func_kind(node.kind) {
        if node.children.len() != 1 {
            return Err(arity(node, "1"));
        }
        return Ok(Some(Expr::func(kind, vec![child(node, 0, depth)?])));
    }
    let expr = match node.kind {
        CoreNodeType::Degree => {
            if node.children.len() != 1 {
                return Err(arity(node, "1"));
            }
            Some(Expr::mul(vec![
                child(node, 0, depth)?,
                Expr::constant(MathConst::Pi),
                Expr::pow(Expr::int(180), Expr::int(-1)),
            ]))
        }
        CoreNodeType::Derivation1 | CoreNodeType::Prime | CoreNodeType::Derivation1Prime => {
            if node.children.len() != 1 {
                return Err(arity(node, "1"));
            }
            Some(collapse_prime_deriv(child(node, 0, depth)?, 1))
        }
        CoreNodeType::Derivation2Prime => {
            if node.children.len() != 1 {
                return Err(arity(node, "1"));
            }
            Some(collapse_prime_deriv(child(node, 0, depth)?, 2))
        }
        CoreNodeType::Derivation1Diff => Some(convert_deriv_diff(node, depth)?),
        CoreNodeType::Derivation => Some(convert_deriv(node, depth)?),
        CoreNodeType::DerivationDiff => Some(convert_deriv_explicit(node, depth)?),
        CoreNodeType::Limit | CoreNodeType::LimitLeft | CoreNodeType::LimitRight => {
            Some(convert_limit(node, depth)?)
        }
        CoreNodeType::Integral => Some(convert_integral(node, depth)?),
        CoreNodeType::IntegralDefinite => Some(convert_definite(node, depth)?),
        CoreNodeType::IntegralRightDash => Some(convert_eval_bar(node, depth)?),
        _ => None,
    };
    Ok(expr)
}

fn collapse_prime_deriv(inner: Expr, add: u8) -> Expr {
    match inner {
        Expr::Deriv {
            body,
            var: None,
            order,
        } if order.checked_add(add).is_some_and(|total| total <= 6) => {
            Expr::deriv(*body, None, order + add)
        }
        other => Expr::deriv(other, None, add),
    }
}

fn convert_deriv_diff(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if node.children.len() != 2 {
        return Err(arity(node, "2"));
    }
    let var = variable_at(node, 0)?;
    Ok(Expr::deriv(child(node, 1, depth)?, Some(var), 1))
}

fn convert_deriv(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.len() {
        1 => Ok(Expr::deriv(child(node, 0, depth)?, None, 1)),
        2 => Ok(Expr::deriv(
            child(node, 0, depth)?,
            None,
            order_at(node, 1, depth)?,
        )),
        3 => Ok(Expr::deriv(
            child(node, 2, depth)?,
            Some(variable_at(node, 0)?),
            order_at(node, 1, depth)?,
        )),
        _ => Err(arity(node, "1, 2 or 3")),
    }
}

fn convert_deriv_explicit(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.len() {
        2 => convert_deriv_diff(node, depth),
        3 => Ok(Expr::deriv(
            child(node, 2, depth)?,
            Some(variable_at(node, 0)?),
            order_at(node, 1, depth)?,
        )),
        _ => Err(arity(node, "2 or 3")),
    }
}

fn convert_limit(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    let dir = limit_dir(node.kind);
    match node.children.len() {
        2 => Ok(Expr::limit(
            child(node, 1, depth)?,
            None,
            child(node, 0, depth)?,
            dir,
        )),
        3 => Ok(Expr::limit(
            child(node, 2, depth)?,
            Some(variable_at(node, 0)?),
            child(node, 1, depth)?,
            dir,
        )),
        _ => Err(arity(node, "2 or 3")),
    }
}

fn convert_integral(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.len() {
        1 => Ok(Expr::integral(child(node, 0, depth)?, None, None)),
        2 => Ok(Expr::integral(
            child(node, 0, depth)?,
            Some(variable_at(node, 1)?),
            None,
        )),
        _ => Err(arity(node, "1 or 2")),
    }
}

fn convert_definite(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.len() {
        3 => Ok(Expr::integral(
            child(node, 2, depth)?,
            None,
            Some((child(node, 0, depth)?, child(node, 1, depth)?)),
        )),
        4 => Ok(Expr::integral(
            child(node, 2, depth)?,
            Some(variable_at(node, 3)?),
            Some((child(node, 0, depth)?, child(node, 1, depth)?)),
        )),
        _ => Err(arity(node, "3 or 4")),
    }
}

fn convert_eval_bar(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.len() {
        3 => Ok(Expr::eval_bar(
            child(node, 0, depth)?,
            None,
            child(node, 1, depth)?,
            child(node, 2, depth)?,
        )),
        4 => Ok(Expr::eval_bar(
            child(node, 0, depth)?,
            Some(variable_at(node, 1)?),
            child(node, 2, depth)?,
            child(node, 3, depth)?,
        )),
        _ => Err(arity(node, "3 or 4")),
    }
}

fn limit_dir(kind: CoreNodeType) -> LimitDir {
    match kind {
        CoreNodeType::LimitLeft => LimitDir::Left,
        CoreNodeType::LimitRight => LimitDir::Right,
        _ => LimitDir::Both,
    }
}

fn child(node: &CoreNode, index: usize, depth: usize) -> Result<Expr, ParseError> {
    let child = node.children.get(index).ok_or_else(|| {
        ParseError::new(
            "missing_child",
            0,
            format!("{} has no child {index}", node.kind.as_str()),
        )
    })?;
    convert_node(child, depth)
}

fn variable_at(node: &CoreNode, index: usize) -> Result<SymbolId, ParseError> {
    let child = node.children.get(index).ok_or_else(|| {
        ParseError::new(
            "missing_child",
            0,
            format!("{} has no child {index}", node.kind.as_str()),
        )
    })?;
    if child.kind != CoreNodeType::Variable {
        return Err(ParseError::new(
            "expected_variable",
            0,
            format!("{} expects a variable child {index}", node.kind.as_str()),
        ));
    }
    let name = child.value.as_deref().ok_or_else(|| {
        ParseError::new(
            "missing_value",
            0,
            format!("{} requires a value", node.kind.as_str()),
        )
    })?;
    Ok(SymbolId::new(name))
}

fn order_at(node: &CoreNode, index: usize, depth: usize) -> Result<u8, ParseError> {
    let value = child(node, index, depth)?;
    let order = match value {
        Expr::Int(value) => value
            .to_i64()
            .and_then(|number| u8::try_from(number).ok())
            .filter(|number| *number >= 1),
        _ => None,
    };
    order.ok_or_else(|| {
        ParseError::new(
            "invalid_derivative_order",
            0,
            format!("{} expects an order in 1..=255", node.kind.as_str()),
        )
    })
}

fn arity(node: &CoreNode, expected: &str) -> ParseError {
    ParseError::new(
        "calculus_arity",
        0,
        format!(
            "{} expects {expected} children, got {}",
            node.kind.as_str(),
            node.children.len()
        ),
    )
}

/// Maps a promoted M3 function node kind to its typed kind.
pub(super) fn func_kind(kind: CoreNodeType) -> Option<FuncKind> {
    Some(match kind {
        CoreNodeType::Sin => FuncKind::Sin,
        CoreNodeType::Cos => FuncKind::Cos,
        CoreNodeType::Tan => FuncKind::Tan,
        CoreNodeType::Cot => FuncKind::Cot,
        CoreNodeType::Sec => FuncKind::Sec,
        CoreNodeType::Csc => FuncKind::Csc,
        CoreNodeType::Asin => FuncKind::Asin,
        CoreNodeType::Acos => FuncKind::Acos,
        CoreNodeType::Atan => FuncKind::Atan,
        CoreNodeType::Acot => FuncKind::Acot,
        CoreNodeType::Asec => FuncKind::Asec,
        CoreNodeType::Acsc => FuncKind::Acsc,
        CoreNodeType::Sinh => FuncKind::Sinh,
        CoreNodeType::Cosh => FuncKind::Cosh,
        CoreNodeType::Tanh => FuncKind::Tanh,
        CoreNodeType::Coth => FuncKind::Coth,
        CoreNodeType::Sech => FuncKind::Sech,
        CoreNodeType::Csch => FuncKind::Csch,
        CoreNodeType::Asinh => FuncKind::Asinh,
        CoreNodeType::Acosh => FuncKind::Acosh,
        CoreNodeType::Atanh => FuncKind::Atanh,
        CoreNodeType::Acoth => FuncKind::Acoth,
        CoreNodeType::Asech => FuncKind::Asech,
        CoreNodeType::Acsch => FuncKind::Acsch,
        CoreNodeType::Sign => FuncKind::Sign,
        _ => return None,
    })
}

/// Maps a typed M3 function kind to its wire node kind.
pub(super) fn func_node_type(kind: FuncKind) -> CoreNodeType {
    match kind {
        FuncKind::Sin => CoreNodeType::Sin,
        FuncKind::Cos => CoreNodeType::Cos,
        FuncKind::Tan => CoreNodeType::Tan,
        FuncKind::Cot => CoreNodeType::Cot,
        FuncKind::Sec => CoreNodeType::Sec,
        FuncKind::Csc => CoreNodeType::Csc,
        FuncKind::Asin => CoreNodeType::Asin,
        FuncKind::Acos => CoreNodeType::Acos,
        FuncKind::Atan => CoreNodeType::Atan,
        FuncKind::Acot => CoreNodeType::Acot,
        FuncKind::Asec => CoreNodeType::Asec,
        FuncKind::Acsc => CoreNodeType::Acsc,
        FuncKind::Sinh => CoreNodeType::Sinh,
        FuncKind::Cosh => CoreNodeType::Cosh,
        FuncKind::Tanh => CoreNodeType::Tanh,
        FuncKind::Coth => CoreNodeType::Coth,
        FuncKind::Sech => CoreNodeType::Sech,
        FuncKind::Csch => CoreNodeType::Csch,
        FuncKind::Asinh => CoreNodeType::Asinh,
        FuncKind::Acosh => CoreNodeType::Acosh,
        FuncKind::Atanh => CoreNodeType::Atanh,
        FuncKind::Acoth => CoreNodeType::Acoth,
        FuncKind::Asech => CoreNodeType::Asech,
        FuncKind::Acsch => CoreNodeType::Acsch,
        FuncKind::Sign => CoreNodeType::Sign,
        _ => CoreNodeType::Unknown,
    }
}
