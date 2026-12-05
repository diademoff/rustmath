//! M3 wire round-trip for calculus nodes.

use super::convert::to_core_node as ast_to_core_node;
use super::{CoreNode, CoreNodeType, Expr, LimitDir, SymbolId};

/// Converts an M3 calculus expression back into its wire tree.
pub(super) fn to_core_node(expr: &Expr) -> CoreNode {
    match expr {
        Expr::Deriv { body, var, order } => deriv_node(body, var, *order),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => limit_node(body, var, point, *dir),
        Expr::Integral { body, var, bounds } => integral_node(body, var, bounds.as_ref()),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => eval_bar_node(body, var, lower, upper),
        _ => CoreNode::empty(CoreNodeType::Unknown),
    }
}

fn deriv_node(body: &Expr, var: &Option<SymbolId>, order: u8) -> CoreNode {
    match (var, order) {
        (None, 1) => CoreNode::branch(CoreNodeType::Derivation1, vec![ast_to_core_node(body)]),
        (None, 2) => CoreNode::branch(CoreNodeType::Derivation2Prime, vec![ast_to_core_node(body)]),
        (None, order) => CoreNode::branch(
            CoreNodeType::Derivation,
            vec![ast_to_core_node(body), order_node(order)],
        ),
        (Some(name), 1) => CoreNode::branch(
            CoreNodeType::Derivation1Diff,
            vec![variable_node(name), ast_to_core_node(body)],
        ),
        (Some(name), order) => CoreNode::branch(
            CoreNodeType::DerivationDiff,
            vec![
                variable_node(name),
                order_node(order),
                ast_to_core_node(body),
            ],
        ),
    }
}

fn limit_node(body: &Expr, var: &Option<SymbolId>, point: &Expr, dir: LimitDir) -> CoreNode {
    let kind = match dir {
        LimitDir::Both => CoreNodeType::Limit,
        LimitDir::Left => CoreNodeType::LimitLeft,
        LimitDir::Right => CoreNodeType::LimitRight,
    };
    match var {
        Some(name) => CoreNode::branch(
            kind,
            vec![
                variable_node(name),
                ast_to_core_node(point),
                ast_to_core_node(body),
            ],
        ),
        None => CoreNode::branch(kind, vec![ast_to_core_node(point), ast_to_core_node(body)]),
    }
}

fn integral_node(
    body: &Expr,
    var: &Option<SymbolId>,
    bounds: Option<&(Box<Expr>, Box<Expr>)>,
) -> CoreNode {
    match (var, bounds) {
        (Some(name), None) => CoreNode::branch(
            CoreNodeType::Integral,
            vec![ast_to_core_node(body), variable_node(name)],
        ),
        (None, None) => CoreNode::branch(CoreNodeType::Integral, vec![ast_to_core_node(body)]),
        (Some(name), Some((lower, upper))) => CoreNode::branch(
            CoreNodeType::IntegralDefinite,
            vec![
                ast_to_core_node(lower),
                ast_to_core_node(upper),
                ast_to_core_node(body),
                variable_node(name),
            ],
        ),
        (None, Some((lower, upper))) => CoreNode::branch(
            CoreNodeType::IntegralDefinite,
            vec![
                ast_to_core_node(lower),
                ast_to_core_node(upper),
                ast_to_core_node(body),
            ],
        ),
    }
}

fn eval_bar_node(body: &Expr, var: &Option<SymbolId>, lower: &Expr, upper: &Expr) -> CoreNode {
    match var {
        Some(name) => CoreNode::branch(
            CoreNodeType::IntegralRightDash,
            vec![
                ast_to_core_node(body),
                variable_node(name),
                ast_to_core_node(lower),
                ast_to_core_node(upper),
            ],
        ),
        None => CoreNode::branch(
            CoreNodeType::IntegralRightDash,
            vec![
                ast_to_core_node(body),
                ast_to_core_node(lower),
                ast_to_core_node(upper),
            ],
        ),
    }
}

fn order_node(order: u8) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Constant, order.to_string())
}

fn variable_node(name: &SymbolId) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Variable, name.as_str())
}
