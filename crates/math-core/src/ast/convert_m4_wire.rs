//! M4 wire round-trip for sums, matrices, determinants and complex wrappers.

use super::convert::to_core_node as ast_to_core_node;
use super::{CoreNode, CoreNodeType, Expr, FuncKind, SymbolId};

/// Converts an M4 expression back into its wire tree.
pub(super) fn to_core_node(expr: &Expr) -> CoreNode {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => CoreNode::branch(
            CoreNodeType::SigmaDefinite,
            vec![
                variable_node(var),
                ast_to_core_node(lower),
                ast_to_core_node(upper),
                ast_to_core_node(body),
            ],
        ),
        Expr::Matrix(rows) => CoreNode::branch(
            CoreNodeType::Matrix,
            rows.iter()
                .map(|row| {
                    CoreNode::branch(
                        CoreNodeType::MatrixRow,
                        row.iter().map(ast_to_core_node).collect(),
                    )
                })
                .collect(),
        ),
        Expr::Det(inner) => {
            CoreNode::branch(CoreNodeType::Determinant, vec![ast_to_core_node(inner)])
        }
        Expr::FuncCall { name, order, args } => func_call_node(name, *order, args),
        Expr::Func(kind, args) => func_node(*kind, args),
        _ => CoreNode::empty(CoreNodeType::Unknown),
    }
}

fn func_call_node(name: &SymbolId, order: u8, args: &[Expr]) -> CoreNode {
    let mut children = vec![variable_node(name)];
    let kind = if order == 0 {
        CoreNodeType::Function
    } else {
        children.push(order_node(order));
        CoreNodeType::EvaluateExpression
    };
    children.extend(args.iter().map(ast_to_core_node));
    CoreNode::branch(kind, children)
}

fn func_node(kind: FuncKind, args: &[Expr]) -> CoreNode {
    let node_kind = match kind {
        FuncKind::Factorial => CoreNodeType::Factorial,
        FuncKind::Choose => CoreNodeType::Choose,
        FuncKind::Perm => CoreNodeType::PartialPermutationLeftSubscriptRightSubscript,
        FuncKind::Re => CoreNodeType::Real,
        FuncKind::Im => CoreNodeType::Imaginary,
        FuncKind::Conj => CoreNodeType::Conjugate,
        FuncKind::Arg => return arg_node(args),
        _ => return CoreNode::empty(CoreNodeType::Unknown),
    };
    CoreNode::branch(node_kind, args.iter().map(ast_to_core_node).collect())
}

fn arg_node(args: &[Expr]) -> CoreNode {
    let [z] = args else {
        return CoreNode::empty(CoreNodeType::Unknown);
    };
    CoreNode::branch(
        CoreNodeType::Function,
        vec![
            CoreNode::leaf(CoreNodeType::Variable, "arg"),
            ast_to_core_node(z),
        ],
    )
}

fn order_node(order: u8) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Constant, order.to_string())
}

fn variable_node(name: &SymbolId) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Variable, name.as_str())
}
