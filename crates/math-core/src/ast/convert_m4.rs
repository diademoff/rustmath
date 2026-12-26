//! M4 wire promotions for sums, matrices, determinants, combinatorics and complex wrappers.

use super::convert::convert as convert_node;
use super::{
    CoreNode, CoreNodeType, Expr, FuncKind, MAX_MATRIX_DIM, MathConst, ParseError, SymbolId,
};

/// Converts one promoted M4 node, or returns `None` for other kinds.
pub(super) fn convert(node: &CoreNode, depth: usize) -> Result<Option<Expr>, ParseError> {
    let expr = match node.kind {
        CoreNodeType::SigmaDefinite => Some(convert_sum(node, depth)?),
        CoreNodeType::Matrix => Some(convert_matrix(node, depth)?),
        CoreNodeType::Determinant
        | CoreNodeType::Determinant2
        | CoreNodeType::Determinant3
        | CoreNodeType::Determinant3Sarrus
        | CoreNodeType::Determinant4
        | CoreNodeType::Determinant5 => Some(convert_det(node, depth)?),
        CoreNodeType::Factorial => Some(convert_factorial(node, depth)?),
        CoreNodeType::Choose
        | CoreNodeType::ChooseLeftSubscriptRightSubscript
        | CoreNodeType::ChooseLocalize => Some(convert_named(node, FuncKind::Choose, depth)?),
        CoreNodeType::PartialPermutationLeftSubscriptRightSubscript | CoreNodeType::Variation => {
            Some(convert_named(node, FuncKind::Perm, depth)?)
        }
        CoreNodeType::Real => Some(convert_named(node, FuncKind::Re, depth)?),
        CoreNodeType::Conjugate => Some(convert_named(node, FuncKind::Conj, depth)?),
        CoreNodeType::Imaginary => Some(convert_imaginary(node, depth)?),
        CoreNodeType::Function | CoreNodeType::EvaluateExpression => {
            Some(convert_func_call(node, depth)?)
        }
        _ => None,
    };
    Ok(expr)
}

fn convert_sum(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if node.children.len() != 4 {
        return Err(arity(node, "4"));
    }
    let var = variable_at(node, 0)?;
    Ok(Expr::sum(
        child(node, 3, depth)?,
        var,
        child(node, 1, depth)?,
        child(node, 2, depth)?,
    ))
}

fn convert_matrix(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if node.children.is_empty() || node.children.len() > MAX_MATRIX_DIM {
        return Err(ParseError::new(
            "matrix_dim_or_nesting",
            0,
            format!("MATRIX expects 1..={MAX_MATRIX_DIM} rows"),
        ));
    }
    let mut rows = Vec::with_capacity(node.children.len());
    for row in &node.children {
        if row.kind != CoreNodeType::MatrixRow {
            return Err(ParseError::new(
                "matrix_dim_or_nesting",
                0,
                "MATRIX expects MATRIX_ROW children",
            ));
        }
        if row.children.is_empty() || row.children.len() > MAX_MATRIX_DIM {
            return Err(ParseError::new(
                "matrix_dim_or_nesting",
                0,
                format!("MATRIX_ROW expects 1..={MAX_MATRIX_DIM} cells"),
            ));
        }
        let cells = row
            .children
            .iter()
            .map(|cell| convert_cell(cell, depth))
            .collect::<Result<Vec<_>, _>>()?;
        rows.push(cells);
    }
    let width = rows.first().map_or(0, Vec::len);
    if rows.iter().any(|row| row.len() != width) {
        return Err(ParseError::new(
            "matrix_dim_or_nesting",
            0,
            "MATRIX must be rectangular",
        ));
    }
    Ok(Expr::matrix(rows))
}

fn convert_cell(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    let expr = convert_node(node, depth)?;
    if matches!(expr, Expr::Matrix(_) | Expr::Rel(..) | Expr::System(_)) {
        return Err(ParseError::new(
            "matrix_dim_or_nesting",
            0,
            "nested MATRIX cells are rejected",
        ));
    }
    Ok(expr)
}

fn convert_det(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if node.children.len() != 1 {
        return Err(arity(node, "1"));
    }
    Ok(Expr::det(child(node, 0, depth)?))
}

fn convert_factorial(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if node.children.len() != 1 {
        return Err(arity(node, "1"));
    }
    Ok(Expr::func(
        FuncKind::Factorial,
        vec![child(node, 0, depth)?],
    ))
}

fn convert_named(node: &CoreNode, kind: FuncKind, depth: usize) -> Result<Expr, ParseError> {
    if node.children.is_empty() {
        return Err(arity(node, "1 or more"));
    }
    let args = node
        .children
        .iter()
        .map(|arg| convert_node(arg, depth))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Expr::func(kind, args))
}

fn convert_imaginary(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.as_slice() {
        [] => Ok(Expr::constant(MathConst::I)),
        [child] if child.kind == CoreNodeType::Empty => Ok(Expr::constant(MathConst::I)),
        [child] => Ok(Expr::func(FuncKind::Im, vec![convert_node(child, depth)?])),
        _ => Err(arity(node, "0 or 1")),
    }
}

fn convert_func_call(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if node.kind == CoreNodeType::Function
        && let Some(arg) = as_arg_inner(node, depth)?
    {
        return Ok(arg);
    }
    let (name_index, order) = match node.kind {
        CoreNodeType::EvaluateExpression => (0, order_at(node, 1, depth)?),
        _ => (0, 0),
    };
    let name = variable_at(node, name_index)?;
    let start = if node.kind == CoreNodeType::EvaluateExpression {
        2
    } else {
        1
    };
    let args = node
        .children
        .iter()
        .skip(start)
        .map(|arg| convert_node(arg, depth))
        .collect::<Result<Vec<_>, _>>()?;
    if args.is_empty() {
        return Err(arity(node, "1 or more"));
    }
    Ok(Expr::func_call(name, order, args))
}

fn as_arg_inner(node: &CoreNode, depth: usize) -> Result<Option<Expr>, ParseError> {
    let [name, body] = node.children.as_slice() else {
        return Ok(None);
    };
    if name.kind != CoreNodeType::Variable || name.value.as_deref() != Some("arg") {
        return Ok(None);
    }
    Ok(Some(Expr::func(
        FuncKind::Arg,
        vec![convert_node(body, depth)?],
    )))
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

fn flatten_var_name(node: &CoreNode, out: &mut String) -> bool {
    match node.kind {
        CoreNodeType::Variable | CoreNodeType::Constant => {
            if let Some(v) = &node.value {
                out.push_str(v);
                true
            } else {
                false
            }
        }
        CoreNodeType::MultiplyImplicit | CoreNodeType::Multiply if !node.children.is_empty() => {
            node.children.iter().all(|c| flatten_var_name(c, out))
        }
        _ => false,
    }
}

fn variable_at(node: &CoreNode, index: usize) -> Result<SymbolId, ParseError> {
    let child = node.children.get(index).ok_or_else(|| {
        ParseError::new(
            "missing_child",
            0,
            format!("{} has no child {index}", node.kind.as_str()),
        )
    })?;
    let mut combined = String::new();
    if flatten_var_name(child, &mut combined) && !combined.is_empty() {
        return Ok(SymbolId::new(combined));
    }
    Err(ParseError::new(
        "expected_variable",
        0,
        format!("{} expects a variable child {index}", node.kind.as_str()),
    ))
}

fn order_at(node: &CoreNode, index: usize, depth: usize) -> Result<u8, ParseError> {
    match child(node, index, depth)? {
        Expr::Int(value)
            if value
                .to_i64()
                .and_then(|number| u8::try_from(number).ok())
                .is_some() =>
        {
            Ok(value
                .to_i64()
                .and_then(|number| u8::try_from(number).ok())
                .unwrap_or(0))
        }
        _ => Err(ParseError::new(
            "invalid_evaluation_order",
            0,
            "EVALUATE_EXPRESSION expects an order in 0..=255",
        )),
    }
}

fn arity(node: &CoreNode, expected: &str) -> ParseError {
    ParseError::new(
        "m4_arity",
        0,
        format!(
            "{} expects {expected} children, got {}",
            node.kind.as_str(),
            node.children.len()
        ),
    )
}
