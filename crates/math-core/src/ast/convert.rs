//! Lossless bridge between the wire `CoreNode` tree and canonical [`Expr`].

use super::{CoreNode, CoreNodeType, Expr, FuncKind, MAX_EXPR_NODES, MathConst, ParseError, RelOp};
use crate::num::{Int, Rat};

/// Maximum structural depth accepted by [`to_expr`].
pub const MAX_EXPR_DEPTH: usize = 128;

/// Converts an M1 typed `CoreNode` into canonical `Expr`.
///
/// Typed nodes outside M1 and every unknown kind stay `Expr::Opaque`.
pub fn to_expr(node: &CoreNode) -> Result<Expr, ParseError> {
    let expr = convert(node, 0)?;
    if expr.node_count() > MAX_EXPR_NODES {
        return Err(ParseError::new(
            "too_many_nodes",
            0,
            format!("expression exceeds {MAX_EXPR_NODES} nodes"),
        ));
    }
    Ok(expr)
}

/// Converts a `CoreNode` for solving, keeping reducible integer fractions open.
///
/// Root-level pure constant arithmetic keeps fractions with a common divisor or
/// a negative denominator as `numer * denom^-1` so the arithmetic solver can
/// show GCD reduction. Irreducible positive-denominator fractions stay
/// [`Expr::Rat`]; non-arithmetic roots convert exactly like [`to_expr`].
pub fn to_expr_for_solve(node: &CoreNode) -> Result<Expr, ParseError> {
    super::convert_solve::to_expr_for_solve(node)
}

#[allow(clippy::too_many_lines)]
pub(super) fn convert(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ParseError::new(
            "max_depth",
            0,
            format!("expression depth exceeds {MAX_EXPR_DEPTH}"),
        ));
    }
    let next = depth + 1;
    match node.kind {
        CoreNodeType::Constant => convert_constant(node),
        CoreNodeType::Variable => Ok(Expr::sym(read_value(node)?)),
        CoreNodeType::Add => Ok(Expr::add(convert_children(node, next)?)),
        CoreNodeType::Subtract => Ok(Expr::add(vec![
            child(node, 0, next)?,
            negate(child(node, 1, next)?),
        ])),
        CoreNodeType::Multiply | CoreNodeType::MultiplyImplicit => {
            Ok(Expr::mul(convert_children(node, next)?))
        }
        CoreNodeType::Divide | CoreNodeType::Fraction => {
            Ok(divide(child(node, 0, next)?, child(node, 1, next)?))
        }
        CoreNodeType::FractionMixed => convert_mixed(node, next),
        CoreNodeType::Percentage => Ok(Expr::func(FuncKind::Percent, vec![child(node, 0, next)?])),
        CoreNodeType::Sequence => convert_sequence(node, next),
        CoreNodeType::Function if is_prime_factor_name(node) => Ok(Expr::func(
            FuncKind::PrimeFactor,
            convert_children(node, next)?,
        )),
        CoreNodeType::Function if is_poly_div_name(node) => {
            Ok(Expr::func(FuncKind::PolyDiv, convert_children(node, next)?))
        }
        CoreNodeType::Function if is_grad_name(node) => {
            Ok(Expr::func(FuncKind::Grad, convert_children(node, next)?))
        }
        CoreNodeType::Function if is_taylor_name(node) => convert_taylor(node, next),
        CoreNodeType::Function if node.value.as_deref() == Some("laplace") => {
            Ok(Expr::func(FuncKind::Laplace, convert_children(node, next)?))
        }
        CoreNodeType::Function if node.value.as_deref() == Some("ilaplace") => Ok(Expr::func(
            FuncKind::InvLaplace,
            convert_children(node, next)?,
        )),
        CoreNodeType::Function if matrix_decomp_kind(node).is_some() => {
            let Some(kind) = matrix_decomp_kind(node) else {
                return Err(ParseError::new(
                    "unknown_function",
                    0,
                    format!("unknown function {:?}", node.value),
                ));
            };
            Ok(Expr::func(kind, convert_children(node, next)?))
        }
        CoreNodeType::Positive | CoreNodeType::Bracket => child(node, 0, next),
        CoreNodeType::Negative => Ok(negate(child(node, 0, next)?)),
        CoreNodeType::Power => Ok(Expr::pow(child(node, 0, next)?, child(node, 1, next)?)),
        CoreNodeType::Root2 => Ok(Expr::func(FuncKind::Sqrt, vec![child(node, 0, next)?])),
        CoreNodeType::Root => Ok(Expr::root(child(node, 0, next)?, child(node, 1, next)?)),
        CoreNodeType::Abs => Ok(Expr::func(FuncKind::Abs, vec![child(node, 0, next)?])),
        CoreNodeType::Ln => Ok(Expr::ln(child(node, 0, next)?)),
        CoreNodeType::Log10 => Ok(Expr::log10(child(node, 0, next)?)),
        CoreNodeType::Log => Ok(Expr::log(child(node, 0, next)?, child(node, 1, next)?)),
        CoreNodeType::Exp => Ok(Expr::pow(
            Expr::constant(MathConst::E),
            child(node, 0, next)?,
        )),
        CoreNodeType::System => Ok(Expr::system(convert_children(node, next)?)),
        CoreNodeType::Equals => convert_relation(node, RelOp::Eq, next),
        CoreNodeType::NotEquals => convert_relation(node, RelOp::Neq, next),
        CoreNodeType::LessThan => convert_relation(node, RelOp::Lt, next),
        CoreNodeType::LessThanEqual => convert_relation(node, RelOp::Le, next),
        CoreNodeType::GreaterThan => convert_relation(node, RelOp::Gt, next),
        CoreNodeType::GreaterThanEqual => convert_relation(node, RelOp::Ge, next),
        _ => match super::convert_m3::convert(node, next)? {
            Some(expr) => Ok(expr),
            None => match super::convert_m4::convert(node, next)? {
                Some(expr) => Ok(expr),
                None => Ok(Expr::opaque(node.clone())),
            },
        },
    }
}

fn convert_constant(node: &CoreNode) -> Result<Expr, ParseError> {
    let text = read_value(node)?;
    let named = match text {
        "pi" | "\\pi" | "π" => Some(MathConst::Pi),
        "e" | "\\e" => Some(MathConst::E),
        "i" | "\\i" => Some(MathConst::I),
        "∞" | "inf" | "infty" | "\\infty" => Some(MathConst::Infinity),
        _ => None,
    };
    match named {
        Some(value) => Ok(Expr::constant(value)),
        None => parse_number(text),
    }
}

fn parse_number(text: &str) -> Result<Expr, ParseError> {
    let invalid = || ParseError::new("invalid_constant", 0, format!("invalid constant {text:?}"));
    if text.contains('.') {
        let value = Rat::parse_decimal(text).map_err(|_| invalid())?;
        return Ok(if value.is_integer() {
            Expr::Int(value.numer())
        } else {
            Expr::Rat(value)
        });
    }
    Ok(Expr::Int(Int::parse_decimal(text).map_err(|_| invalid())?))
}

fn convert_mixed(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    match node.children.len() {
        2 => Ok(divide(child(node, 0, depth)?, child(node, 1, depth)?)),
        3 => {
            let whole = child(node, 0, depth)?;
            let num = child(node, 1, depth)?;
            let den = child(node, 2, depth)?;
            if let Some(magnitude) = negative_whole(&whole)
                && is_non_negative(&num)
            {
                // `-2 1/3` means `-(2 + 1/3)`, never `-2 + 1/3`.
                return Ok(negate(Expr::add(vec![magnitude, divide(num, den)])));
            }
            Ok(Expr::add(vec![whole, divide(num, den)]))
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

/// Returns the absolute whole part when `whole` encodes a negative integer.
fn negative_whole(whole: &Expr) -> Option<Expr> {
    match whole {
        Expr::Int(value) if value.is_negative() => Some(Expr::Int(value.abs())),
        Expr::Mul(factors) => match factors.as_slice() {
            [Expr::Int(minus_one), Expr::Int(value)]
                if minus_one == &Int::from_i64(-1) && value.is_positive() =>
            {
                Some(Expr::Int(value.clone()))
            }
            _ => None,
        },
        _ => None,
    }
}

fn is_non_negative(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => !value.is_negative(),
        Expr::Rat(value) => !value.is_negative(),
        _ => true,
    }
}

fn convert_relation(node: &CoreNode, op: RelOp, depth: usize) -> Result<Expr, ParseError> {
    Ok(Expr::rel(
        op,
        child(node, 0, depth)?,
        child(node, 1, depth)?,
    ))
}

/// Converts the integer-operator `SEQUENCE` nodes that carry a call name.
fn convert_sequence(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    let kind = match node.value.as_deref() {
        Some("gcd") => FuncKind::Gcd,
        Some("lcm") => FuncKind::Lcm,
        Some("mod") => FuncKind::Mod,
        _ => return Ok(Expr::opaque(node.clone())),
    };
    Ok(Expr::func(kind, convert_children(node, depth)?))
}

/// True when a `FUNCTION` node names prime factorization explicitly.
fn is_prime_factor_name(node: &CoreNode) -> bool {
    matches!(node.value.as_deref(), Some("prime_factor" | "factor"))
}

fn is_poly_div_name(node: &CoreNode) -> bool {
    node.value.as_deref() == Some("polydiv")
}

fn is_grad_name(node: &CoreNode) -> bool {
    node.value.as_deref() == Some("grad")
}

fn is_taylor_name(node: &CoreNode) -> bool {
    matches!(node.value.as_deref(), Some("taylor" | "maclaurin"))
}

fn matrix_decomp_kind(node: &CoreNode) -> Option<FuncKind> {
    Some(match node.value.as_deref()? {
        "lu" => FuncKind::Lu,
        "qr" | "gram_schmidt" => FuncKind::Qr,
        "nullspace" => FuncKind::Nullspace,
        "colspace" => FuncKind::Colspace,
        _ => return None,
    })
}

/// Normalizes `maclaurin(f, x, n)` to `taylor(f, x, 0, n)`.
fn convert_taylor(node: &CoreNode, depth: usize) -> Result<Expr, ParseError> {
    let mut args = convert_children(node, depth)?;
    match args.len() {
        3 => args.insert(2, Expr::int(0)),
        4 => {}
        _ => {
            return Err(ParseError::new(
                "taylor_arity",
                0,
                format!("taylor expects 4 children, got {}", node.children.len()),
            ));
        }
    }
    Ok(Expr::func(FuncKind::Taylor, args))
}

fn convert_children(node: &CoreNode, depth: usize) -> Result<Vec<Expr>, ParseError> {
    node.children
        .iter()
        .map(|child| convert(child, depth))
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
    convert(child, depth)
}

fn read_value(node: &CoreNode) -> Result<&str, ParseError> {
    node.value.as_deref().ok_or_else(|| {
        ParseError::new(
            "missing_value",
            0,
            format!("{} requires a value", node.kind.as_str()),
        )
    })
}

pub(super) fn negate(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}

pub(super) fn divide(left: Expr, right: Expr) -> Expr {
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

/// Converts canonical `Expr` back into the wire tree deterministically.
///
/// `Expr::Opaque` is returned byte-identically.
pub fn to_core_node(expr: &Expr) -> CoreNode {
    if expr.is_neg_infinity() {
        return CoreNode::branch(
            CoreNodeType::Negative,
            vec![CoreNode::leaf(CoreNodeType::Constant, "∞")],
        );
    }
    match expr {
        Expr::Int(value) => int_node(value),
        Expr::Rat(value) => CoreNode::branch(
            CoreNodeType::Fraction,
            vec![int_node(&value.numer()), int_node(&value.denom())],
        ),
        Expr::Const(MathConst::I) => CoreNode::empty(CoreNodeType::Imaginary),
        Expr::Const(value) => CoreNode::leaf(CoreNodeType::Constant, const_name(*value)),
        Expr::Symbol(name) => CoreNode::leaf(CoreNodeType::Variable, name.as_str()),
        Expr::Pow(base, exponent) => CoreNode::branch(
            CoreNodeType::Power,
            vec![to_core_node(base), to_core_node(exponent)],
        ),
        Expr::Mul(items) => map_node(CoreNodeType::Multiply, items),
        Expr::Add(items) => map_node(CoreNodeType::Add, items),
        Expr::Func(kind, args) => match kind {
            FuncKind::Factorial
            | FuncKind::Choose
            | FuncKind::Perm
            | FuncKind::Re
            | FuncKind::Im
            | FuncKind::Conj
            | FuncKind::Arg => super::convert_m4_wire::to_core_node(expr),
            FuncKind::Percent => map_node(CoreNodeType::Percentage, args),
            FuncKind::Gcd => named_branch(CoreNodeType::Sequence, "gcd", args),
            FuncKind::Lcm => named_branch(CoreNodeType::Sequence, "lcm", args),
            FuncKind::Mod => named_branch(CoreNodeType::Sequence, "mod", args),
            FuncKind::PrimeFactor => named_branch(CoreNodeType::Function, "prime_factor", args),
            FuncKind::PolyDiv => named_branch(CoreNodeType::Function, "polydiv", args),
            FuncKind::Grad => named_branch(CoreNodeType::Function, "grad", args),
            FuncKind::Taylor => named_branch(CoreNodeType::Function, "taylor", args),
            FuncKind::Laplace => named_branch(CoreNodeType::Function, "laplace", args),
            FuncKind::InvLaplace => named_branch(CoreNodeType::Function, "ilaplace", args),
            FuncKind::Lu => named_branch(CoreNodeType::Function, "lu", args),
            FuncKind::Qr => named_branch(CoreNodeType::Function, "qr", args),
            FuncKind::Nullspace => named_branch(CoreNodeType::Function, "nullspace", args),
            FuncKind::Colspace => named_branch(CoreNodeType::Function, "colspace", args),
            _ => map_node(func_node_type(*kind), args),
        },
        Expr::Rel(op, left, right) => CoreNode::branch(
            rel_node_type(*op),
            vec![to_core_node(left), to_core_node(right)],
        ),
        Expr::System(items) => map_node(CoreNodeType::System, items),
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            super::convert_m3_wire::to_core_node(expr)
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => {
            super::convert_m4_wire::to_core_node(expr)
        }
        Expr::Opaque(node) => node.clone(),
    }
}

fn int_node(value: &Int) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Constant, value.to_string())
}

fn map_node(kind: CoreNodeType, items: &[Expr]) -> CoreNode {
    CoreNode::branch(kind, items.iter().map(to_core_node).collect())
}

/// Builds a call-like node whose operator name is part of the wire value.
fn named_branch(kind: CoreNodeType, name: &str, items: &[Expr]) -> CoreNode {
    CoreNode {
        kind,
        value: Some(name.to_owned()),
        children: items.iter().map(to_core_node).collect(),
    }
}

fn const_name(value: MathConst) -> &'static str {
    match value {
        MathConst::Pi => "pi",
        MathConst::E => "e",
        MathConst::I => "i",
        MathConst::Infinity => "∞",
    }
}

fn func_node_type(kind: FuncKind) -> CoreNodeType {
    match kind {
        FuncKind::Sqrt => CoreNodeType::Root2,
        FuncKind::Abs => CoreNodeType::Abs,
        FuncKind::Root => CoreNodeType::Root,
        FuncKind::Ln => CoreNodeType::Ln,
        FuncKind::Log10 => CoreNodeType::Log10,
        FuncKind::Log => CoreNodeType::Log,
        FuncKind::Mixed => CoreNodeType::FractionMixed,
        other => super::convert_m3::func_node_type(other),
    }
}

fn rel_node_type(op: RelOp) -> CoreNodeType {
    match op {
        RelOp::Eq => CoreNodeType::Equals,
        RelOp::Neq => CoreNodeType::NotEquals,
        RelOp::Lt => CoreNodeType::LessThan,
        RelOp::Le => CoreNodeType::LessThanEqual,
        RelOp::Gt => CoreNodeType::GreaterThan,
        RelOp::Ge => CoreNodeType::GreaterThanEqual,
    }
}
