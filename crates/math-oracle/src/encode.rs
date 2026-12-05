//! Wire encoding of the typed IR and every M2 answer shape.

use math_core::ast::{
    Answer, BaseSet, Bound, Constraint, Endpoint, Expr, FuncKind, Interval, MathConst,
};
use serde_json::{Value, json};

use crate::OracleError;

pub(crate) fn wire(expr: &Expr) -> Result<Value, OracleError> {
    Ok(match expr {
        Expr::Int(value) => json!({ "int": value.to_string() }),
        Expr::Rat(value) => json!({
            "rat": { "num": value.numer().to_string(), "den": value.denom().to_string() }
        }),
        Expr::Const(kind) => json!({ "const": const_name(*kind) }),
        Expr::Symbol(name) => json!({ "symbol": name.as_str() }),
        Expr::Pow(base, exponent) => {
            json!({ "pow": { "base": wire(base)?, "exp": wire(exponent)? } })
        }
        Expr::Mul(items) => json!({ "mul": wire_all(items)? }),
        Expr::Add(items) => json!({ "add": wire_all(items)? }),
        Expr::Func(kind, args) => json!({
            "func": { "kind": func_name(*kind), "args": wire_all(args)? }
        }),
        Expr::Rel(op, left, right) => json!({
            "rel": { "op": op.as_str(), "left": wire(left)?, "right": wire(right)? }
        }),
        Expr::System(equations) => json!({ "system": wire_all(equations)? }),
        Expr::Opaque(_) => {
            return Err(OracleError::Encode(
                "opaque node is out of scope".to_owned(),
            ));
        }
        _ => return Err(OracleError::Encode("unknown expression variant".to_owned())),
    })
}

fn wire_all(items: &[Expr]) -> Result<Vec<Value>, OracleError> {
    items.iter().map(wire).collect()
}

pub(crate) fn wire_answer(answer: &Answer) -> Result<Value, OracleError> {
    Ok(match answer {
        Answer::Expr(expr) => json!({ "kind": "expr", "expr": wire(expr)? }),
        Answer::RootSet { roots, .. } => {
            let encoded = roots
                .iter()
                .map(|root| {
                    Ok(json!({
                        "expr": wire(&root.expr)?,
                        "multiplicity": root.multiplicity,
                    }))
                })
                .collect::<Result<Vec<Value>, OracleError>>()?;
            json!({ "kind": "roots", "roots": encoded })
        }
        Answer::IntervalSet { var, intervals } => json!({
            "kind": "intervals",
            "var": var.as_str(),
            "intervals": intervals
                .iter()
                .map(interval_json)
                .collect::<Result<Vec<Value>, OracleError>>()?,
        }),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => {
            let mut values = serde_json::Map::new();
            for (name, value) in assignments {
                values.insert(name.as_str().to_owned(), wire(value)?);
            }
            json!({
                "kind": "system",
                "assignments": values,
                "free_vars": free_vars.iter().map(|name| name.as_str()).collect::<Vec<_>>(),
            })
        }
        Answer::NoSolution { base_set } => json!({
            "kind": "no_solution",
            "base_set": base_name(*base_set),
        }),
        Answer::Identity(domain) => json!({
            "kind": "identity",
            "base_set": base_name(domain.base_set),
            "constraints": domain
                .constraints
                .iter()
                .map(constraint_json)
                .collect::<Result<Vec<Value>, OracleError>>()?,
        }),
        _ => return Err(OracleError::Encode("unknown answer variant".to_owned())),
    })
}

fn interval_json(interval: &Interval) -> Result<Value, OracleError> {
    Ok(json!({
        "lower": bound_json(interval.lower())?,
        "upper": bound_json(interval.upper())?,
    }))
}

fn bound_json(bound: &Bound) -> Result<Value, OracleError> {
    Ok(match bound.endpoint() {
        Endpoint::NegInf => json!({ "kind": "neg_inf" }),
        Endpoint::PosInf => json!({ "kind": "pos_inf" }),
        Endpoint::Finite(value) => json!({
            "kind": "finite",
            "expr": wire(value)?,
            "inclusive": bound.is_inclusive(),
        }),
        _ => return Err(OracleError::Encode("unknown endpoint variant".to_owned())),
    })
}

fn constraint_json(constraint: &Constraint) -> Result<Value, OracleError> {
    let (op, expr) = match constraint {
        Constraint::NonZero(expr) => ("ne", expr),
        Constraint::NonNegative(expr) => ("ge", expr),
        Constraint::Positive(expr) => ("gt", expr),
        Constraint::Negative(expr) => ("lt", expr),
        Constraint::Zero(expr) => ("eq", expr),
        _ => return Err(OracleError::Encode("unknown constraint variant".to_owned())),
    };
    Ok(json!({ "op": op, "expr": wire(expr)? }))
}

fn base_name(base: BaseSet) -> &'static str {
    match base {
        BaseSet::Real => "real",
        BaseSet::Complex => "complex",
        BaseSet::Integer => "integer",
        _ => "unknown",
    }
}

fn const_name(kind: MathConst) -> &'static str {
    match kind {
        MathConst::Pi => "pi",
        MathConst::E => "e",
        MathConst::I => "i",
        _ => "unknown",
    }
}

fn func_name(kind: FuncKind) -> &'static str {
    match kind {
        FuncKind::Sqrt => "sqrt",
        FuncKind::Abs => "abs",
        FuncKind::Root => "root",
        FuncKind::Ln => "ln",
        FuncKind::Log10 => "log10",
        FuncKind::Log => "log",
        _ => "unknown",
    }
}
