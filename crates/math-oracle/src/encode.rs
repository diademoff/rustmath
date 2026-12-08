//! Wire encoding of the typed IR and every M2 answer shape.

use math_core::ast::{
    Answer, BaseSet, Bound, Constraint, DivergenceKind, Endpoint, Expr, FuncKind, Interval,
    LimitDir, MathConst,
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
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            wire_calculus(expr)?
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => {
            crate::encode_m4::wire_expr(expr)?
        }
        _ => return Err(OracleError::Encode("unknown expression variant".to_owned())),
    })
}

pub(crate) fn wire_all(items: &[Expr]) -> Result<Vec<Value>, OracleError> {
    items.iter().map(wire).collect()
}

fn wire_calculus(expr: &Expr) -> Result<Value, OracleError> {
    Ok(match expr {
        Expr::Deriv { body, var, order } => json!({
            "deriv": {
                "body": wire(body)?,
                "var": var.as_ref().map(|v| v.as_str()),
                "order": order,
            }
        }),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => json!({
            "limit": {
                "body": wire(body)?,
                "var": var.as_ref().map(|v| v.as_str()),
                "point": wire(point)?,
                "dir": limit_dir_name(*dir),
            }
        }),
        Expr::Integral { body, var, bounds } => json!({
            "integral": {
                "body": wire(body)?,
                "var": var.as_ref().map(|v| v.as_str()),
                "bounds": match bounds {
                    Some((lo, hi)) => Some(json!({ "lower": wire(lo)?, "upper": wire(hi)? })),
                    None => None,
                },
            }
        }),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => json!({
            "eval_bar": {
                "body": wire(body)?,
                "var": var.as_ref().map(|v| v.as_str()),
                "lower": wire(lower)?,
                "upper": wire(upper)?,
            }
        }),
        _ => return Err(OracleError::Encode("non-calculus node".to_owned())),
    })
}

fn limit_dir_name(dir: LimitDir) -> &'static str {
    match dir {
        LimitDir::Both => "both",
        LimitDir::Left => "left",
        LimitDir::Right => "right",
        _ => "both",
    }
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
        } => wire_system_answer(assignments, free_vars)?,
        Answer::SolutionTuples { vars, tuples, .. } => wire_tuples_answer(vars, tuples)?,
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
        Answer::Antiderivative { .. }
        | Answer::Diverges { .. }
        | Answer::PeriodicSet { .. }
        | Answer::PeriodicIntervalSet { .. } => wire_m3_answer(answer)?,
        Answer::Complex(_)
        | Answer::Series(_)
        | Answer::Eigen(_)
        | Answer::Conic(_)
        | Answer::FunctionAnalysis(_)
        | Answer::Ode(_) => crate::encode_m4::wire_answer_m4(answer)?,
        _ => return Err(OracleError::Encode("unknown answer variant".to_owned())),
    })
}

fn wire_system_answer(
    assignments: &std::collections::BTreeMap<math_core::ast::SymbolId, Expr>,
    free_vars: &[math_core::ast::SymbolId],
) -> Result<Value, OracleError> {
    let mut values = serde_json::Map::new();
    for (name, value) in assignments {
        values.insert(name.as_str().to_owned(), wire(value)?);
    }
    Ok(json!({
        "kind": "system",
        "assignments": values,
        "free_vars": free_vars.iter().map(|name| name.as_str()).collect::<Vec<_>>(),
    }))
}

fn wire_tuples_answer(
    vars: &[math_core::ast::SymbolId],
    tuples: &[std::collections::BTreeMap<math_core::ast::SymbolId, Expr>],
) -> Result<Value, OracleError> {
    let mut wired = Vec::with_capacity(tuples.len());
    for tuple in tuples {
        let mut map = serde_json::Map::new();
        for (name, value) in tuple {
            map.insert(name.as_str().to_owned(), wire(value)?);
        }
        wired.push(Value::Object(map));
    }
    Ok(json!({
        "kind": "tuples",
        "vars": vars.iter().map(|name| name.as_str()).collect::<Vec<_>>(),
        "tuples": wired,
    }))
}

fn wire_m3_answer(answer: &Answer) -> Result<Value, OracleError> {
    Ok(match answer {
        Answer::Antiderivative {
            expr,
            var,
            constant,
        } => json!({
            "kind": "antiderivative",
            "expr": wire(expr)?,
            "var": var.as_str(),
            "constant": constant.as_str(),
        }),
        Answer::Diverges { kind } => json!({
            "kind": "diverges",
            "divergence": divergence_name(*kind),
        }),
        Answer::PeriodicSet { var, families, .. } => json!({
            "kind": "periodic",
            "var": var.as_str(),
            "families": families
                .iter()
                .map(|family| {
                    Ok(json!({
                        "base": wire(&family.base)?,
                        "period": wire(&family.period)?,
                        "param": family.param.as_str(),
                    }))
                })
                .collect::<Result<Vec<Value>, OracleError>>()?,
        }),
        Answer::PeriodicIntervalSet { var, intervals } => json!({
            "kind": "periodic_intervals",
            "var": var.as_str(),
            "intervals": intervals
                .iter()
                .map(|item| {
                    Ok(json!({
                        "lower": wire(&item.lower)?,
                        "upper": wire(&item.upper)?,
                        "lower_closed": item.lower_closed,
                        "upper_closed": item.upper_closed,
                        "period": wire(&item.period)?,
                        "param": item.param.as_str(),
                    }))
                })
                .collect::<Result<Vec<Value>, OracleError>>()?,
        }),
        _ => return Err(OracleError::Encode("unknown answer variant".to_owned())),
    })
}

pub(crate) fn interval_json(interval: &Interval) -> Result<Value, OracleError> {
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

pub(crate) fn constraint_json(constraint: &Constraint) -> Result<Value, OracleError> {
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

pub(crate) fn base_name(base: BaseSet) -> &'static str {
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
        MathConst::Infinity => "inf",
        _ => "unknown",
    }
}

fn divergence_name(kind: DivergenceKind) -> &'static str {
    match kind {
        DivergenceKind::PosInfinity => "pos_infinity",
        DivergenceKind::NegInfinity => "neg_infinity",
        DivergenceKind::DoesNotExist => "does_not_exist",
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
        FuncKind::Sin => "sin",
        FuncKind::Cos => "cos",
        FuncKind::Tan => "tan",
        FuncKind::Cot => "cot",
        FuncKind::Sec => "sec",
        FuncKind::Csc => "csc",
        FuncKind::Asin => "asin",
        FuncKind::Acos => "acos",
        FuncKind::Atan => "atan",
        FuncKind::Acot => "acot",
        FuncKind::Asec => "asec",
        FuncKind::Acsc => "acsc",
        FuncKind::Sinh => "sinh",
        FuncKind::Cosh => "cosh",
        FuncKind::Tanh => "tanh",
        FuncKind::Coth => "coth",
        FuncKind::Sech => "sech",
        FuncKind::Csch => "csch",
        FuncKind::Asinh => "asinh",
        FuncKind::Acosh => "acosh",
        FuncKind::Atanh => "atanh",
        FuncKind::Acoth => "acoth",
        FuncKind::Asech => "asech",
        FuncKind::Acsch => "acsch",
        FuncKind::Sign => "sign",
        FuncKind::Factorial => "factorial",
        FuncKind::Choose => "choose",
        FuncKind::Perm => "perm",
        FuncKind::Re => "re",
        FuncKind::Im => "im",
        FuncKind::Conj => "conj",
        FuncKind::Arg => "arg",
        FuncKind::Mixed => "mixed",
        FuncKind::Percent => "percent",
        FuncKind::Gcd => "gcd",
        FuncKind::Lcm => "lcm",
        FuncKind::Mod => "mod",
        FuncKind::PrimeFactor => "prime_factor",
        FuncKind::PolyDiv => "polydiv",
        FuncKind::Grad => "grad",
        FuncKind::Taylor => "taylor",
        FuncKind::Laplace => "laplace",
        FuncKind::InvLaplace => "ilaplace",
        FuncKind::Lu => "lu",
        FuncKind::Qr => "qr",
        FuncKind::Nullspace => "nullspace",
        FuncKind::Colspace => "colspace",
        _ => "unknown",
    }
}
