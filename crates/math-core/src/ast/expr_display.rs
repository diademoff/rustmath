//! Precedence-aware human-readable formatting for [`Expr`].

use core::fmt;

use super::{Expr, FuncKind, LimitDir, MathConst};

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(value) => write!(f, "{value}"),
            Self::Rat(value) => write!(f, "{value}"),
            Self::Const(MathConst::Pi) => f.write_str("pi"),
            Self::Const(MathConst::E) => f.write_str("e"),
            Self::Const(MathConst::I) => f.write_str("i"),
            Self::Const(MathConst::Infinity) => f.write_str("inf"),
            Self::Symbol(name) => write!(f, "{name}"),
            Self::Pow(base, exponent) => write_pow(f, base, exponent),
            Self::Mul(items) => write_mul(f, items),
            Self::Add(items) => write_sequence(f, items, "+"),
            Self::Func(kind, args) => {
                write!(f, "{}(", func_name(*kind))?;
                write_sequence(f, args, ",")?;
                f.write_str(")")
            }
            Self::Rel(op, left, right) => write!(f, "{left} {} {right}", op.as_str()),
            Self::System(items) => {
                f.write_str("system(")?;
                write_sequence(f, items, ", ")?;
                f.write_str(")")
            }
            Self::Deriv { .. }
            | Self::Limit { .. }
            | Self::Integral { .. }
            | Self::EvalBar { .. }
            | Self::Sum { .. }
            | Self::Matrix(_)
            | Self::Det(_)
            | Self::FuncCall { .. } => write_calculus(self, f),
            Self::Opaque(node) => write!(f, "{node}"),
        }
    }
}

fn write_calculus(expr: &Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        Expr::Deriv { body, var, order } => match (var, order) {
            (Some(name), 1) => write!(f, "d/d{name}({body})"),
            (Some(name), order) => write!(f, "d^{order}/d{name}^{order}({body})"),
            (None, 1) => write!(f, "d({body})"),
            (None, order) => write!(f, "d^{order}({body})"),
        },
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => {
            let arrow = match dir {
                LimitDir::Both => "->",
                LimitDir::Left => "->-",
                LimitDir::Right => "->+",
            };
            match var {
                Some(name) => write!(f, "lim({body}, {name}{arrow}{point})"),
                None => write!(f, "lim({body}, {arrow}{point})"),
            }
        }
        Expr::Integral { body, var, bounds } => match (var, bounds) {
            (Some(name), Some((lower, upper))) => {
                write!(f, "integral({body}, {name}, {lower}, {upper})")
            }
            (None, Some((lower, upper))) => write!(f, "integral({body}, {lower}, {upper})"),
            (Some(name), None) => write!(f, "integral({body}, {name})"),
            (None, None) => write!(f, "integral({body})"),
        },
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => match var {
            Some(name) => write!(f, "evalbar({body}, {name}, {lower}, {upper})"),
            None => write!(f, "evalbar({body}, {lower}, {upper})"),
        },
        _ => write_m4(expr, f),
    }
}

fn write_m4(expr: &Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => write!(f, "sum({body}, {var}, {lower}, {upper})"),
        Expr::Matrix(rows) => {
            f.write_str("matrix(")?;
            for (index, row) in rows.iter().enumerate() {
                if index > 0 {
                    f.write_str(",")?;
                }
                f.write_str("[")?;
                write_sequence(f, row, ",")?;
                f.write_str("]")?;
            }
            f.write_str(")")
        }
        Expr::Det(inner) => write!(f, "det({inner})"),
        Expr::FuncCall { name, order, args } => {
            write!(f, "{name}^{order}(")?;
            write_sequence(f, args, ",")?;
            f.write_str(")")
        }
        _ => Ok(()),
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
    }
}

fn write_pow(f: &mut fmt::Formatter<'_>, base: &Expr, exponent: &Expr) -> fmt::Result {
    if needs_pow_base_parens(base) {
        write!(f, "({base})")?;
    } else {
        write!(f, "{base}")?;
    }
    f.write_str("^")?;
    if needs_pow_exp_parens(exponent) {
        write!(f, "({exponent})")
    } else {
        write!(f, "{exponent}")
    }
}

fn write_mul(f: &mut fmt::Formatter<'_>, items: &[Expr]) -> fmt::Result {
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            f.write_str("*")?;
        }
        if matches!(item, Expr::Add(_) | Expr::Rel(..)) {
            write!(f, "({item})")?;
        } else {
            write!(f, "{item}")?;
        }
    }
    Ok(())
}

fn needs_pow_base_parens(expr: &Expr) -> bool {
    match expr {
        Expr::Add(_) | Expr::Mul(_) | Expr::Pow(_, _) | Expr::Rel(..) => true,
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative() || !value.is_integer(),
        _ => false,
    }
}

fn needs_pow_exp_parens(expr: &Expr) -> bool {
    match expr {
        Expr::Add(_) | Expr::Mul(_) | Expr::Pow(_, _) | Expr::Rel(..) => true,
        Expr::Rat(value) => !value.is_integer(),
        _ => false,
    }
}

fn write_sequence(f: &mut fmt::Formatter<'_>, items: &[Expr], separator: &str) -> fmt::Result {
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            f.write_str(separator)?;
        }
        write!(f, "{item}")?;
    }
    Ok(())
}
