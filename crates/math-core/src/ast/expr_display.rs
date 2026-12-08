//! Precedence-aware human-readable formatting for [`Expr`].

use core::fmt;

use super::{Expr, FuncKind, MathConst};

mod calc;
mod factors;
mod m4;
mod prec;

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
            Self::Pow(base, exponent) => prec::write_pow(f, base, exponent),
            Self::Mul(items) => prec::write_mul(f, items),
            Self::Add(items) => prec::write_add(f, items),
            Self::Func(kind, args) => {
                if *kind == FuncKind::Mixed
                    && let [whole, num, den] = args.as_slice()
                {
                    write!(f, "{whole} {num}/{den}")
                } else {
                    write!(f, "{}(", func_name(*kind))?;
                    prec::write_sequence(f, args, ",")?;
                    f.write_str(")")
                }
            }
            Self::Rel(op, left, right) => write!(f, "{left} {} {right}", op.as_str()),
            Self::System(items) => {
                f.write_str("system(")?;
                prec::write_sequence(f, items, ", ")?;
                f.write_str(")")
            }
            Self::Deriv { .. }
            | Self::Limit { .. }
            | Self::Integral { .. }
            | Self::EvalBar { .. }
            | Self::Sum { .. }
            | Self::Matrix(_)
            | Self::Det(_)
            | Self::FuncCall { .. } => calc::write_calculus(self, f),
            Self::Opaque(node) => write!(f, "{node}"),
        }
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
        FuncKind::Mixed => "mfrac",
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::super::{Expr, FuncKind};

    #[test]
    fn subtraction_is_canonical() {
        let expr = Expr::add(vec![Expr::sym("x"), Expr::int(-3)]);
        assert_eq!(expr.to_string(), "x - 3");
        assert!(!expr.to_string().contains("+ -"));
    }

    #[test]
    fn product_juxtaposition() {
        let expr = Expr::mul(vec![
            Expr::add(vec![Expr::sym("x"), Expr::int(-3)]),
            Expr::add(vec![Expr::sym("x"), Expr::int(-2)]),
        ]);
        assert_eq!(expr.to_string(), "(x - 3)(x - 2)");
    }

    #[test]
    fn numeric_coefficient_juxtaposes() {
        let expr = Expr::mul(vec![
            Expr::int(3),
            Expr::add(vec![Expr::sym("x"), Expr::int(1)]),
        ]);
        assert_eq!(expr.to_string(), "3(x + 1)");
    }

    #[test]
    fn reciprocal_and_radical() {
        let reciprocal = Expr::pow(Expr::add(vec![Expr::sym("x"), Expr::int(1)]), Expr::int(-1));
        assert_eq!(reciprocal.to_string(), "1/(x + 1)");
        let radical = Expr::func(
            FuncKind::Sqrt,
            vec![Expr::add(vec![Expr::sym("x"), Expr::int(1)])],
        );
        assert_eq!(radical.to_string(), "sqrt(x + 1)");
    }
}
