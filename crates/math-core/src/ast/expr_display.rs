//! Precedence-aware human-readable formatting for [`Expr`].

use core::cmp::Ordering;
use core::fmt;

use super::{Expr, FuncKind, MathConst};

struct SumKey {
    bucket: u8,
    derivative: u8,
    degree: u32,
    negative: bool,
    const_class: u8,
    name: Option<String>,
}

/// Returns summands in the same textbook order used by the display AST.
fn ordered_terms(items: &[Expr]) -> Vec<Expr> {
    let mut flattened = Vec::with_capacity(items.len());
    flatten_add(items, &mut flattened);
    let mut keyed: Vec<(SumKey, Expr)> = flattened
        .into_iter()
        .map(|item| (sum_key(&item), item))
        .collect();
    keyed.sort_by(|(left_key, left), (right_key, right)| {
        sum_key_cmp(left_key, right_key).then_with(|| {
            if left_key.bucket == 1 && right_key.bucket == 1 {
                Ordering::Equal
            } else {
                left.cmp(right)
            }
        })
    });
    keyed.into_iter().map(|(_, item)| item).collect()
}

fn flatten_add(items: &[Expr], out: &mut Vec<Expr>) {
    for item in items {
        match item {
            Expr::Add(nested) => flatten_add(nested, out),
            _ => out.push(item.clone()),
        }
    }
}

fn sum_key(item: &Expr) -> SumKey {
    let bucket = if contains_imaginary(item) {
        2
    } else if !item.free_symbols().is_empty() {
        0
    } else {
        1
    };
    SumKey {
        bucket,
        derivative: derivative_order(item),
        degree: degree(item),
        negative: term_is_negative(item),
        const_class: if bucket == 1 { const_class(item) } else { 0 },
        name: item
            .free_symbols()
            .into_iter()
            .next()
            .map(|symbol| symbol.as_str().to_owned()),
    }
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}

fn sum_key_cmp(left: &SumKey, right: &SumKey) -> Ordering {
    left.bucket
        .cmp(&right.bucket)
        .then_with(|| right.derivative.cmp(&left.derivative))
        .then_with(|| right.degree.cmp(&left.degree))
        .then_with(|| left.negative.cmp(&right.negative))
        .then_with(|| left.const_class.cmp(&right.const_class))
        .then_with(|| left.name.cmp(&right.name))
}

fn const_class(term: &Expr) -> u8 {
    match term {
        Expr::Int(_) | Expr::Rat(_) => 0,
        Expr::Mul(items)
            if items
                .iter()
                .all(|item| matches!(item, Expr::Int(_) | Expr::Rat(_))) =>
        {
            let non_unit = items.iter().filter(|item| !is_signed_unit(item)).count();
            if non_unit <= 1 { 0 } else { 1 }
        }
        _ => 2,
    }
}

fn is_signed_unit(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.abs().is_one(),
        Expr::Rat(value) => value.abs().is_one(),
        _ => false,
    }
}

fn derivative_order(expr: &Expr) -> u8 {
    match expr {
        Expr::Deriv { order, .. } | Expr::FuncCall { order, .. } => *order,
        Expr::Mul(items) => items.iter().map(derivative_order).max().unwrap_or(0),
        _ => 0,
    }
}

fn degree(expr: &Expr) -> u32 {
    match expr {
        Expr::Symbol(_) => 1,
        Expr::Pow(base, exponent) => {
            let base_degree = degree(base);
            match exponent.as_ref() {
                Expr::Int(value) if value.is_positive() && base_degree > 0 => value
                    .to_i64()
                    .and_then(|power| u32::try_from(power).ok())
                    .map_or(base_degree, |power| base_degree.saturating_mul(power)),
                _ => base_degree,
            }
        }
        Expr::Mul(items) => items
            .iter()
            .fold(0u32, |total, item| total.saturating_add(degree(item))),
        _ => 0,
    }
}

fn term_is_negative(term: &Expr) -> bool {
    match term {
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative(),
        Expr::Mul(items) => items.iter().filter(|item| leading_negative(item)).count() % 2 == 1,
        _ => false,
    }
}

fn leading_negative(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_negative(),
        Expr::Rat(value) => value.is_negative(),
        _ => false,
    }
}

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
                } else if *kind == FuncKind::Percent
                    && let [percent] = args.as_slice()
                {
                    write!(f, "{percent}%")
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
        FuncKind::Dot => "dot",
        FuncKind::Cross => "cross",
        other => special_func_name(other),
    }
}

fn special_func_name(kind: FuncKind) -> &'static str {
    match kind {
        FuncKind::Erf => "erf",
        FuncKind::Si => "Si",
        FuncKind::Ci => "Ci",
        FuncKind::Ei => "Ei",
        FuncKind::Li => "li",
        FuncKind::FresnelS => "fresnels",
        FuncKind::FresnelC => "fresnelc",
        _ => "fn",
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
    fn textbook_add_order_puts_positive_terms_first() {
        let quadratic = Expr::add(vec![
            Expr::int(65),
            Expr::pow(Expr::sym("x"), Expr::int(2)),
            Expr::mul(vec![Expr::int(-18), Expr::sym("x")]),
        ]);
        assert_eq!(quadratic.to_string(), "x^2 - 18x + 65");
        let linear = Expr::add(vec![
            Expr::int(-1),
            Expr::mul(vec![Expr::int(2), Expr::sym("x")]),
        ]);
        assert_eq!(linear.to_string(), "2x - 1");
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
        let nested_recip = Expr::mul(vec![
            Expr::add(vec![Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::int(1)]),
            Expr::pow(Expr::pow(Expr::sym("x"), Expr::int(-1)), Expr::int(-1)),
        ]);
        assert_eq!(nested_recip.to_string(), "(x^2 + 1)/(1/x)");
    }
}
