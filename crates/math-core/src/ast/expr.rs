//! Canonical symbolic IR.

use super::{CoreNode, SymbolId};
use crate::num::{Int, Rat};

/// Maximum node count accepted for one expression.
pub const MAX_EXPR_NODES: usize = 4_096;

/// Closed mathematical constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MathConst {
    /// Pi.
    Pi,
    /// Euler's number.
    E,
    /// Imaginary unit.
    I,
    /// Positive infinity (M3).
    Infinity,
}

/// Functions kept typed in the IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum FuncKind {
    /// Square root.
    Sqrt,
    /// Absolute value.
    Abs,
    /// Root with explicit degree and radicand.
    Root,
    /// Natural logarithm.
    Ln,
    /// Base-10 logarithm.
    Log10,
    /// Logarithm with explicit base.
    Log,
    // M3 trigonometry.
    Sin,
    Cos,
    Tan,
    Cot,
    Sec,
    Csc,
    Asin,
    Acos,
    Atan,
    Acot,
    Asec,
    Acsc,
    // M3 hyperbolic functions.
    Sinh,
    Cosh,
    Tanh,
    Coth,
    Sech,
    Csch,
    Asinh,
    Acosh,
    Atanh,
    Acoth,
    Asech,
    Acsch,
    /// Sign function.
    Sign,
    // M4 combinatorics and complex functions.
    /// Factorial.
    Factorial,
    /// Binomial coefficient `(n choose k)`.
    Choose,
    /// Partial permutation `P(n, k)`.
    Perm,
    /// Real part.
    Re,
    /// Imaginary part.
    Im,
    /// Complex conjugate.
    Conj,
    /// Principal argument.
    Arg,
    /// Mixed fraction `whole + num/den` with three arguments.
    Mixed,
    /// Percentage `p%`, equal to `p / 100`.
    Percent,
    /// Greatest common divisor of two integers.
    Gcd,
    /// Least common multiple of two integers.
    Lcm,
    /// Euclidean remainder `a mod b`.
    Mod,
    /// Prime factorization of a positive integer.
    PrimeFactor,
    /// Explicit polynomial long division of two univariate polynomials.
    PolyDiv,
    /// Gradient of a multivariable expression.
    Grad,
    /// Standalone Taylor/Maclaurin expansion request.
    Taylor,
    /// Direct Laplace transform `laplace(f, t, s)`.
    Laplace,
    /// Inverse Laplace transform `ilaplace(F, s, t)`.
    InvLaplace,
    /// LU decomposition of a matrix.
    Lu,
    /// Gram-Schmidt/QR decomposition of a matrix.
    Qr,
    /// Nullspace basis of a matrix.
    Nullspace,
    /// Column-space basis of a matrix.
    Colspace,
}

/// Direction of a limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum LimitDir {
    /// Two-sided limit.
    Both,
    /// Left-sided limit.
    Left,
    /// Right-sided limit.
    Right,
}

/// Comparison operators kept typed in the IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum RelOp {
    /// `=`.
    Eq,
    /// `!=`.
    Neq,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

impl RelOp {
    /// Returns the protocol symbol of the operator.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "=",
            Self::Neq => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

/// Canonical algebraic IR for M1, M2 and M3.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Expr {
    /// Exact integer.
    Int(Int),
    /// Exact non-integer rational.
    Rat(Rat),
    /// Mathematical constant.
    Const(MathConst),
    /// Free variable.
    Symbol(SymbolId),
    /// Power `base ^ exponent`.
    Pow(Box<Expr>, Box<Expr>),
    /// Product.
    Mul(Vec<Expr>),
    /// Sum.
    Add(Vec<Expr>),
    /// Typed function application.
    Func(FuncKind, Vec<Expr>),
    /// Relation between two expressions.
    Rel(RelOp, Box<Expr>, Box<Expr>),
    /// Ordered list of equations.
    System(Vec<Expr>),
    /// Derivative of `body` with respect to `var`.
    Deriv {
        /// Differentiated expression.
        body: Box<Expr>,
        /// Differentiation variable, when explicit.
        var: Option<SymbolId>,
        /// Derivative order.
        order: u8,
    },
    /// Limit of `body` as `var` approaches `point`.
    Limit {
        /// Limited expression.
        body: Box<Expr>,
        /// Approach variable, when explicit.
        var: Option<SymbolId>,
        /// Approach point.
        point: Box<Expr>,
        /// Limit direction.
        dir: LimitDir,
    },
    /// Indefinite or definite integral of `body`.
    Integral {
        /// Integrand.
        body: Box<Expr>,
        /// Integration variable, when explicit.
        var: Option<SymbolId>,
        /// Lower and upper bounds for a definite integral.
        bounds: Option<(Box<Expr>, Box<Expr>)>,
    },
    /// Evaluation bar `F(x)|_lower^upper`.
    EvalBar {
        /// Evaluated expression.
        body: Box<Expr>,
        /// Evaluation variable, when explicit.
        var: Option<SymbolId>,
        /// Lower evaluation point.
        lower: Box<Expr>,
        /// Upper evaluation point.
        upper: Box<Expr>,
    },
    /// Definite sum `sum(body, var, lower, upper)`.
    Sum {
        /// Summand.
        body: Box<Expr>,
        /// Summation variable.
        var: SymbolId,
        /// Lower bound.
        lower: Box<Expr>,
        /// Upper bound.
        upper: Box<Expr>,
    },
    /// Rectangular matrix with exact cells.
    Matrix(Vec<Vec<Expr>>),
    /// Determinant of a square matrix expression.
    Det(Box<Expr>),
    /// Unknown-function evaluation such as `y(a)` or `y'(a)`.
    FuncCall {
        /// Function name.
        name: SymbolId,
        /// Derivative order (`0` for `y(a)`).
        order: u8,
        /// Evaluated arguments.
        args: Vec<Expr>,
    },
    /// Unconverted presentation subtree, preserved byte-identically.
    Opaque(CoreNode),
}

impl Expr {
    /// Builds an integer literal.
    #[must_use]
    pub fn int(value: i64) -> Self {
        Self::Int(Int::from_i64(value))
    }

    /// Builds a reduced rational, or a visible division when the denominator is zero.
    #[must_use]
    pub fn rat(num: i64, den: i64) -> Self {
        match Rat::new(Int::from_i64(num), Int::from_i64(den)) {
            Ok(value) if value.is_integer() => Self::Int(value.numer()),
            Ok(value) => Self::Rat(value),
            // shortcut: zero denominators are not representable as `Rat`; keep the division visible.
            Err(_) => Self::Mul(vec![
                Self::int(num),
                Self::pow(Self::int(den), Self::int(-1)),
            ]),
        }
    }

    /// Builds a mathematical constant.
    #[must_use]
    pub fn constant(value: MathConst) -> Self {
        Self::Const(value)
    }

    /// Builds a free variable.
    #[must_use]
    pub fn sym(name: &str) -> Self {
        Self::Symbol(SymbolId::new(name))
    }

    /// Builds a sum.
    #[must_use]
    pub fn add(terms: Vec<Self>) -> Self {
        Self::Add(terms)
    }

    /// Builds a product.
    #[must_use]
    pub fn mul(factors: Vec<Self>) -> Self {
        Self::Mul(factors)
    }

    /// Builds a power.
    #[must_use]
    pub fn pow(base: Self, exponent: Self) -> Self {
        Self::Pow(Box::new(base), Box::new(exponent))
    }

    /// Builds a typed function application.
    #[must_use]
    pub fn func(kind: FuncKind, args: Vec<Self>) -> Self {
        Self::Func(kind, args)
    }

    /// Builds an explicit root `degree` of `radicand`.
    #[must_use]
    pub fn root(degree: Self, radicand: Self) -> Self {
        Self::func(FuncKind::Root, vec![degree, radicand])
    }

    /// Builds a mixed fraction `whole + num/den`.
    ///
    /// The sign of a negative mixed number lives outside, as
    /// `-1 * mixed(|whole|, num, den)`.
    #[must_use]
    pub fn mixed(whole: Self, num: Self, den: Self) -> Self {
        Self::func(FuncKind::Mixed, vec![whole, num, den])
    }

    /// Expands a mixed fraction into the exact sum `whole + num/den`.
    #[must_use]
    pub fn mixed_to_sum(args: &[Self]) -> Option<Self> {
        let [whole, num, den] = args else {
            return None;
        };
        Some(Self::add(vec![
            whole.clone(),
            Self::mul(vec![num.clone(), Self::pow(den.clone(), Self::int(-1))]),
        ]))
    }

    /// Builds the natural logarithm.
    #[must_use]
    pub fn ln(arg: Self) -> Self {
        Self::func(FuncKind::Ln, vec![arg])
    }

    /// Builds the base-10 logarithm.
    #[must_use]
    pub fn log10(arg: Self) -> Self {
        Self::func(FuncKind::Log10, vec![arg])
    }

    /// Builds `log(arg, base)` with the argument first.
    #[must_use]
    pub fn log(arg: Self, base: Self) -> Self {
        Self::func(FuncKind::Log, vec![arg, base])
    }

    /// Builds a relation.
    #[must_use]
    pub fn rel(op: RelOp, left: Self, right: Self) -> Self {
        Self::Rel(op, Box::new(left), Box::new(right))
    }

    /// Builds an equation system.
    #[must_use]
    pub fn system(equations: Vec<Self>) -> Self {
        Self::System(equations)
    }

    /// Builds a definite sum.
    #[must_use]
    pub fn sum(body: Self, var: SymbolId, lower: Self, upper: Self) -> Self {
        Self::Sum {
            body: Box::new(body),
            var,
            lower: Box::new(lower),
            upper: Box::new(upper),
        }
    }

    /// Builds a rectangular matrix.
    #[must_use]
    pub fn matrix(rows: Vec<Vec<Self>>) -> Self {
        Self::Matrix(rows)
    }

    /// Builds a determinant.
    #[must_use]
    pub fn det(inner: Self) -> Self {
        Self::Det(Box::new(inner))
    }

    /// Builds an unknown-function evaluation.
    #[must_use]
    pub fn func_call(name: SymbolId, order: u8, args: Vec<Self>) -> Self {
        Self::FuncCall { name, order, args }
    }

    /// Wraps a presentation subtree.
    #[must_use]
    pub fn opaque(node: CoreNode) -> Self {
        Self::Opaque(node)
    }
}
