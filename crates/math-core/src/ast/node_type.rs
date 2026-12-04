//! Node kinds of the wire `CoreNode` AST.
//!
//! Canonical 143-node wire AST specification.
//! The declaration order is the client contract order and part of the pinned `Ord`.

/// Declares the closed 143-kind set together with its contract strings.
macro_rules! define_node_types {
    ($($variant:ident => $name:literal),+ $(,)?) => {
        /// Wire node kind, in pinned contract order.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[non_exhaustive]
        pub enum CoreNodeType {
            $($variant,)+
        }

        impl CoreNodeType {
            /// Returns the exact uppercase contract string.
            #[must_use]
            #[allow(clippy::too_many_lines)]
            pub fn as_str(&self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)+
                }
            }

            /// Parses an exact uppercase contract string.
            #[must_use]
            #[allow(clippy::too_many_lines)]
            pub fn from_contract_str(s: &str) -> Option<Self> {
                match s {
                    $($name => Some(Self::$variant),)+
                    _ => None,
                }
            }
        }

        /// Every node kind in pinned contract order.
        pub const ALL_NODE_TYPES: [CoreNodeType; 143] = [$(CoreNodeType::$variant,)+];
    };
}

define_node_types! {
    Constant => "CONSTANT",
    Variable => "VARIABLE",
    Fraction => "FRACTION",
    FractionMixed => "FRACTION_MIXED",
    Positive => "POSITIVE",
    Negative => "NEGATIVE",
    Add => "ADD",
    Subtract => "SUBTRACT",
    Divide => "DIVIDE",
    Multiply => "MULTIPLY",
    MultiplyImplicit => "MULTIPLY_IMPLICIT",
    Bracket => "BRACKET",
    Degree => "DEGREE",
    DegreeMinute => "DEGREE_MINUTE",
    DegreeMinuteSecond => "DEGREE_MINUTE_SECOND",
    Minute => "MINUTE",
    Second => "SECOND",
    DegreeSecond => "DEGREE_SECOND",
    MinuteSecond => "MINUTE_SECOND",
    Periodic => "PERIODIC",
    Radian => "RADIAN",
    Mean => "MEAN",
    Sin => "SIN",
    Cos => "COS",
    Tan => "TAN",
    Cot => "COT",
    Sec => "SEC",
    Csc => "CSC",
    Asin => "ASIN",
    Acos => "ACOS",
    Atan => "ATAN",
    Acot => "ACOT",
    Asec => "ASEC",
    Acsc => "ACSC",
    Sinh => "SINH",
    Cosh => "COSH",
    Tanh => "TANH",
    Coth => "COTH",
    Sech => "SECH",
    Csch => "CSCH",
    Asinh => "ASINH",
    Acosh => "ACOSH",
    Atanh => "ATANH",
    Acoth => "ACOTH",
    Asech => "ASECH",
    Acsch => "ACSCH",
    Equals => "EQUALS",
    LessThan => "LESS_THAN",
    LessThanEqual => "LESS_THAN_EQUAL",
    GreaterThan => "GREATER_THAN",
    GreaterThanEqual => "GREATER_THAN_EQUAL",
    System => "SYSTEM",
    Abs => "ABS",
    Root => "ROOT",
    Root2 => "ROOT2",
    Log => "LOG",
    Log10 => "LOG10",
    Ln => "LN",
    Power => "POWER",
    Exp => "EXP",
    Factorial => "FACTORIAL",
    Sign => "SIGN",
    Floor => "FLOOR",
    FunctionInverse => "FUNCTION_INVERSE",
    PiecewiseDefinition => "PIECEWISE_DEFINITION",
    ConditionalExpression => "CONDITIONAL_EXPRESSION",
    EvaluateExpression => "EVALUATE_EXPRESSION",
    Integral => "INTEGRAL",
    IntegralDefinite => "INTEGRAL_DEFINITE",
    IntegralRightDash => "INTEGRAL_RIGHT_DASH",
    Derivation => "DERIVATION",
    Derivation1 => "DERIVATION1",
    Prime => "PRIME",
    Derivation1Prime => "DERIVATION1_PRIME",
    Derivation2Prime => "DERIVATION2_PRIME",
    Differential => "DIFFERENTIAL",
    Determinant => "DETERMINANT",
    Determinant2 => "DETERMINANT2",
    Determinant3 => "DETERMINANT3",
    Determinant3Sarrus => "DETERMINANT3_SARRUS",
    Determinant4 => "DETERMINANT4",
    Determinant5 => "DETERMINANT5",
    Matrix => "MATRIX",
    MatrixSplitLast => "MATRIX_SPLIT_LAST",
    MatrixSplitCenter => "MATRIX_SPLIT_CENTER",
    MatrixRow => "MATRIX_ROW",
    Text => "TEXT",
    TextKey => "TEXT_KEY",
    AddSubtract => "ADD_SUBTRACT",
    AddSubtractSign => "ADD_SUBTRACT_SIGN",
    Set => "SET",
    SubsetOrEquals => "SUBSET_OR_EQUALS",
    ProperSubset => "PROPER_SUBSET",
    NotProperSubset => "NOT_PROPER_SUBSET",
    SupersetOrEquals => "SUPERSET_OR_EQUALS",
    ProperSuperset => "PROPER_SUPERSET",
    NotProperSuperset => "NOT_PROPER_SUPERSET",
    ElementOf => "ELEMENT_OF",
    ElementNotOf => "ELEMENT_NOT_OF",
    Union => "UNION",
    Intersection => "INTERSECTION",
    Difference => "DIFFERENCE",
    OpenOpenInterval => "OPEN_OPEN_INTERVAL",
    ClosedOpenInterval => "CLOSED_OPEN_INTERVAL",
    OpenClosedInterval => "OPEN_CLOSED_INTERVAL",
    ClosedClosedInterval => "CLOSED_CLOSED_INTERVAL",
    DerivationDiff => "DERIVATION_DIFF",
    Derivation1Diff => "DERIVATION1_DIFF",
    List => "LIST",
    Sequence => "SEQUENCE",
    VerticalList => "VERTICAL_LIST",
    NotEquals => "NOT_EQUALS",
    Order => "ORDER",
    ApproximateSign => "APPROXIMATE_SIGN",
    Approximate => "APPROXIMATE",
    AlternativeForm => "ALTERNATIVE_FORM",
    EqualsSign => "EQUALS_SIGN",
    Unknown => "UNKNOWN",
    Limit => "LIMIT",
    LimitLeft => "LIMIT_LEFT",
    LimitRight => "LIMIT_RIGHT",
    SigmaDefinite => "SIGMA_DEFINITE",
    ChooseLocalize => "CHOOSE_LOCALIZE",
    Choose => "CHOOSE",
    ChooseLeftSubscriptRightSubscript => "CHOOSE_LEFT_SUBSCRIPT_RIGHT_SUBSCRIPT",
    PartialPermutationLeftSubscriptRightSubscript => "PARTIAL_PERMUTATION_LEFT_SUBSCRIPT_RIGHT_SUBSCRIPT",
    Variation => "VARIATION",
    Function => "FUNCTION",
    VerticalAdd => "VERTICAL_ADD",
    VerticalMultiply => "VERTICAL_MULTIPLY",
    VerticalSubtract => "VERTICAL_SUBTRACT",
    UsLongdiv => "US_LONGDIV",
    RuLongdiv => "RU_LONGDIV",
    HorizontalMultiply => "HORIZONTAL_MULTIPLY",
    VerticalDivide => "VERTICAL_DIVIDE",
    Imaginary => "IMAGINARY",
    Real => "REAL",
    Conjugate => "CONJUGATE",
    LineSegment => "LINE_SEGMENT",
    LineSegmentLength => "LINE_SEGMENT_LENGTH",
    Percentage => "PERCENTAGE",
    Empty => "EMPTY",
    String => "STRING",
}
