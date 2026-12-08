//! Canonical snake_case names and exhaustive catalog for [`MethodId`].

use super::MethodId;

macro_rules! define_method_names {
    ($($variant:ident => $name:literal),+ $(,)?) => {
        impl MethodId {
            /// Exhaustive list of all defined solving methods in canonical order.
            pub const ALL: &'static [Self] = &[$(Self::$variant),+];

            /// Returns the canonical snake_case identifier for this method.
            #[must_use]
            pub const fn as_str(&self) -> &'static str {
                match *self {
                    $(Self::$variant => $name,)+
                }
            }

            /// Looks up a method by its canonical snake_case identifier.
            #[must_use]
            pub fn from_str_name(name: &str) -> Option<Self> {
                match name {
                    $($name => Some(Self::$variant),)+
                    _ => None,
                }
            }
        }
    };
}

impl MethodId {
    /// True for the M3 integration and area methods.
    #[must_use]
    pub const fn is_integral(self) -> bool {
        matches!(
            self,
            Self::IntegralTable
                | Self::IntegralSubstitution
                | Self::IntegralByParts
                | Self::IntegralPartialFractions
                | Self::IntegralDefinite
                | Self::IntegralImproper
                | Self::AreaSplitZeros
        )
    }
}

define_method_names!(
    ArithmeticStandard => "arithmetic_standard",
    LinearStandard => "linear_standard",
    QuadraticFormula => "quadratic_formula",
    QuadraticFactoring => "quadratic_factoring",
    QuadraticVieta => "quadratic_vieta",
    QuadraticCompletingSquare => "quadratic_completing_square",
    PolyStandard => "poly_standard",
    PolyFactoring => "poly_factoring",
    RationalStandard => "rational_standard",
    PowersLogsStandard => "powers_logs_standard",
    HigherPolyRationalRoots => "higher_poly_rational_roots",
    RationalEqStandard => "rational_eq_standard",
    RadicalEqIsolateSquare => "radical_eq_isolate_square",
    ExponentialEqStandard => "exponential_eq_standard",
    LogarithmicEqStandard => "logarithmic_eq_standard",
    AbsoluteEqSplit => "absolute_eq_split",
    ParametricStandard => "parametric_standard",
    InequalityLinear => "inequality_linear",
    InequalitySignChart => "inequality_sign_chart",
    InequalityAbsSplit => "inequality_abs_split",
    InequalityTranscendental => "inequality_transcendental",
    InequalityParametric => "inequality_parametric",
    InequalitySystem => "inequality_system",
    SystemGaussian => "system_gaussian",
    SystemSubstitution => "system_substitution",
    SystemElimination => "system_elimination",
    SystemCramer => "system_cramer",
    SystemMatrixInverse => "system_matrix_inverse",
    SystemParametric => "system_parametric",
    SystemNonlinear => "system_nonlinear",
    TrigStandard => "trig_standard",
    TrigEquation => "trig_equation",
    TrigInequality => "trig_inequality",
    DerivStandard => "deriv_standard",
    DerivImplicit => "deriv_implicit",
    DerivHigherOrder => "deriv_higher_order",
    LimitDirect => "limit_direct",
    LimitAlgebraic => "limit_algebraic",
    LimitLHopital => "limit_lhopital",
    LimitTaylor => "limit_taylor",
    IntegralTable => "integral_table",
    IntegralSubstitution => "integral_substitution",
    IntegralByParts => "integral_by_parts",
    IntegralPartialFractions => "integral_partial_fractions",
    IntegralDefinite => "integral_definite",
    IntegralImproper => "integral_improper",
    AreaSplitZeros => "area_split_zeros",
    TaylorExpand => "taylor_expand",
    ComplexArith => "complex_arith",
    ComplexPolar => "complex_polar",
    ComplexPolyRoots => "complex_poly_roots",
    CombinatoricsEval => "combinatorics_eval",
    BinomialExpansion => "binomial_expansion",
    MatrixArith => "matrix_arith",
    MatrixDet => "matrix_det",
    MatrixInverse => "matrix_inverse",
    MatrixRank => "matrix_rank",
    MatrixEigen => "matrix_eigen",
    VectorOps => "vector_ops",
    MatrixLu => "matrix_lu",
    MatrixQr => "matrix_qr",
    MatrixSubspace => "matrix_subspace",
    SumFinite => "sum_finite",
    SeriesConvergence => "series_convergence",
    SeriesRadius => "series_radius",
    ConicClassify => "conic_classify",
    FunctionAnalyze => "function_analyze",
    OdeFirstOrder => "ode_first_order",
    OdeSecondOrder => "ode_second_order",
    OdeSystem => "ode_system",
    LaplaceTransform => "laplace_transform",
    InverseLaplace => "inverse_laplace",
);

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::MethodId;

    #[test]
    fn method_names_round_trip_and_are_unique() {
        assert_eq!(MethodId::ALL.len(), 72);
        let mut seen_ids = BTreeSet::new();
        let mut seen_names = BTreeSet::new();
        for &method in MethodId::ALL {
            let name = method.as_str();
            assert!(!name.is_empty());
            assert!(
                name.bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_'),
                "non-snake_case method name: {name}"
            );
            assert!(seen_ids.insert(method), "duplicate MethodId: {method:?}");
            assert!(seen_names.insert(name), "duplicate method name: {name}");
            assert_eq!(MethodId::from_str_name(name), Some(method));
        }
    }

    #[test]
    fn from_str_name_rejects_unknown_and_non_canonical_inputs() {
        for bad in ["", "unknown", "ArithmeticStandard", "arithmetic_standard "] {
            assert_eq!(MethodId::from_str_name(bad), None);
        }
    }
}
