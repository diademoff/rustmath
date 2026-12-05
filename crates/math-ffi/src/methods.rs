//! Method-id string catalog shared by the FFI facade.

use math_core::MethodId;

#[rustfmt::skip]
const METHODS: &[(&str, MethodId)] = &[
    ("arithmetic_standard", MethodId::ArithmeticStandard), ("linear_standard", MethodId::LinearStandard),
    ("quadratic_formula", MethodId::QuadraticFormula), ("quadratic_factoring", MethodId::QuadraticFactoring),
    ("poly_standard", MethodId::PolyStandard), ("poly_factoring", MethodId::PolyFactoring),
    ("rational_standard", MethodId::RationalStandard), ("powers_logs_standard", MethodId::PowersLogsStandard),
    ("higher_poly_rational_roots", MethodId::HigherPolyRationalRoots),
    ("rational_eq_standard", MethodId::RationalEqStandard),
    ("radical_eq_isolate_square", MethodId::RadicalEqIsolateSquare),
    ("exponential_eq_standard", MethodId::ExponentialEqStandard),
    ("logarithmic_eq_standard", MethodId::LogarithmicEqStandard), ("absolute_eq_split", MethodId::AbsoluteEqSplit),
    ("parametric_standard", MethodId::ParametricStandard), ("inequality_linear", MethodId::InequalityLinear),
    ("inequality_sign_chart", MethodId::InequalitySignChart), ("inequality_abs_split", MethodId::InequalityAbsSplit),
    ("inequality_transcendental", MethodId::InequalityTranscendental),
    ("inequality_parametric", MethodId::InequalityParametric), ("system_gaussian", MethodId::SystemGaussian),
    ("system_substitution", MethodId::SystemSubstitution), ("system_elimination", MethodId::SystemElimination),
    ("system_cramer", MethodId::SystemCramer), ("system_matrix_inverse", MethodId::SystemMatrixInverse),
    ("system_parametric", MethodId::SystemParametric),
    ("trig_standard", MethodId::TrigStandard), ("deriv_standard", MethodId::DerivStandard),
    ("deriv_higher_order", MethodId::DerivHigherOrder), ("limit_direct", MethodId::LimitDirect),
    ("limit_algebraic", MethodId::LimitAlgebraic), ("limit_lhopital", MethodId::LimitLHopital),
    ("limit_taylor", MethodId::LimitTaylor), ("integral_table", MethodId::IntegralTable),
    ("integral_substitution", MethodId::IntegralSubstitution), ("integral_by_parts", MethodId::IntegralByParts),
    ("integral_partial_fractions", MethodId::IntegralPartialFractions),
    ("integral_definite", MethodId::IntegralDefinite), ("integral_improper", MethodId::IntegralImproper),
    ("area_split_zeros", MethodId::AreaSplitZeros),
];

pub(crate) fn method_from_str(name: &str) -> Option<MethodId> {
    METHODS
        .iter()
        .find(|(key, _)| *key == name)
        .map(|(_, method)| *method)
}

pub(crate) fn method_name(method: MethodId) -> &'static str {
    METHODS
        .iter()
        .find(|(_, candidate)| *candidate == method)
        .map_or("unknown", |(name, _)| *name)
}
