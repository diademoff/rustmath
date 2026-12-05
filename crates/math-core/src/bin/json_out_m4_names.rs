//! Snake-case names shared by the M4 JSON renderers.

use math_core::ast::{ConvergenceVerdict, MatrixCheckKind, SeriesCheckKind, SeriesTestKind};

pub(crate) fn verdict_name(verdict: ConvergenceVerdict) -> &'static str {
    match verdict {
        ConvergenceVerdict::ConvergesAbsolutely => "converges_absolutely",
        ConvergenceVerdict::ConvergesConditionally => "converges_conditionally",
        ConvergenceVerdict::Diverges => "diverges",
        _ => "unknown",
    }
}

pub(crate) fn matrix_check_name(kind: MatrixCheckKind) -> &'static str {
    match kind {
        MatrixCheckKind::Arithmetic => "arithmetic",
        MatrixCheckKind::Determinant => "determinant",
        MatrixCheckKind::Inverse => "inverse",
        MatrixCheckKind::Rank => "rank",
        MatrixCheckKind::Eigen => "eigen",
        MatrixCheckKind::VectorDot => "vector_dot",
        MatrixCheckKind::VectorCross => "vector_cross",
        MatrixCheckKind::VectorNorm => "vector_norm",
        _ => "unknown",
    }
}

pub(crate) fn series_check_name(kind: SeriesCheckKind) -> &'static str {
    match kind {
        SeriesCheckKind::FiniteDirect => "finite_direct",
        SeriesCheckKind::Telescoping => "telescoping",
        SeriesCheckKind::GeometricSum => "geometric_sum",
        SeriesCheckKind::ConvergenceTest => "convergence_test",
        SeriesCheckKind::PowerRadiusAndInterval => "power_radius_and_interval",
        _ => "unknown",
    }
}

pub(crate) fn series_test_name(test: SeriesTestKind) -> &'static str {
    match test {
        SeriesTestKind::DirectFinite => "direct_finite",
        SeriesTestKind::Telescoping => "telescoping",
        SeriesTestKind::Geometric => "geometric",
        SeriesTestKind::PSeries => "p_series",
        SeriesTestKind::NthTermDivergence => "nth_term_divergence",
        SeriesTestKind::RatioTest => "ratio_test",
        SeriesTestKind::RootTest => "root_test",
        SeriesTestKind::AlternatingLeibniz => "alternating_leibniz",
        SeriesTestKind::LimitComparison => "limit_comparison",
        _ => "unknown",
    }
}
