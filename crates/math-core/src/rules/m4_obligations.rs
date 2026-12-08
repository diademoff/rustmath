//! Closed M4 obligation payload vocabularies, validation and AST mapping.
//!
//! The typed [`ObligationSpec`](super::schema::ObligationSpec) fields
//! (`check_polar`, `matrix_kind`, `series_kind`, `ode_form`) are validated
//! here so [`schema`](super::schema) and [`registry`](super::registry) stay
//! within the file-size caps.

use crate::ast::{
    DecompKind, MatrixCheckKind, MatrixStepKind, Obligation, OdeForm, SeriesCheckKind,
};

use super::RuleError;
use super::schema::{CompiledRule, ObligationKind, ObligationSpec, RuleSpec};

/// Resolves the validated `matrix_kind` name onto its certificate kind.
#[must_use]
pub(crate) fn matrix_check_kind(obligation: &ObligationSpec) -> Option<MatrixCheckKind> {
    Some(match obligation.matrix_kind.as_deref()? {
        "arithmetic" => MatrixCheckKind::Arithmetic,
        "determinant" => MatrixCheckKind::Determinant,
        "inverse" => MatrixCheckKind::Inverse,
        "rank" => MatrixCheckKind::Rank,
        "eigen" => MatrixCheckKind::Eigen,
        "vector_dot" => MatrixCheckKind::VectorDot,
        "vector_cross" => MatrixCheckKind::VectorCross,
        "vector_norm" => MatrixCheckKind::VectorNorm,
        _ => return None,
    })
}

/// Resolves the validated `matrix_kind` name onto a decomposition kind.
#[must_use]
pub(crate) fn decomp_kind(obligation: &ObligationSpec) -> Option<DecompKind> {
    Some(match obligation.matrix_kind.as_deref()? {
        "lu" => DecompKind::Lu,
        "qr" => DecompKind::Qr,
        "nullspace" => DecompKind::Nullspace,
        "colspace" => DecompKind::Colspace,
        _ => return None,
    })
}

/// Resolves the validated `series_kind` name onto its certificate kind.
#[must_use]
pub(crate) fn series_check_kind(obligation: &ObligationSpec) -> Option<SeriesCheckKind> {
    Some(match obligation.series_kind.as_deref()? {
        "finite_direct" => SeriesCheckKind::FiniteDirect,
        "telescoping" => SeriesCheckKind::Telescoping,
        "geometric_sum" => SeriesCheckKind::GeometricSum,
        "convergence_test" => SeriesCheckKind::ConvergenceTest,
        "power_radius_and_interval" => SeriesCheckKind::PowerRadiusAndInterval,
        _ => return None,
    })
}

/// Resolves the validated `ode_form` name onto its solution form.
#[must_use]
pub(crate) fn ode_form_kind(obligation: &ObligationSpec) -> Option<OdeForm> {
    Some(match obligation.ode_form.as_deref()? {
        "explicit" => OdeForm::Explicit,
        "implicit" => OdeForm::Implicit,
        "particular" => OdeForm::Particular,
        _ => return None,
    })
}

/// Maps an M4 rule's declared obligation template onto a concrete obligation.
pub(crate) fn m4_rule_obligation(rule: &CompiledRule) -> Option<Obligation> {
    let obligation = &rule.spec().obligation;
    Some(match obligation.kind {
        ObligationKind::ComplexIdentity => Obligation::ComplexIdentity {
            check_polar: obligation.check_polar.unwrap_or(false),
        },
        ObligationKind::CombinatoricsCheck => Obligation::CombinatoricsCheck,
        ObligationKind::MatrixCheck => Obligation::MatrixCheck {
            kind: matrix_check_kind(obligation).unwrap_or(MatrixCheckKind::Arithmetic),
        },
        ObligationKind::MatrixStep => Obligation::MatrixStep {
            kind: obligation.matrix_step.unwrap_or(MatrixStepKind::RowOp),
        },
        ObligationKind::MatrixDecompCheck => Obligation::MatrixDecompCheck {
            kind: decomp_kind(obligation).unwrap_or(DecompKind::Lu),
        },
        ObligationKind::SeriesCheck => Obligation::SeriesCheck {
            kind: series_check_kind(obligation).unwrap_or(SeriesCheckKind::FiniteDirect),
        },
        ObligationKind::ConicCheck => Obligation::ConicCheck,
        ObligationKind::FunctionAnalysisCheck => Obligation::FunctionAnalysisCheck,
        ObligationKind::OdeCheck => Obligation::OdeCheck {
            form: ode_form_kind(obligation).unwrap_or(OdeForm::Explicit),
        },
        ObligationKind::OdeSystemCheck => Obligation::OdeSystemCheck,
        ObligationKind::LaplaceCheck => Obligation::LaplaceCheck,
        _ => return None,
    })
}

/// Validates the M4 typed obligation payloads against their closed vocabularies.
///
/// # Errors
///
/// Returns [`RuleError::InvalidObligation`] for a missing, misplaced or
/// unknown typed field.
pub(crate) fn check_typed_obligation(spec: &RuleSpec) -> Result<(), RuleError> {
    let obligation = &spec.obligation;
    let err = |detail: &str| RuleError::InvalidObligation(format!("{detail} in {}", spec.id));
    match obligation.kind {
        ObligationKind::ComplexIdentity if obligation.check_polar.is_some() => {}
        ObligationKind::ComplexIdentity => {
            return Err(err("complex_identity requires check_polar"));
        }
        ObligationKind::MatrixCheck if matrix_check_kind(obligation).is_some() => {}
        ObligationKind::MatrixCheck => {
            return Err(err("matrix_check requires a known matrix_kind"));
        }
        ObligationKind::MatrixStep if obligation.matrix_step.is_some() => {}
        ObligationKind::MatrixStep => {
            return Err(err("matrix_step requires a known matrix_step"));
        }
        ObligationKind::MatrixDecompCheck if decomp_kind(obligation).is_some() => {}
        ObligationKind::MatrixDecompCheck => {
            return Err(err("matrix_decomp_check requires a known matrix_kind"));
        }
        ObligationKind::SeriesCheck if series_check_kind(obligation).is_some() => {}
        ObligationKind::SeriesCheck => {
            return Err(err("series_check requires a known series_kind"));
        }
        ObligationKind::OdeCheck if ode_form_kind(obligation).is_some() => {}
        ObligationKind::OdeCheck => return Err(err("ode_check requires a known ode_form")),
        _ if obligation.check_polar.is_some()
            || obligation.matrix_kind.is_some()
            || obligation.matrix_step.is_some()
            || obligation.series_kind.is_some()
            || obligation.ode_form.is_some() =>
        {
            return Err(err("typed obligation fields need an M4 obligation kind"));
        }
        _ => {}
    }
    Ok(())
}
