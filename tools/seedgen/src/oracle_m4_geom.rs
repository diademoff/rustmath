//! Independent M4 geometric/analytic planted-truth checkers: conics, functions, ODEs.
//!
//! Every expectation below is derived from integer generator parameters with
//! plain `f64` arithmetic over the public AST only, sharing no code with the engine.

use math_core::ast::{Answer, ConicKind, Expr, OdeForm, Parity, RelOp};

use crate::oracle_check::{MismatchCode, OracleMismatch, mismatch};
use crate::oracle_eval::approx_eq;
use crate::oracle_m4::{check_scalar_list, shape};
use crate::oracle_truth::{VALUE_TOL, eval_in, expect_close};

/// Relative tolerance for ODE residual probes.
const RESIDUAL_TOL: f64 = 1e-6;

/// Checks a planted conic kind and center against a `Conic` answer.
pub(crate) fn check_conic_expect(
    kind: ConicKind,
    center: Option<(f64, f64)>,
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let Answer::Conic(conic) = answer else {
        return Err(shape("conic", answer));
    };
    if conic.kind != kind {
        return Err(mismatch(
            MismatchCode::Value,
            format!("conic kind {:?} vs {kind:?}", conic.kind),
        ));
    }
    if let Some((want_x, want_y)) = center {
        match &conic.center {
            Some((got_x, got_y)) => {
                expect_close(
                    eval_in(got_x, &[], "center x")?,
                    want_x,
                    VALUE_TOL,
                    "center",
                )?;
                expect_close(
                    eval_in(got_y, &[], "center y")?,
                    want_y,
                    VALUE_TOL,
                    "center",
                )?;
            }
            None => return Err(mismatch(MismatchCode::Value, "missing center".to_owned())),
        }
    }
    Ok(())
}

/// Checks planted function properties against a `FunctionAnalysis` answer.
pub(crate) fn check_func_expect(
    parity: Parity,
    x_intercepts: &[f64],
    y_intercept: Option<f64>,
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let Answer::FunctionAnalysis(analysis) = answer else {
        return Err(shape("function analysis", answer));
    };
    if analysis.parity != parity {
        return Err(mismatch(
            MismatchCode::Value,
            format!("parity {:?} vs {parity:?}", analysis.parity),
        ));
    }
    if analysis.x_intercepts.len() != x_intercepts.len() {
        return Err(mismatch(
            MismatchCode::Value,
            format!(
                "got {} intercepts, want {}",
                analysis.x_intercepts.len(),
                x_intercepts.len()
            ),
        ));
    }
    let mut got = Vec::with_capacity(analysis.x_intercepts.len());
    for intercept in &analysis.x_intercepts {
        got.push(eval_in(intercept, &[], "intercept")?);
    }
    got.sort_by(f64::total_cmp);
    for (value, want) in got.iter().zip(x_intercepts) {
        expect_close(*value, *want, VALUE_TOL, "intercept")?;
    }
    if let Some(want) = y_intercept {
        match &analysis.y_intercept {
            Some(expr) => expect_close(
                eval_in(expr, &[], "y intercept")?,
                want,
                VALUE_TOL,
                "y intercept",
            )?,
            None => {
                return Err(mismatch(
                    MismatchCode::Value,
                    "missing y intercept".to_owned(),
                ));
            }
        }
    }
    Ok(())
}

/// Checks a planted ODE form, probes, and singular/excluded values against an `Ode` answer.
pub(crate) fn check_ode_expect(
    form: OdeForm,
    probes: &[(f64, f64)],
    singular: &[f64],
    excluded: &[f64],
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let Answer::Ode(ode) = answer else {
        return Err(shape("ode", answer));
    };
    if ode.form != form {
        return Err(mismatch(
            MismatchCode::Value,
            format!("ode form {:?} vs {form:?}", ode.form),
        ));
    }
    if form == OdeForm::Particular && !ode.constants.is_empty() {
        return Err(mismatch(
            MismatchCode::Value,
            format!("particular keeps {} constants", ode.constants.len()),
        ));
    }
    check_scalar_list(&ode.singular_solutions, singular, "singular")?;
    check_scalar_list(&ode.excluded_values, excluded, "excluded")?;
    let Expr::Rel(op, left, right) = &ode.relation else {
        return Err(mismatch(
            MismatchCode::TruthShape,
            "ode relation is not a relation".to_owned(),
        ));
    };
    if *op != RelOp::Eq {
        return Err(mismatch(
            MismatchCode::TruthShape,
            format!("ode relation is not an equation: {op:?}"),
        ));
    }
    let (indep, dep) = (ode.independent_var.as_str(), ode.dependent_var.as_str());
    for &(px, py) in probes {
        let env = [(indep, px), (dep, py)];
        let (lhs, rhs) = (
            eval_in(left, &env, "ode lhs")?,
            eval_in(right, &env, "ode rhs")?,
        );
        if !approx_eq(lhs, rhs, RESIDUAL_TOL) {
            return Err(mismatch(
                MismatchCode::Residual,
                format!("ode residual at ({px}, {py}): {lhs} vs {rhs}"),
            ));
        }
    }
    Ok(())
}
