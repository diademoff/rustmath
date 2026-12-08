//! Planted-truth value checkers: exact values, roots, probes, finite differences, parameters.

use math_core::ast::{Answer, ConditionalBranch, Expr, RelOp};

use crate::oracle_check::{MismatchCode, OracleMismatch, mismatch, outcome_matches};
use crate::oracle_eval::{EvalError, approx_eq, eval};
use crate::oracle_m4::{
    check_complex_roots, check_complex_value, check_eigen_values, check_matrix_values,
    check_series_expect,
};
use crate::oracle_m4_geom::{check_conic_expect, check_func_expect, check_ode_expect};
use crate::oracle_sets::{
    check_inequality, check_roots, check_system_values, check_underdetermined,
};
use crate::truth::{ParamCase, PlantedTruth};

/// Value tolerance for exact answers.
pub(crate) const VALUE_TOL: f64 = 1e-6;
const FD_TOL: f64 = 1e-4;
const FD_STEP: f64 = 1e-5;
const FD_MAX_ABS: f64 = 1e6;
const FD_MIN_VALID: usize = 6;
const GUARD_ZERO: f64 = 1e-9;

/// Converts an evaluation failure into an oracle mismatch.
pub(crate) fn eval_err(what: &str, err: &EvalError) -> OracleMismatch {
    mismatch(MismatchCode::Eval, format!("{what}: {err:?}"))
}

/// Evaluates `expr` under `env`, mapping failures to [`MismatchCode::Eval`].
pub(crate) fn eval_in(expr: &Expr, env: &[(&str, f64)], what: &str) -> Result<f64, OracleMismatch> {
    eval(expr, env).map_err(|err| eval_err(what, &err))
}

fn shape(truth: &str, answer: &Answer) -> OracleMismatch {
    mismatch(MismatchCode::TruthShape, format!("{truth} vs {answer:?}"))
}

/// Checks `answer` against `truth` with `env` holding parameter bindings.
///
/// # Errors
///
/// Returns the first disagreement.
pub(crate) fn check_truth(
    truth: &PlantedTruth,
    answer: &Answer,
    var: Option<&'static str>,
    env: &[(&str, f64)],
) -> Result<(), OracleMismatch> {
    match (truth, answer) {
        (PlantedTruth::StructuralOnly | PlantedTruth::PeriodicOnly, _) => Ok(()),
        (PlantedTruth::ExactValue(want), Answer::Expr(expr)) => {
            let got = eval_in(expr, env, "answer")?;
            expect_close(got, *want, VALUE_TOL, "value")
        }
        (PlantedTruth::Roots(planted), _) => check_roots(planted, answer, env),
        (PlantedTruth::ExprEquivProbes(probes), Answer::Expr(expr)) => {
            let var = var.ok_or_else(|| shape("probes without var", answer))?;
            probes.iter().try_for_each(|&(x, want)| {
                let got = eval_in(expr, &bind(env, var, x), "probe")?;
                expect_close(got, want, VALUE_TOL, &format!("probe at {x}"))
            })
        }
        (PlantedTruth::DerivFiniteDiff1 { body, points }, Answer::Expr(deriv)) => {
            let var = var.ok_or_else(|| shape("deriv without var", answer))?;
            check_fd(body, deriv, points, var, env, Side::Derivative)
        }
        (
            PlantedTruth::AntiderivFiniteDiff { integrand, points },
            Answer::Antiderivative {
                expr, var: avar, ..
            },
        ) => {
            let var = var.ok_or_else(|| shape("antiderivative without var", answer))?;
            if avar.as_str() != var {
                return Err(mismatch(MismatchCode::VarLeak, avar.as_str().to_owned()));
            }
            check_fd(integrand, expr, points, var, env, Side::Antiderivative)
        }
        (PlantedTruth::Inequality { probes, boundaries }, _) => {
            check_inequality(probes, boundaries, answer, env)
        }
        (PlantedTruth::SystemValues(values), _) => check_system_values(values, answer, env),
        (PlantedTruth::SolutionTuples(tuples), _) => {
            crate::oracle_sets::check_solution_tuples(tuples, answer, env)
        }
        (
            PlantedTruth::SystemUnderdetermined {
                free_count,
                equations,
            },
            _,
        ) => check_underdetermined(*free_count, equations, answer, env),
        (PlantedTruth::Parametric { param, cases }, _) if env.is_empty() => cases
            .iter()
            .try_for_each(|case| check_param_case(param, case, answer, var)),
        (truth, _) => check_m4_truth(truth, answer),
    }
}

/// Checks M4 planted truth variants with the independent M4 oracle.
fn check_m4_truth(truth: &PlantedTruth, answer: &Answer) -> Result<(), OracleMismatch> {
    match truth {
        PlantedTruth::ComplexValue { re, im } => check_complex_value(*re, *im, answer),
        PlantedTruth::ComplexRoots(roots) => check_complex_roots(roots, answer),
        PlantedTruth::MatrixValues(rows) => check_matrix_values(rows, answer),
        PlantedTruth::Decomposition { kind, matrix } => {
            crate::oracle_decomp::check(*kind, matrix, answer)
        }
        PlantedTruth::EigenValues(values) => check_eigen_values(values, answer),
        PlantedTruth::SeriesExpect {
            verdict,
            radius,
            sum,
        } => check_series_expect(*verdict, *radius, *sum, answer),
        PlantedTruth::ConicExpect { kind, center } => check_conic_expect(*kind, *center, answer),
        PlantedTruth::FuncExpect {
            parity,
            x_intercepts,
            y_intercept,
        } => check_func_expect(*parity, x_intercepts, *y_intercept, answer),
        PlantedTruth::OdeExpect {
            form,
            probes,
            singular,
            excluded,
        } => check_ode_expect(*form, probes, singular, excluded, answer),
        _ => Err(shape("unsupported truth/answer pair", answer)),
    }
}

/// `env` extended with `name = value` (later bindings shadow nothing; lookup is front-first).
pub(crate) fn bind<'a>(env: &[(&'a str, f64)], name: &'a str, value: f64) -> Vec<(&'a str, f64)> {
    let mut out = Vec::with_capacity(env.len() + 1);
    out.push((name, value));
    out.extend_from_slice(env);
    out
}

/// Fails with [`MismatchCode::Value`] unless `got` is within tolerance of `want`.
pub(crate) fn expect_close(
    got: f64,
    want: f64,
    tol: f64,
    what: &str,
) -> Result<(), OracleMismatch> {
    if approx_eq(got, want, tol) {
        Ok(())
    } else {
        Err(mismatch(
            MismatchCode::Value,
            format!("{what}: got {got}, want {want}"),
        ))
    }
}

#[derive(Clone, Copy)]
enum Side {
    /// `answer` must equal the derivative of the planted body.
    Derivative,
    /// The derivative of `answer` must equal the planted integrand.
    Antiderivative,
}

fn check_fd(
    planted: &Expr,
    answer: &Expr,
    points: &[f64],
    var: &str,
    env: &[(&str, f64)],
    side: Side,
) -> Result<(), OracleMismatch> {
    let mut valid = 0usize;
    for &p in points {
        // Point validity depends on the planted function only, never on the answer.
        let at = |x: f64| {
            eval(planted, &bind(env, var, x))
                .ok()
                .filter(|v| v.abs() <= FD_MAX_ABS)
        };
        let (Some(f_p), Some(lo), Some(hi)) = (at(p), at(p - FD_STEP), at(p + FD_STEP)) else {
            continue;
        };
        let (got, want) = match side {
            Side::Derivative => (
                eval_in(answer, &bind(env, var, p), "derivative")?,
                (hi - lo) / (2.0 * FD_STEP),
            ),
            Side::Antiderivative => {
                let f_hi = eval_in(answer, &bind(env, var, p + FD_STEP), "antiderivative")?;
                let f_lo = eval_in(answer, &bind(env, var, p - FD_STEP), "antiderivative")?;
                ((f_hi - f_lo) / (2.0 * FD_STEP), f_p)
            }
        };
        if !approx_eq(want, got, FD_TOL) {
            return Err(mismatch(
                MismatchCode::Value,
                format!("fd at {p}: got {got}, want {want}"),
            ));
        }
        valid += 1;
    }
    if valid < FD_MIN_VALID {
        return Err(mismatch(
            MismatchCode::Eval,
            format!("only {valid} valid fd points"),
        ));
    }
    Ok(())
}

fn check_param_case(
    param: &'static str,
    case: &ParamCase,
    answer: &Answer,
    var: Option<&'static str>,
) -> Result<(), OracleMismatch> {
    let env = [(param, case.param_value)];
    let selected: Vec<&Answer> = match answer {
        Answer::Conditional { branches } => {
            let mut hits = Vec::new();
            for branch in branches {
                if branch_holds(branch, &env)? {
                    hits.push(branch.answer.as_ref());
                }
            }
            hits
        }
        other => vec![other],
    };
    let [branch] = selected.as_slice() else {
        return Err(mismatch(
            MismatchCode::BranchSelect,
            format!(
                "{param}={}: {} branches hold",
                case.param_value,
                selected.len()
            ),
        ));
    };
    if !outcome_matches(case.expected, branch) {
        return Err(mismatch(
            MismatchCode::OutcomeKind,
            format!(
                "{param}={}: expected {}",
                case.param_value,
                case.expected.slug()
            ),
        ));
    }
    check_truth(&case.truth, branch, var, &env)
}

fn branch_holds(branch: &ConditionalBranch, env: &[(&str, f64)]) -> Result<bool, OracleMismatch> {
    for guard in branch.condition.guards() {
        let v = eval_in(guard.lhs(), env, "guard")?;
        let zero = v.abs() <= GUARD_ZERO;
        let holds = match guard.op() {
            RelOp::Eq => zero,
            RelOp::Neq => !zero,
            RelOp::Lt => v < 0.0 && !zero,
            RelOp::Le => v < 0.0 || zero,
            RelOp::Gt => v > 0.0 && !zero,
            RelOp::Ge => v > 0.0 || zero,
            _ => return Err(mismatch(MismatchCode::TruthShape, "unknown guard operator")),
        };
        if !holds {
            return Ok(false);
        }
    }
    Ok(true)
}
