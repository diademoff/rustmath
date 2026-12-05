//! Independent M4 planted-truth checkers: complex values, matrices, and series.
//!
//! Every expectation below is derived from integer generator parameters with
//! plain `f64` arithmetic over the public AST only, sharing no code with the engine.

use core::f64::consts::{E, PI};

use math_core::ast::{Answer, ConvergenceVerdict, Expr, FuncKind, MathConst};
use math_core::num::{Int, Rat};

use crate::oracle_check::{MismatchCode, OracleMismatch, mismatch};
use crate::oracle_eval::{EvalError, eval};
use crate::oracle_truth::{VALUE_TOL, eval_err, eval_in, expect_close};

fn int_to_f64(value: &Int) -> Result<f64, EvalError> {
    match value.to_i64() {
        Some(small) => Ok(small as f64),
        None => value
            .to_string()
            .parse::<f64>()
            .map_err(|_| EvalError::NonFinite),
    }
}

fn rat_to_f64(value: &Rat) -> Result<f64, EvalError> {
    Ok(int_to_f64(&value.numer())? / int_to_f64(&value.denom())?)
}

/// Evaluates `expr` to a `(re, im)` pair with textbook complex conventions.
pub(crate) fn eval_complex(expr: &Expr) -> Result<(f64, f64), EvalError> {
    let pair = match expr {
        Expr::Int(value) => (int_to_f64(value)?, 0.0),
        Expr::Rat(value) => (rat_to_f64(value)?, 0.0),
        Expr::Const(MathConst::I) => (0.0, 1.0),
        Expr::Const(MathConst::Pi) => (PI, 0.0),
        Expr::Const(MathConst::E) => (E, 0.0),
        Expr::Const(_) => return Err(EvalError::Unsupported("non-real constant")),
        Expr::Symbol(sym) => return Err(EvalError::Unbound(sym.as_str().to_owned())),
        Expr::Add(terms) => {
            let mut acc = (0.0, 0.0);
            for term in terms {
                let (re, im) = eval_complex(term)?;
                acc = (acc.0 + re, acc.1 + im);
            }
            acc
        }
        Expr::Mul(factors) => {
            let mut acc = (1.0, 0.0);
            for factor in factors {
                let (re, im) = eval_complex(factor)?;
                acc = (acc.0 * re - acc.1 * im, acc.0 * im + acc.1 * re);
            }
            acc
        }
        Expr::Pow(base, exp) => pow_complex(base, exp)?,
        Expr::Func(kind, args) => func_complex(*kind, args, expr)?,
        _ => return Err(EvalError::Unsupported("non-evaluable node")),
    };
    if pair.0.is_finite() && pair.1.is_finite() {
        Ok(pair)
    } else {
        Err(EvalError::NonFinite)
    }
}

fn pow_complex(base: &Expr, exp: &Expr) -> Result<(f64, f64), EvalError> {
    let (re, im) = eval_complex(base)?;
    let power = eval(exp, &[])?;
    if power.fract() == 0.0 && power >= f64::from(i32::MIN) && power <= f64::from(i32::MAX) {
        if power == 0.0 {
            return Ok((1.0, 0.0));
        }
        let (r, theta) = (re.hypot(im), im.atan2(re));
        let angle = theta * power;
        let scaled = r.powf(power);
        return Ok((scaled * angle.cos(), scaled * angle.sin()));
    }
    if im == 0.0 && re > 0.0 {
        return Ok((re.powf(power), 0.0));
    }
    Err(EvalError::Domain("non-integer complex power"))
}

fn func_complex(kind: FuncKind, args: &[Expr], whole: &Expr) -> Result<(f64, f64), EvalError> {
    match (kind, args) {
        (FuncKind::Re, [arg]) => Ok((eval_complex(arg)?.0, 0.0)),
        (FuncKind::Im, [arg]) => Ok((eval_complex(arg)?.1, 0.0)),
        (FuncKind::Conj, [arg]) => {
            let (re, im) = eval_complex(arg)?;
            Ok((re, -im))
        }
        (FuncKind::Arg, [arg]) => {
            let (re, im) = eval_complex(arg)?;
            Ok((im.atan2(re), 0.0))
        }
        (FuncKind::Abs, [arg]) => {
            let (re, im) = eval_complex(arg)?;
            Ok((re.hypot(im), 0.0))
        }
        (FuncKind::Sqrt, [arg]) => {
            let (re, im) = eval_complex(arg)?;
            if im == 0.0 && re >= 0.0 {
                return Ok((re.sqrt(), 0.0));
            }
            let (r, theta) = (re.hypot(im), im.atan2(re));
            let root = r.sqrt();
            Ok((root * (theta / 2.0).cos(), root * (theta / 2.0).sin()))
        }
        _ if only_real(args)? => Ok((eval(whole, &[])?, 0.0)),
        _ => Err(EvalError::Unsupported("function arity")),
    }
}

/// True when every argument evaluates to a real number (no symbols survive).
fn only_real(args: &[Expr]) -> Result<bool, EvalError> {
    for arg in args {
        if eval_complex(arg)?.1 != 0.0 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Builds a [`MismatchCode::TruthShape`] mismatch for a wrong answer variant.
pub(crate) fn shape(what: &str, answer: &Answer) -> OracleMismatch {
    mismatch(MismatchCode::TruthShape, format!("{what} vs {answer:?}"))
}

/// Checks a planted `(re, im)` against an `Expr` or `Complex` answer.
pub(crate) fn check_complex_value(re: f64, im: f64, answer: &Answer) -> Result<(), OracleMismatch> {
    match answer {
        Answer::Expr(expr) => {
            let (got_re, got_im) = eval_complex(expr).map_err(|err| eval_err("complex", &err))?;
            expect_close(got_re, re, VALUE_TOL, "complex re")?;
            expect_close(got_im, im, VALUE_TOL, "complex im")
        }
        Answer::Complex(form) => {
            expect_close(
                eval_in(&form.modulus, &[], "modulus")?,
                re.hypot(im),
                VALUE_TOL,
                "modulus",
            )?;
            expect_close(
                eval_in(&form.argument, &[], "argument")?,
                im.atan2(re),
                VALUE_TOL,
                "argument",
            )?;
            let (got_re, got_im) =
                eval_complex(&form.rectangular).map_err(|err| eval_err("rectangular", &err))?;
            expect_close(got_re, re, VALUE_TOL, "rectangular re")?;
            expect_close(got_im, im, VALUE_TOL, "rectangular im")
        }
        _ => Err(shape("complex value", answer)),
    }
}

/// Checks planted complex roots against a `RootSet` answer.
pub(crate) fn check_complex_roots(
    planted: &[(f64, f64)],
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let Answer::RootSet { roots, .. } = answer else {
        return Err(shape("complex roots", answer));
    };
    if roots.len() != planted.len() {
        return Err(mismatch(
            MismatchCode::RootCount,
            format!("got {} roots, want {}", roots.len(), planted.len()),
        ));
    }
    let mut got = Vec::with_capacity(roots.len());
    for root in roots {
        got.push(eval_complex(&root.expr).map_err(|err| eval_err("root", &err))?);
    }
    got.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.total_cmp(&b.1)));
    for ((got_re, got_im), (want_re, want_im)) in got.iter().zip(planted) {
        expect_close(*got_re, *want_re, VALUE_TOL, "root re")?;
        expect_close(*got_im, *want_im, VALUE_TOL, "root im")?;
    }
    Ok(())
}

/// Checks planted matrix (or scalar as `1x1`) entries against an `Expr` answer.
pub(crate) fn check_matrix_values(
    rows: &[Vec<f64>],
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let Answer::Expr(expr) = answer else {
        return Err(shape("matrix values", answer));
    };
    match expr {
        Expr::Matrix(cells) => {
            if cells.len() != rows.len() || cells.iter().any(|row| row.len() != rows[0].len()) {
                return Err(mismatch(
                    MismatchCode::Value,
                    format!("matrix shape {}x{}", cells.len(), cells[0].len()),
                ));
            }
            for (got_row, want_row) in cells.iter().zip(rows) {
                for (cell, want) in got_row.iter().zip(want_row) {
                    expect_close(eval_in(cell, &[], "cell")?, *want, VALUE_TOL, "cell")?;
                }
            }
            Ok(())
        }
        scalar => {
            if rows.len() != 1 || rows[0].len() != 1 {
                return Err(mismatch(
                    MismatchCode::TruthShape,
                    format!("scalar vs {}x{} plant", rows.len(), rows[0].len()),
                ));
            }
            expect_close(
                eval_in(scalar, &[], "scalar")?,
                rows[0][0],
                VALUE_TOL,
                "scalar",
            )
        }
    }
}

/// Checks planted eigenvalues against an `Eigen` answer.
pub(crate) fn check_eigen_values(planted: &[f64], answer: &Answer) -> Result<(), OracleMismatch> {
    let Answer::Eigen(result) = answer else {
        return Err(shape("eigenvalues", answer));
    };
    if result.pairs.len() != planted.len() {
        return Err(mismatch(
            MismatchCode::RootCount,
            format!("got {} pairs, want {}", result.pairs.len(), planted.len()),
        ));
    }
    let mut got = Vec::with_capacity(result.pairs.len());
    for pair in &result.pairs {
        got.push(eval_in(&pair.eigenvalue, &[], "eigenvalue")?);
    }
    got.sort_by(f64::total_cmp);
    for (value, want) in got.iter().zip(planted) {
        expect_close(*value, *want, VALUE_TOL, "eigenvalue")?;
    }
    Ok(())
}

/// Checks a planted series verdict, radius, and sum against a `Series` answer.
pub(crate) fn check_series_expect(
    verdict: Option<ConvergenceVerdict>,
    radius: Option<f64>,
    sum: Option<f64>,
    answer: &Answer,
) -> Result<(), OracleMismatch> {
    let Answer::Series(series) = answer else {
        return Err(shape("series", answer));
    };
    if let Some(want) = verdict
        && series.verdict != want
    {
        return Err(mismatch(
            MismatchCode::Value,
            format!("verdict {:?} vs {want:?}", series.verdict),
        ));
    }
    if let Some(want) = radius {
        match &series.radius {
            Some(expr) => expect_close(eval_in(expr, &[], "radius")?, want, VALUE_TOL, "radius")?,
            None => return Err(mismatch(MismatchCode::Value, "missing radius".to_owned())),
        }
    }
    if let Some(want) = sum {
        match &series.sum {
            Some(expr) => expect_close(eval_in(expr, &[], "sum")?, want, VALUE_TOL, "sum")?,
            None => return Err(mismatch(MismatchCode::Value, "missing sum".to_owned())),
        }
    }
    Ok(())
}

/// Compares scalar expressions against planted values within tolerance.
pub(crate) fn check_scalar_list(
    exprs: &[Expr],
    planted: &[f64],
    label: &str,
) -> Result<(), OracleMismatch> {
    if exprs.len() != planted.len() {
        return Err(mismatch(
            MismatchCode::Value,
            format!("got {} {label}, want {}", exprs.len(), planted.len()),
        ));
    }
    let mut got = Vec::with_capacity(exprs.len());
    for expr in exprs {
        got.push(eval_in(expr, &[], label)?);
    }
    got.sort_by(f64::total_cmp);
    for (value, want) in got.iter().zip(planted) {
        expect_close(*value, *want, VALUE_TOL, label)?;
    }
    Ok(())
}
