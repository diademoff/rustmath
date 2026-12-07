//! Exact area and calculus answer cross-checks used by the solution audit.

use std::cmp::Ordering;

use super::calc_support::IntegralParts;
use super::calc_verify::primitive;
use super::{domain_check, eval, interval_roots, sturm, trig_equiv};
use crate::ast::{Answer, Confidence, Expr, Obligation, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn calc_answer(
    obligation: &Obligation,
    answer: &Answer,
    after: &Expr,
) -> Option<VerifyFailure> {
    match (obligation, answer) {
        (
            Obligation::AntiderivativeCheck | Obligation::AntiderivativeBackSubst { .. },
            Answer::Antiderivative {
                expr,
                var,
                constant,
            },
        ) if constant != var
            && !expr.free_symbols().contains(constant)
            && trig_equiv::equivalent(expr, after) =>
        {
            None
        }
        (
            Obligation::DerivativeCheck
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck,
            Answer::Expr(value),
        ) if trig_equiv::equivalent(value, after) => None,
        (Obligation::LimitCheck | Obligation::DefiniteIntegralCheck, Answer::Diverges { .. }) => {
            None
        }
        (Obligation::AntiderivativeCheck | Obligation::AntiderivativeBackSubst { .. }, _) => {
            Some(VerifyFailure::AntiderivativeMismatch)
        }
        (Obligation::DerivativeCheck, _) => Some(VerifyFailure::DerivativeMismatch),
        (Obligation::LimitCheck, _) => Some(VerifyFailure::LimitMismatch),
        (Obligation::DefiniteIntegralCheck, _) => Some(VerifyFailure::DefiniteIntegralMismatch),
        _ => Some(VerifyFailure::AreaPartitionIncomplete),
    }
}
pub(crate) fn exact_area(parts: &IntegralParts, claimed: &Expr, step: &Step) -> Option<bool> {
    let (f, Confidence::Proved) = primitive(parts, step)? else {
        return None;
    };
    let poly = UniPoly::from_expr(&parts.body, &parts.var).ok().flatten()?;
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    if start.cmp_real(&end).ok()? == Ordering::Greater {
        std::mem::swap(&mut start, &mut end);
    }
    let mut all_roots = interval_roots::roots_of(&poly)?;
    all_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    all_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    if sturm::real_root_count(&poly).ok()? != all_roots.len() {
        return None;
    }
    let mut points = vec![start.clone()];
    points.extend(all_roots.into_iter().filter(|r| inside(r, &start, &end)));
    points.push(end);
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        total = total
            .checked_add(&area_piece(&f, &parts.var, &pair[0], &pair[1])?)
            .ok()?;
    }
    Some(eval::eval_diff_is_zero(&total.to_expr(), claimed))
}
fn inside(value: &QuadSurd, start: &QuadSurd, end: &QuadSurd) -> bool {
    value.cmp_real(start).ok() == Some(Ordering::Greater)
        && value.cmp_real(end).ok() == Some(Ordering::Less)
}
fn quad_bound(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(expr).ok().flatten()
}
fn area_piece(f: &Expr, var: &SymbolId, start: &QuadSurd, end: &QuadSurd) -> Option<QuadSurd> {
    let piece = primitive_at(f, var, end)?
        .checked_sub(&primitive_at(f, var, start)?)
        .ok()?;
    if piece.sign_real().ok() != Some(Ordering::Less) {
        return Some(piece);
    }
    piece
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()
}
fn primitive_at(f: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    eval::constant_value(&domain_check::substitute_expr(f, var, &point.to_expr()))
}
pub(crate) fn is_anchored_method(method: crate::ast::MethodId) -> bool {
    use crate::ast::MethodId;
    method.is_integral()
        || matches!(
            method,
            MethodId::ArithmeticStandard
                | MethodId::LinearStandard
                | MethodId::QuadraticFormula
                | MethodId::QuadraticFactoring
                | MethodId::QuadraticVieta
                | MethodId::QuadraticCompletingSquare
                | MethodId::HigherPolyRationalRoots
                | MethodId::RationalEqStandard
                | MethodId::RadicalEqIsolateSquare
                | MethodId::ExponentialEqStandard
                | MethodId::LogarithmicEqStandard
                | MethodId::AbsoluteEqSplit
                | MethodId::ParametricStandard
                | MethodId::InequalityLinear
                | MethodId::InequalitySignChart
                | MethodId::InequalityParametric
                | MethodId::SystemParametric
                | MethodId::SystemGaussian
                | MethodId::SystemSubstitution
                | MethodId::SystemElimination
                | MethodId::SystemCramer
                | MethodId::SystemMatrixInverse
                | MethodId::TrigStandard
                | MethodId::DerivStandard
                | MethodId::DerivHigherOrder
                | MethodId::LimitDirect
                | MethodId::LimitAlgebraic
                | MethodId::LimitLHopital
                | MethodId::LimitTaylor
                | MethodId::OdeFirstOrder
                | MethodId::OdeSecondOrder
                | MethodId::MatrixArith
                | MethodId::MatrixDet
                | MethodId::MatrixInverse
                | MethodId::MatrixRank
                | MethodId::MatrixEigen
                | MethodId::VectorOps
                | MethodId::ComplexArith
                | MethodId::ComplexPolar
                | MethodId::ComplexPolyRoots
                | MethodId::CombinatoricsEval
                | MethodId::BinomialExpansion
                | MethodId::SumFinite
                | MethodId::SeriesConvergence
                | MethodId::SeriesRadius
                | MethodId::ConicClassify
                | MethodId::FunctionAnalyze
        )
}
