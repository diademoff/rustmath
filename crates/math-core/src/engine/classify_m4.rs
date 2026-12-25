//! M4 classification stubs: detect pending M4 nodes and option conflicts.

use crate::ast::{AnalysisMode, Expr, FuncKind, MathConst, MethodId, Opts, Unsupported};

use super::classifier::{Classification, ProblemKind};
use super::poly_extract;
use super::{combinatorics, complex};

/// Returns the pending M4 topic when `expr` needs an M4 solver.
pub(super) fn pending_topic(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Sum { .. } => Some("m4_pending: series"),
        Expr::Matrix(_) | Expr::Det(_) => Some("m4_pending: matrices"),
        Expr::FuncCall { name, .. } if name.as_str() == "union_ineq" => None,
        Expr::FuncCall { .. } => Some("m4_pending: ode"),
        Expr::Func(FuncKind::Factorial | FuncKind::Choose | FuncKind::Perm, _) => {
            Some("m4_pending: combinatorics")
        }
        Expr::Func(FuncKind::Re | FuncKind::Im | FuncKind::Conj | FuncKind::Arg, _)
        | Expr::Const(MathConst::I) => Some("m4_pending: complex"),
        Expr::Pow(base, exponent) => pending_topic(base).or_else(|| pending_topic(exponent)),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) | Expr::Func(_, items) => {
            items.iter().find_map(pending_topic)
        }
        Expr::Rel(_, left, right) => pending_topic(left).or_else(|| pending_topic(right)),
        Expr::Deriv { body, .. } => pending_topic(body),
        Expr::Limit { body, point, .. } => {
            let body_pending = pending_topic(body);
            if point.is_pos_infinity() && body_pending == Some("m4_pending: series") {
                pending_topic(point)
            } else {
                body_pending.or_else(|| pending_topic(point))
            }
        }
        Expr::Integral { body, bounds, .. } => pending_topic(body).or_else(|| {
            bounds
                .as_ref()
                .and_then(|(lower, upper)| pending_topic(lower).or_else(|| pending_topic(upper)))
        }),
        Expr::EvalBar {
            body, lower, upper, ..
        } => pending_topic(body)
            .or_else(|| pending_topic(lower))
            .or_else(|| pending_topic(upper)),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => None,
    }
}

/// Returns the area/derivative conflict shared by direct M4 method routers.
pub(super) fn m4_conflict(opts: &Opts) -> Option<Unsupported> {
    if opts.area_mode() {
        Some(Unsupported::OutOfScope("area_m4_conflict"))
    } else if opts.deriv_order().is_some() {
        Some(Unsupported::OutOfScope("deriv_order_m4_conflict"))
    } else {
        None
    }
}

/// Returns the pending-M4 or conflict error for the selected options.
///
/// `allow_complex` is deliberately absent: it only enables complex roots, so
/// real-domain methods keep their answers instead of reporting a mismatch.
pub(super) fn options_error(opts: &Opts) -> Option<Unsupported> {
    let mode = opts.analysis_mode()?;
    if opts.area_mode() {
        return Some(Unsupported::OutOfScope(
            if mode == AnalysisMode::ConicSection {
                "area_conic_conflict"
            } else {
                "area_m4_conflict"
            },
        ));
    }
    if opts.deriv_order().is_some() {
        return Some(Unsupported::OutOfScope("deriv_order_m4_conflict"));
    }
    Some(Unsupported::OutOfScope("method_problem_mismatch"))
}

/// Returns `method_problem_mismatch` when a forced M4 matrix/vector method
/// meets an input without any matrix or determinant shape.
fn forced_matrix_mismatch(input: &Expr, opts: &Opts) -> Option<Unsupported> {
    let forced = opts.method()?;
    if !is_matrix_method(forced) {
        return None;
    }
    if forced == MethodId::MatrixRank && matches!(input, Expr::System(_)) {
        return None;
    }
    let shaped =
        contains_matrix_or_det(input, 0) || super::vector_compound::is_compound_vector_expr(input);
    (!shaped).then_some(Unsupported::OutOfScope("method_problem_mismatch"))
}

/// True for the M4 matrix/vector method families.
pub(super) fn is_matrix_method(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::MatrixArith
            | MethodId::MatrixDet
            | MethodId::MatrixInverse
            | MethodId::MatrixRank
            | MethodId::MatrixEigen
            | MethodId::VectorOps
            | MethodId::MatrixLu
            | MethodId::MatrixQr
            | MethodId::MatrixSubspace
    )
}

/// Runs M4-06 classification first, then falls back to the pending-topic gate.
pub(super) fn classify_or_pending(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<Classification>, Unsupported> {
    if matches!(input,Expr::FuncCall{name,order:0,..} if name.as_str()=="eval_at") {
        return Ok(None);
    }
    if matches!(input, Expr::Limit { .. }) && complex::contains_complex(input) {
        return if opts.allow_complex() {
            Ok(None)
        } else {
            Err(Unsupported::OutOfScope("complex_domain_required"))
        };
    }
    if let Some(error) = forced_matrix_mismatch(input, opts) {
        return Err(error);
    }
    if let Some(result) = classify_complex_comb(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::matrix::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::ode_system::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::m4_laplace::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::ode::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::series::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::conics::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::functions::classify(input, opts) {
        return result.map(Some);
    }
    match pending_or_conflict(input, opts) {
        Some(error) => Err(error),
        None => Ok(None),
    }
}

fn comb_eq_classification(input: &Expr) -> Option<Classification> {
    let var = super::comb_eq::comb_equation_var(input)?;
    Some(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(MethodId::CombinatoricsEval),
        target_vars: vec![var.clone()],
        target: Some(var),
    })
}

fn forced_rank_radical_system(input: &Expr, opts: &Opts) -> Option<Classification> {
    if opts.allow_complex()
        || !matches!(input, Expr::System(_))
        || !super::complex_sys::radical_system(input)
    {
        return None;
    }
    let vars = super::complex_sys::extract_complex_sys_vars(input)?;
    Some(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(MethodId::SystemGaussian),
        target_vars: vars,
        target: None,
    })
}

/// Routes M4-06 complex and combinatorics inputs to their problem kinds.
///
/// Returns `None` when the input belongs to another pipeline.
pub(super) fn classify_complex_comb(
    input: &Expr,
    opts: &Opts,
) -> Option<Result<Classification, Unsupported>> {
    if let Some(method) = opts.method() {
        return forced_method(input, opts, method);
    }
    if opts.allow_complex() && super::complex_demoivre::is_complex_nth_root(input) {
        return Some(Ok(expression_kind(
            input,
            ProblemKind::M4Direct(MethodId::ComplexArith),
        )));
    }
    if opts.analysis_mode() == Some(AnalysisMode::ComplexPolar)
        && complex::contains_complex(input)
        && input.free_symbols().is_empty()
        && !matches!(input, Expr::Rel(_, _, _))
    {
        return Some(Ok(expression_kind(
            input,
            ProblemKind::M4Direct(MethodId::ComplexPolar),
        )));
    }
    if ((opts.allow_complex() && complex::contains_complex(input))
        || (!opts.allow_complex() && super::complex_sys::radical_system(input)))
        && let Some(vars) = super::complex_sys::extract_complex_sys_vars(input)
    {
        return Some(Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::M4Direct(MethodId::SystemGaussian),
            target_vars: vars,
            target: None,
        }));
    }
    if opts.allow_complex()
        && let Some(classification) = poly_roots_auto(input, opts)
    {
        return Some(Ok(classification));
    }
    if let Some(classification) = comb_eq_classification(input) {
        return Some(Ok(classification));
    }
    if !matches!(input, Expr::Rel(_, _, _) | Expr::Sum { .. })
        && input.free_symbols().is_empty()
        && !contains_matrix_or_det(input, 0)
    {
        if complex::contains_complex(input)
            || (opts.allow_complex() && complex::contains_complex_or_neg_root(input))
        {
            return Some(Ok(expression_kind(
                input,
                ProblemKind::M4Direct(MethodId::ComplexArith),
            )));
        }
        if combinatorics::contains_comb(input) {
            return Some(Ok(expression_kind(
                input,
                ProblemKind::M4Direct(MethodId::CombinatoricsEval),
            )));
        }
    }
    classify_symbolic_factorial(input)
}

fn classify_symbolic_factorial(input: &Expr) -> Option<Result<Classification, Unsupported>> {
    if !matches!(
        input,
        Expr::Rel(_, _, _)
            | Expr::Sum { .. }
            | Expr::Limit { .. }
            | Expr::Deriv { .. }
            | Expr::Integral { .. }
    ) && !contains_matrix_or_det(input, 0)
        && super::comb_factorial_sym::is_symbolic_factorial_ratio(input)
    {
        return Some(Ok(expression_kind(
            input,
            ProblemKind::M4Direct(MethodId::CombinatoricsEval),
        )));
    }
    None
}

fn contains_matrix_or_det(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    matches!(expr, Expr::Matrix(_) | Expr::Det(_))
        || expr.any_child(|c| contains_matrix_or_det(c, depth + 1))
}

fn forced_method(
    input: &Expr,
    opts: &Opts,
    method: MethodId,
) -> Option<Result<Classification, Unsupported>> {
    let mismatch = || Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    match method {
        MethodId::ComplexArith => Some(if complex::contains_complex(input) {
            Ok(expression_kind(
                input,
                ProblemKind::M4Direct(MethodId::ComplexArith),
            ))
        } else {
            return mismatch();
        }),
        MethodId::ComplexPolar => Some(if complex::contains_complex(input) {
            Ok(expression_kind(
                input,
                ProblemKind::M4Direct(MethodId::ComplexPolar),
            ))
        } else {
            return mismatch();
        }),
        MethodId::ComplexPolyRoots => Some(poly_roots_forced(input, opts)),
        MethodId::CombinatoricsEval => Some(if combinatorics::contains_comb(input) {
            Ok(expression_kind(
                input,
                ProblemKind::M4Direct(MethodId::CombinatoricsEval),
            ))
        } else {
            return mismatch();
        }),
        MethodId::BinomialExpansion => Some(if is_binomial_shape(input) {
            Ok(expression_kind(
                input,
                ProblemKind::M4Direct(MethodId::BinomialExpansion),
            ))
        } else {
            return mismatch();
        }),
        MethodId::MatrixRank => forced_rank_radical_system(input, opts).map(Ok),
        _ => None,
    }
}

fn is_binomial_shape(input: &Expr) -> bool {
    match input {
        Expr::Pow(base, _) => matches!(base.as_ref(), Expr::Add(_)),
        _ => false,
    }
}

fn expression_kind(input: &Expr, kind: ProblemKind) -> Classification {
    Classification {
        problem: input.clone(),
        kind,
        target_vars: Vec::new(),
        target: None,
    }
}

/// Infers the polynomial target of a forced complex-roots method.
fn poly_roots_forced(input: &Expr, opts: &Opts) -> Result<Classification, Unsupported> {
    let mismatch = || Unsupported::OutOfScope("method_problem_mismatch");
    let Expr::Rel(crate::ast::RelOp::Eq, _, _) = input else {
        return Err(mismatch());
    };
    let target = opts.target_var().cloned().or_else(|| {
        let symbols = input.free_symbols();
        (symbols.len() == 1)
            .then(|| symbols.into_iter().next())
            .flatten()
    });
    let Some(var) = target else {
        return Err(mismatch());
    };
    Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::ComplexPolyRoots {
            var: var.clone(),
            quad_completable: false,
        },
        target_vars: vec![var.clone()],
        target: Some(var),
    })
}

/// Auto-detects degree `1..=8` polynomial equations when complex roots apply.
fn poly_roots_auto(input: &Expr, opts: &Opts) -> Option<Classification> {
    let Expr::Rel(crate::ast::RelOp::Eq, _, _) = input else {
        return None;
    };
    let target = opts.target_var().cloned().or_else(|| {
        let symbols = input.free_symbols();
        (symbols.len() == 1)
            .then(|| symbols.into_iter().next())
            .flatten()
    })?;
    if !contains_real_only_func(input)
        && let Some(coefficients) = poly_extract::rational_numerator_coefficients(input, &target)
            .ok()
            .flatten()
    {
        let degree = poly_extract::degree_of(&coefficients);
        if (1..=8).contains(&degree) {
            let quad_completable = degree == 2
                && super::plan::quadratic_coefficients(input, &target)
                    .ok()
                    .flatten()
                    .is_some_and(|(a, b, _)| !a.is_zero() && !b.is_zero());
            return Some(Classification {
                problem: input.clone(),
                kind: ProblemKind::ComplexPolyRoots {
                    var: target.clone(),
                    quad_completable,
                },
                target_vars: vec![target.clone()],
                target: Some(target),
            });
        }
    }
    super::complex_eq::is_supported_complex_eq(input, &target).then(|| Classification {
        problem: input.clone(),
        kind: ProblemKind::ComplexPolyRoots {
            var: target.clone(),
            quad_completable: false,
        },
        target_vars: vec![target.clone()],
        target: Some(target),
    })
}

fn contains_real_only_func(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(
            crate::ast::FuncKind::Abs
                | crate::ast::FuncKind::Sqrt
                | crate::ast::FuncKind::Root
                | crate::ast::FuncKind::Sign
                | crate::ast::FuncKind::Ln
                | crate::ast::FuncKind::Log10
                | crate::ast::FuncKind::Log,
            _
        )
    ) || expr.any_child(contains_real_only_func)
}

/// Old pending-topic gate, now reached only for non-M4-06 inputs.
fn pending_or_conflict(input: &Expr, opts: &Opts) -> Option<Unsupported> {
    if let Some(reason) = pending_topic(input) {
        if opts.area_mode() {
            return Some(Unsupported::OutOfScope("area_m4_conflict"));
        }
        if opts.deriv_order().is_some() {
            return Some(Unsupported::OutOfScope(if reason == "m4_pending: ode" {
                "ode_deriv_order_conflict"
            } else {
                "deriv_order_m4_conflict"
            }));
        }
        return Some(Unsupported::OutOfScope(reason));
    }
    // Equations, inequalities and systems outside the complex polynomial solver
    // must fail closed instead of silently answering over R.
    let allow_complex_complete_sq = matches!(input, Expr::Rel(crate::ast::RelOp::Eq, _, _))
        && opts
            .method()
            .is_some_and(|m| m == MethodId::QuadraticCompletingSquare);
    if opts.allow_complex()
        && matches!(input, Expr::Rel(..) | Expr::System(_))
        && !allow_complex_complete_sq
    {
        return Some(Unsupported::OutOfScope("method_problem_mismatch"));
    }
    options_error(opts)
}
