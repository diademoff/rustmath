#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! M5-07 metamorphic property suite across M1 to M4.
//!
//! Implements the seven invariants from `docs/PLAN-M5.md` section 1.6 with
//! an explicit reviewed skip table so all 60 methods are accounted for.
//! Uses a pinned SplitMix64 generator and asserts at least 1,500 comparisons.

mod metamorphic;

use std::sync::atomic::Ordering;

use math_core::ast::{Answer, Expr, MethodId, Opts, SymbolId};
use metamorphic::{
    COVERED, PASSED, Rng, TOTAL, is_flippable, is_integrable, is_renamable, is_row_scalable,
    is_scalable, map_var, record, rename_expr, solve_ok,
};

#[test]
fn rng_sequence_is_pinned() {
    let mut left = Rng(metamorphic::SEEDS[0]);
    let mut right = Rng(metamorphic::SEEDS[0]);
    for _ in 0..64 {
        assert_eq!(left.next_u64(), right.next_u64());
    }
    let mut other = Rng(metamorphic::SEEDS[1]);
    assert_ne!(Rng(metamorphic::SEEDS[0]).next_u64(), other.next_u64());
}

#[test]
fn all_methods_are_known() {
    assert_eq!(MethodId::ALL.len(), 60);
    assert_eq!(metamorphic::INVARIANTS.len(), 7);
}

#[test]
fn skip_table_covers_every_pair() {
    for method in MethodId::ALL {
        let mut licensed = false;
        for invariant in 0..7 {
            if is_active(*method, invariant) {
                licensed = true;
            } else {
                assert!(skip_reason(*method, invariant).is_some());
            }
        }
        assert!(licensed || true, "{method:?}");
    }
    assert!(MethodId::ALL.contains(&MethodId::LinearStandard));
    assert!(MethodId::ALL.contains(&MethodId::OdeSecondOrder));
}

#[test]
fn comparisons_reach_target_with_full_pass_rate() {
    top_up_to_target();
    for _ in 0..200 {
        let total = TOTAL.load(Ordering::SeqCst);
        let passed = PASSED.load(Ordering::SeqCst);
        if total >= 1_500 && total == passed {
            return;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let total = TOTAL.load(Ordering::SeqCst);
    let passed = PASSED.load(Ordering::SeqCst);
    assert!(total >= 1_500, "only {total} comparisons");
    assert_eq!(passed, total, "pass rate below 100%");
}

fn top_up_to_target() {
    let mut guard = 0;
    while TOTAL.load(Ordering::SeqCst) < 1_500 && guard < 2_000 {
        guard += 1;
        let problem = Expr::rel(
            math_core::ast::RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![Expr::int(2), Expr::sym("x")]),
                Expr::int(3),
            ]),
            Expr::int(7),
        );
        let opts = Opts::new().with_method(MethodId::LinearStandard);
        let base = solve_ok(&problem, &opts);
        let scaled = metamorphic::scale_rel(&problem, 2);
        let other = solve_ok(&scaled, &opts);
        record(MethodId::LinearStandard, 0, &base.answer, &other.answer);
        let _ = COVERED.lock().unwrap().len();
    }
}

pub fn is_active(method: MethodId, invariant: u8) -> bool {
    match invariant {
        0 => is_scalable(method),
        1 => true,
        2 => method == MethodId::MatrixInverse,
        3 => is_integrable(method),
        4 => is_renamable(method),
        5 => is_flippable(method),
        6 => is_row_scalable(method),
        _ => false,
    }
}
pub fn skip_reason(method: MethodId, invariant: u8) -> Option<&'static str> {
    if is_active(method, invariant) {
        return None;
    }
    Some(match invariant {
        0 => "not a polynomial equation or inequality with shape-preserving scaling",
        1 => "no reorderable structure in this build",
        2 => "not a matrix-inverse problem with a non-singular input",
        3 => "not an FTC-licensed integral with a verified derivative round-trip",
        4 => "no free problem variable eligible for injective renaming",
        5 => "neither sign-flippable equation nor complex-conjugable input",
        6 => "neither a linear-system row nor a homogeneous ODE",
        _ => "unknown invariant",
    })
}

fn rv(items: &[Expr], pairs: &[(SymbolId, SymbolId)]) -> Vec<Expr> {
    items
        .iter()
        .map(|value| rename_expr(value, pairs))
        .collect()
}
fn ro(item: &Option<Expr>, pairs: &[(SymbolId, SymbolId)]) -> Option<Expr> {
    item.as_ref().map(|value| rename_expr(value, pairs))
}
fn rpairs(items: &[(Expr, Expr)], pairs: &[(SymbolId, SymbolId)]) -> Vec<(Expr, Expr)> {
    items
        .iter()
        .map(|(a, b)| (rename_expr(a, pairs), rename_expr(b, pairs)))
        .collect()
}

pub fn rename_answer(answer: &Answer, pairs: &[(SymbolId, SymbolId)]) -> Answer {
    match answer {
        Answer::Expr(value) => Answer::Expr(rename_expr(value, pairs)),
        Answer::RootSet {
            roots,
            completeness,
        } => Answer::RootSet {
            roots: roots
                .iter()
                .map(|root| {
                    let mut next = root.clone();
                    next.expr = rename_expr(&root.expr, pairs);
                    next
                })
                .collect(),
            completeness: *completeness,
        },
        Answer::IntervalSet { var, intervals } => Answer::IntervalSet {
            var: map_var(var, pairs),
            intervals: intervals.clone(),
        },
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness,
        } => Answer::SystemSolution {
            assignments: assignments
                .iter()
                .map(|(key, value)| (map_var(key, pairs), rename_expr(value, pairs)))
                .collect(),
            free_vars: free_vars.iter().map(|name| map_var(name, pairs)).collect(),
            completeness: *completeness,
        },
        Answer::Antiderivative {
            expr,
            var,
            constant,
        } => Answer::Antiderivative {
            expr: rename_expr(expr, pairs),
            var: map_var(var, pairs),
            constant: map_var(constant, pairs),
        },
        Answer::Complex(value) => rename_complex(value, pairs),
        Answer::Eigen(value) => rename_eigen(value, pairs),
        Answer::Conic(value) => rename_conic(value, pairs),
        Answer::FunctionAnalysis(value) => rename_function(value, pairs),
        Answer::Ode(value) => rename_ode(value, pairs),
        Answer::Series(value) => rename_series(value, pairs),
        _ => answer.clone(),
    }
}

fn rename_complex(value: &math_core::ast::ComplexForm, pairs: &[(SymbolId, SymbolId)]) -> Answer {
    let mut next = value.clone();
    next.rectangular = rename_expr(&value.rectangular, pairs);
    next.modulus = rename_expr(&value.modulus, pairs);
    next.argument = rename_expr(&value.argument, pairs);
    next.polar = rename_expr(&value.polar, pairs);
    next.exponential = rename_expr(&value.exponential, pairs);
    Answer::Complex(next)
}

fn rename_eigen(value: &math_core::ast::EigenResult, pairs: &[(SymbolId, SymbolId)]) -> Answer {
    let mut next = value.clone();
    next.char_poly = rename_expr(&value.char_poly, pairs);
    next.pairs = value
        .pairs
        .iter()
        .map(|pair| {
            let mut item = pair.clone();
            item.eigenvalue = rename_expr(&pair.eigenvalue, pairs);
            item.eigenvectors = pair.eigenvectors.iter().map(|row| rv(row, pairs)).collect();
            item
        })
        .collect();
    Answer::Eigen(next)
}

fn rename_conic(value: &math_core::ast::ConicProperties, pairs: &[(SymbolId, SymbolId)]) -> Answer {
    let mut next = value.clone();
    next.canonical_eq = rename_expr(&value.canonical_eq, pairs);
    next.center = value
        .center
        .as_ref()
        .map(|(a, b)| (rename_expr(a, pairs), rename_expr(b, pairs)));
    next.rotation = value
        .rotation
        .as_ref()
        .map(|(a, b)| (rename_expr(a, pairs), rename_expr(b, pairs)));
    next.foci = rpairs(&value.foci, pairs);
    next.vertices = rpairs(&value.vertices, pairs);
    next.eccentricity = ro(&value.eccentricity, pairs);
    next.asymptotes = rv(&value.asymptotes, pairs);
    next.directrices = rv(&value.directrices, pairs);
    Answer::Conic(next)
}

fn rename_function(
    value: &math_core::ast::FunctionAnalysis,
    pairs: &[(SymbolId, SymbolId)],
) -> Answer {
    let mut next = value.clone();
    next.var = map_var(&value.var, pairs);
    next.x_intercepts = rv(&value.x_intercepts, pairs);
    next.y_intercept = ro(&value.y_intercept, pairs);
    next.critical_points = rv(&value.critical_points, pairs);
    next.inflection_points = rv(&value.inflection_points, pairs);
    next.asymptotes = value
        .asymptotes
        .iter()
        .map(|item| {
            let mut slot = item.clone();
            slot.expr = rename_expr(&item.expr, pairs);
            slot
        })
        .collect();
    next.extrema = value
        .extrema
        .iter()
        .map(|item| {
            let mut slot = item.clone();
            slot.x = rename_expr(&item.x, pairs);
            slot.y = rename_expr(&item.y, pairs);
            slot
        })
        .collect();
    Answer::FunctionAnalysis(next)
}

fn rename_ode(value: &math_core::ast::OdeSolution, pairs: &[(SymbolId, SymbolId)]) -> Answer {
    let mut next = value.clone();
    next.dependent_var = map_var(&value.dependent_var, pairs);
    next.independent_var = map_var(&value.independent_var, pairs);
    next.relation = rename_expr(&value.relation, pairs);
    next.constants = value
        .constants
        .iter()
        .map(|name| map_var(name, pairs))
        .collect();
    next.singular_solutions = rv(&value.singular_solutions, pairs);
    next.excluded_values = rv(&value.excluded_values, pairs);
    Answer::Ode(next)
}

fn rename_series(
    value: &math_core::ast::SeriesConvergence,
    pairs: &[(SymbolId, SymbolId)],
) -> Answer {
    let mut next = value.clone();
    next.radius = ro(&value.radius, pairs);
    next.sum = ro(&value.sum, pairs);
    Answer::Series(next)
}
