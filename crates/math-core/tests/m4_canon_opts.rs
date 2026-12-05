//! M4-01 canon and options tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{AnalysisMode, Expr, FuncKind, MathConst, MethodId, Opts, SymbolId};
use math_core::{canon, solve};

fn matrix_a() -> Expr {
    Expr::matrix(vec![vec![Expr::sym("a")]])
}

fn matrix_b() -> Expr {
    Expr::matrix(vec![vec![Expr::sym("b")]])
}

#[test]
fn ord_breaks_ties_deterministically() {
    let left = Expr::matrix(vec![vec![Expr::int(1)]]);
    let right = Expr::matrix(vec![vec![Expr::int(2)]]);
    assert!(left < right);
    let call_a = Expr::func_call(SymbolId::new("a"), 0, vec![Expr::int(1)]);
    let call_b = Expr::func_call(SymbolId::new("b"), 0, vec![Expr::int(1)]);
    assert!(call_a < call_b);
}

#[test]
fn canon_sum_is_idempotent() {
    let expr = Expr::sum(
        Expr::add(vec![Expr::int(1), Expr::int(2)]),
        SymbolId::new("i"),
        Expr::int(1),
        Expr::int(5),
    );
    let once = canon(&expr).unwrap();
    assert_eq!(canon(&once).unwrap(), once);
    assert_eq!(
        once,
        Expr::sum(Expr::int(3), SymbolId::new("i"), Expr::int(1), Expr::int(5))
    );
}

#[test]
fn canon_matrix_is_elementwise() {
    let expr = Expr::matrix(vec![vec![Expr::add(vec![Expr::int(1), Expr::int(2)])]]);
    assert_eq!(
        canon(&expr).unwrap(),
        Expr::matrix(vec![vec![Expr::int(3)]])
    );
}

#[test]
fn canon_rejects_nested_matrix() {
    let expr = Expr::matrix(vec![vec![matrix_a()]]);
    assert_eq!(
        canon(&expr),
        Err(math_core::Unsupported::OutOfScope("matrix_dim_or_nesting"))
    );
}

#[test]
fn canon_rejects_rel_and_system_cells() {
    let rel = Expr::rel(math_core::ast::RelOp::Eq, Expr::int(1), Expr::int(1));
    let system = Expr::system(vec![rel.clone()]);
    for cell in [rel, system] {
        let expr = Expr::matrix(vec![vec![cell]]);
        assert_eq!(
            canon(&expr),
            Err(math_core::Unsupported::OutOfScope("matrix_dim_or_nesting"))
        );
    }
}

#[test]
fn canon_rejects_non_matrix_determinant() {
    let expr = Expr::det(Expr::int(1));
    assert_eq!(
        canon(&expr),
        Err(math_core::Unsupported::OutOfScope("matrix_dim_or_nesting"))
    );
}

#[test]
fn canon_folds_one_by_one_determinant() {
    let expr = Expr::det(Expr::matrix(vec![vec![Expr::int(7)]]));
    assert_eq!(canon(&expr).unwrap(), Expr::int(7));
}

#[test]
fn canon_rejects_non_square_determinant() {
    let expr = Expr::det(Expr::matrix(vec![vec![Expr::int(1), Expr::int(2)]]));
    assert!(canon(&expr).is_err());
}

#[test]
fn canon_func_call_arguments() {
    let expr = Expr::func_call(
        SymbolId::new("y"),
        1,
        vec![Expr::add(vec![Expr::int(1), Expr::int(2)])],
    );
    assert_eq!(
        canon(&expr).unwrap(),
        Expr::func_call(SymbolId::new("y"), 1, vec![Expr::int(3)])
    );
}

#[test]
fn matrix_mul_preserves_factor_order() {
    let (a, b) = (matrix_a(), matrix_b());
    let forward = canon(&Expr::mul(vec![a.clone(), b.clone()])).unwrap();
    let backward = canon(&Expr::mul(vec![b.clone(), a.clone()])).unwrap();
    assert_eq!(forward, Expr::mul(vec![a.clone(), b.clone()]));
    assert_eq!(backward, Expr::mul(vec![b, a]));
    assert_ne!(forward, backward);
}

#[test]
fn matrix_mul_combines_scalars() {
    let (a, b) = (matrix_a(), matrix_b());
    let expr = Expr::mul(vec![Expr::int(2), a.clone(), Expr::int(3), b.clone()]);
    assert_eq!(canon(&expr).unwrap(), Expr::mul(vec![Expr::int(6), a, b]));
}

#[test]
fn imaginary_powers_fold() {
    let i = Expr::constant(MathConst::I);
    let negative_i = Expr::mul(vec![Expr::int(-1), i.clone()]);
    assert_eq!(
        canon(&Expr::pow(i.clone(), Expr::int(2))).unwrap(),
        Expr::int(-1)
    );
    assert_eq!(
        canon(&Expr::pow(i.clone(), Expr::int(3))).unwrap(),
        negative_i
    );
    assert_eq!(
        canon(&Expr::pow(i.clone(), Expr::int(4))).unwrap(),
        Expr::int(1)
    );
    assert_eq!(
        canon(&Expr::pow(i, Expr::int(-1))).unwrap(),
        Expr::mul(vec![Expr::int(-1), Expr::constant(MathConst::I)])
    );
}

#[test]
fn real_powers_are_unchanged() {
    let expr = Expr::pow(Expr::sym("x"), Expr::int(2));
    assert_eq!(canon(&expr).unwrap(), expr);
}

#[test]
fn opts_analysis_mode_default_and_setter() {
    assert_eq!(Opts::new().analysis_mode(), None);
    assert_eq!(
        Opts::new()
            .with_analysis_mode(AnalysisMode::ConicSection)
            .analysis_mode(),
        Some(AnalysisMode::ConicSection)
    );
}

#[test]
fn opts_area_analysis_conflicts() {
    let conic = Opts::new()
        .with_area_mode(true)
        .with_analysis_mode(AnalysisMode::ConicSection);
    let error = solve(&Expr::sym("x"), &conic).unwrap_err();
    assert_eq!(
        error,
        math_core::Unsupported::OutOfScope("area_conic_conflict")
    );
    let functions = Opts::new()
        .with_area_mode(true)
        .with_analysis_mode(AnalysisMode::FunctionProperties);
    let error = solve(&Expr::sym("x"), &functions).unwrap_err();
    assert_eq!(
        error,
        math_core::Unsupported::OutOfScope("area_m4_conflict")
    );
}

#[test]
fn opts_ode_and_deriv_order_conflict() {
    let opts = Opts::new().with_deriv_order(1);
    let ode = Expr::func_call(SymbolId::new("y"), 0, vec![Expr::int(0)]);
    let error = solve(&ode, &opts).unwrap_err();
    assert_eq!(
        error,
        math_core::Unsupported::OutOfScope("ode_deriv_order_conflict")
    );
}

#[test]
fn opts_deriv_analysis_conflicts() {
    let opts = Opts::new()
        .with_deriv_order(1)
        .with_analysis_mode(AnalysisMode::FunctionProperties);
    let error = solve(&Expr::sym("x"), &opts).unwrap_err();
    assert_eq!(
        error,
        math_core::Unsupported::OutOfScope("deriv_order_m4_conflict")
    );
}

#[test]
fn analysis_modes_report_mismatch_for_unclassified_input() {
    for mode in [
        AnalysisMode::ConicSection,
        AnalysisMode::FunctionProperties,
        AnalysisMode::ComplexPolar,
    ] {
        let opts = Opts::new().with_analysis_mode(mode);
        let error = solve(&Expr::sym("x"), &opts).unwrap_err();
        assert_eq!(
            error,
            math_core::Unsupported::OutOfScope("method_problem_mismatch")
        );
    }
}

#[test]
fn allow_complex_on_unclassified_input_is_mismatch() {
    let opts = Opts::new().with_allow_complex(true);
    let error = solve(&Expr::sym("x"), &opts).unwrap_err();
    assert_eq!(
        error,
        math_core::Unsupported::OutOfScope("method_problem_mismatch")
    );
}

#[test]
fn m4_nodes_report_pending_topics() {
    let cases: [(Expr, &'static str); 3] = [
        (
            Expr::sum(
                Expr::sym("i"),
                SymbolId::new("i"),
                Expr::sym("n"),
                Expr::int(5),
            ),
            "m4_pending: series",
        ),
        (
            Expr::func(FuncKind::Factorial, vec![Expr::sym("x")]),
            "m4_pending: combinatorics",
        ),
        (
            Expr::func_call(SymbolId::new("y"), 0, vec![Expr::int(0)]),
            "m4_pending: ode",
        ),
    ];
    for (expr, reason) in cases {
        let error = solve(&expr, &Opts::new()).unwrap_err();
        assert_eq!(error, math_core::Unsupported::OutOfScope(reason));
    }
}

#[test]
fn standalone_matrix_is_matrix_arith() {
    let solution = solve(&Expr::matrix(vec![vec![Expr::int(2)]]), &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::MatrixArith);
}

#[test]
fn closed_factorial_leaves_pending_gate() {
    let problem = Expr::func(FuncKind::Factorial, vec![Expr::int(5)]);
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::CombinatoricsEval);
}

#[test]
fn m4_node_with_area_reports_conflict() {
    let opts = Opts::new().with_area_mode(true);
    let error = solve(&matrix_a(), &opts).unwrap_err();
    assert_eq!(
        error,
        math_core::Unsupported::OutOfScope("area_m4_conflict")
    );
}
