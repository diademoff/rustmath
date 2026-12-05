//! Independent M4 Part 1 verifier coverage: complex, combinatorics, matrices and vectors.
#![allow(
    clippy::too_many_lines,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

use math_core::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, FuncKind, MathConst, MatrixCheckKind, Obligation,
    RelOp, VerifyFailure,
};
use math_core::verify::fixtures::{
    complex_form, eigen_pair, eigen_result, expression_answer, root, root_set, step,
};
use math_core::verify::{VerificationContext, verify_step};
fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
fn div(numerator: Expr, denominator: Expr) -> Expr {
    mul(vec![numerator, pow(denominator, i(-1))])
}
fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
fn x() -> Expr {
    sym("x")
}
fn lambda() -> Expr {
    sym("lambda")
}
fn ii() -> Expr {
    Expr::constant(MathConst::I)
}
fn pi() -> Expr {
    Expr::constant(MathConst::Pi)
}
fn e() -> Expr {
    Expr::constant(MathConst::E)
}
fn sqrt(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![arg])
}
fn func(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}
fn complex(re: Expr, im: Expr) -> Expr {
    add(vec![re, mul(vec![ii(), im])])
}
fn matrix(rows: Vec<Vec<Expr>>) -> Expr {
    Expr::matrix(rows)
}
fn row(cells: Vec<Expr>) -> Expr {
    matrix(vec![cells])
}
fn column(cells: Vec<Expr>) -> Expr {
    matrix(cells.into_iter().map(|cell| vec![cell]).collect())
}
fn mat2(a: i64, b: i64, c: i64, d: i64) -> Expr {
    matrix(vec![vec![i(a), i(b)], vec![i(c), i(d)]])
}
fn complex_domain() -> Domain {
    let mut domain = Domain::real();
    domain.base_set = BaseSet::Complex;
    domain
}
fn answer(expr: Expr) -> Answer {
    expression_answer(expr)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn check(
    problem: &Expr,
    answer: Option<&Answer>,
    domain: &Domain,
    obligation: Obligation,
    before: Expr,
    after: Expr,
    args: Vec<Expr>,
) -> Option<VerifyFailure> {
    let mut m4_step = step("m4", before, after, obligation);
    m4_step.confidence = Confidence::Proved;
    m4_step.args = args;
    let ctx = VerificationContext {
        original_problem: problem,
        target_var: None,
        target_vars: &[],
        active_domain: domain,
        answer,
    };
    verify_step(&ctx, &m4_step, 0).failure
}

macro_rules! proves {
    ($($name:ident: $problem:expr, $answer:expr, $domain:expr, $obligation:expr, $before:expr, $after:expr, $args:expr;)*) => {
        $(#[test] fn $name() {
            let domain = $domain;
            let expected = $answer;
            assert_eq!(None, check(&$problem, Some(&expected), &domain, $obligation, $before, $after, $args));
        })*
    };
}
macro_rules! rejects {
    ($($name:ident: $problem:expr, $answer:expr, $domain:expr, $obligation:expr, $before:expr, $after:expr, $args:expr, $failure:expr;)*) => {
        $(#[test] fn $name() {
            let domain = $domain;
            let expected = $answer;
            assert_eq!(Some($failure), check(&$problem, Some(&expected), &domain, $obligation, $before, $after, $args));
        })*
    };
}

fn complex_obligation() -> Obligation {
    Obligation::ComplexIdentity { check_polar: false }
}
fn polar_obligation() -> Obligation {
    Obligation::ComplexIdentity { check_polar: true }
}
fn arithmetic_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::Arithmetic,
    }
}
fn det_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::Determinant,
    }
}
fn inverse_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::Inverse,
    }
}
fn rank_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::Rank,
    }
}
fn eigen_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::Eigen,
    }
}
fn dot_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::VectorDot,
    }
}
fn cross_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::VectorCross,
    }
}
fn norm_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::VectorNorm,
    }
}
fn comb_obligation() -> Obligation {
    Obligation::CombinatoricsCheck
}
fn char_poly() -> Expr {
    add(vec![pow(lambda(), i(2)), mul(vec![i(-5), lambda()]), i(6)])
}
fn pair(value: Expr, multiplicity: u8, vectors: Vec<Vec<Expr>>) -> math_core::ast::EigenPair {
    eigen_pair(value, multiplicity, vectors)
}
fn polar_answer(
    rect: Expr,
    modulus: Expr,
    argument: Expr,
    polar: Expr,
    exponential: Expr,
) -> Answer {
    complex_form(rect, modulus, argument, polar, exponential)
}
proves! {
    complex_add: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), add(vec![complex(i(1), i(2)), complex(i(3), i(-4))]), complex(i(4), i(-2)), Vec::new();
    complex_mul: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), mul(vec![complex(i(1), i(2)), complex(i(3), i(-4))]), complex(i(11), i(2)), Vec::new();
    complex_i_square: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), pow(ii(), i(2)), i(-1), Vec::new();
    complex_i_cube: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), pow(ii(), i(3)), neg(ii()), Vec::new();
    complex_division: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), div(complex(i(1), i(2)), complex(i(3), i(-4))), complex(Expr::rat(-1, 5), Expr::rat(2, 5)), Vec::new();
    complex_re: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), func(FuncKind::Re, complex(i(3), i(4))), i(3), Vec::new();
    complex_im: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), func(FuncKind::Im, complex(i(3), i(4))), i(4), Vec::new();
    complex_conj: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), func(FuncKind::Conj, complex(i(3), i(4))), complex(i(3), i(-4)), Vec::new();
    complex_abs: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), func(FuncKind::Abs, complex(i(3), i(4))), i(5), Vec::new();
    complex_power: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), pow(complex(i(1), i(1)), i(2)), complex(i(0), i(2)), Vec::new();
    complex_root_i: eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), root_set(vec![root(ii(), 1), root(neg(ii()), 1)]), complex_domain(), Obligation::Substitution, eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), i(0), Vec::new();
    complex_root_quadratic: eq(add(vec![pow(x(), i(2)), mul(vec![i(2), x()]), i(5)]), i(0)), root_set(vec![root(complex(i(-1), i(2)), 1), root(complex(i(-1), i(-2)), 1)]), complex_domain(), Obligation::Substitution, eq(add(vec![pow(x(), i(2)), mul(vec![i(2), x()]), i(5)]), i(0)), i(0), Vec::new();
    complex_root_isolation: eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), root_set(vec![root(ii(), 1), root(neg(ii()), 1)]), complex_domain(), Obligation::RootIsolation { degree: 2 }, eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), i(0), Vec::new();
}

proves! {
    polar_one_plus_i: eq(x(), x()), polar_answer(complex(i(1), i(1)), sqrt(i(2)), div(pi(), i(4)), mul(vec![sqrt(i(2)), add(vec![func(FuncKind::Cos, div(pi(), i(4))), mul(vec![ii(), func(FuncKind::Sin, div(pi(), i(4)))])])]), mul(vec![sqrt(i(2)), pow(e(), mul(vec![ii(), div(pi(), i(4))]))])), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new();
    polar_positive_real: eq(x(), x()), polar_answer(i(2), i(2), i(0), mul(vec![i(2), add(vec![func(FuncKind::Cos, i(0)), mul(vec![ii(), func(FuncKind::Sin, i(0))])])]), mul(vec![i(2), pow(e(), mul(vec![ii(), i(0)]))])), Domain::real(), polar_obligation(), i(2), i(2), Vec::new();
    polar_negative_real: eq(x(), x()), polar_answer(i(-2), i(2), pi(), mul(vec![i(2), add(vec![func(FuncKind::Cos, pi()), mul(vec![ii(), func(FuncKind::Sin, pi())])])]), mul(vec![i(2), pow(e(), mul(vec![ii(), pi()]))])), Domain::real(), polar_obligation(), i(-2), i(-2), Vec::new();
    polar_negative_i: eq(x(), x()), polar_answer(neg(ii()), i(1), mul(vec![Expr::rat(-1, 2), pi()]), mul(vec![i(1), add(vec![func(FuncKind::Cos, mul(vec![Expr::rat(-1, 2), pi()])), mul(vec![ii(), func(FuncKind::Sin, mul(vec![Expr::rat(-1, 2), pi()]))])])]), mul(vec![i(1), pow(e(), mul(vec![ii(), mul(vec![Expr::rat(-1, 2), pi()])]))])), Domain::real(), polar_obligation(), neg(ii()), neg(ii()), Vec::new();
}

rejects! {
    complex_bad_i_square: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), pow(ii(), i(2)), i(1), Vec::new(), VerifyFailure::ComplexMismatch;
    complex_bad_sign: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), add(vec![complex(i(1), i(2)), complex(i(3), i(-4))]), complex(i(4), i(2)), Vec::new(), VerifyFailure::ComplexMismatch;
    complex_bad_conj: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), func(FuncKind::Conj, complex(i(3), i(4))), complex(i(3), i(4)), Vec::new(), VerifyFailure::ComplexMismatch;
    complex_bad_abs: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), func(FuncKind::Abs, complex(i(3), i(4))), i(6), Vec::new(), VerifyFailure::ComplexMismatch;
    complex_zero_division: eq(x(), x()), answer(i(0)), Domain::real(), complex_obligation(), div(complex(i(1), i(2)), i(0)), i(0), Vec::new(), VerifyFailure::ComplexMismatch;
    complex_bad_root: eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), root_set(vec![root(i(1), 1)]), complex_domain(), Obligation::Substitution, eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), i(0), Vec::new(), VerifyFailure::InvalidRoot(i(1));
    complex_forged_root_isolation: eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), root_set(vec![root(ii(), 1)]), complex_domain(), Obligation::RootIsolation { degree: 2 }, eq(add(vec![pow(x(), i(2)), i(1)]), i(0)), i(0), Vec::new(), VerifyFailure::VietaMismatch;
    polar_bad_modulus: eq(x(), x()), polar_answer(complex(i(1), i(1)), i(2), div(pi(), i(4)), complex(i(1), i(1)), complex(i(1), i(1))), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new(), VerifyFailure::ComplexMismatch;
    polar_bad_argument: eq(x(), x()), polar_answer(complex(i(1), i(1)), sqrt(i(2)), neg(div(pi(), i(4))), complex(i(1), i(1)), complex(i(1), i(1))), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new(), VerifyFailure::ComplexMismatch;
    polar_argument_out_of_range: eq(x(), x()), polar_answer(complex(i(1), i(1)), sqrt(i(2)), mul(vec![Expr::rat(5, 4), pi()]), complex(i(1), i(1)), complex(i(1), i(1))), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new(), VerifyFailure::ComplexMismatch;
    polar_bad_rectangular: eq(x(), x()), polar_answer(complex(i(2), i(2)), sqrt(i(2)), div(pi(), i(4)), complex(i(1), i(1)), complex(i(1), i(1))), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new(), VerifyFailure::ComplexMismatch;
    polar_bad_polar: eq(x(), x()), polar_answer(complex(i(1), i(1)), sqrt(i(2)), div(pi(), i(4)), complex(i(1), i(-1)), complex(i(1), i(1))), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new(), VerifyFailure::ComplexMismatch;
    polar_bad_exponential: eq(x(), x()), polar_answer(complex(i(1), i(1)), sqrt(i(2)), div(pi(), i(4)), complex(i(1), i(1)), complex(i(2), i(2))), Domain::real(), polar_obligation(), complex(i(1), i(1)), complex(i(1), i(1)), Vec::new(), VerifyFailure::ComplexMismatch;
}

proves! {
    comb_factorial: eq(x(), x()), answer(i(120)), Domain::real(), comb_obligation(), func(FuncKind::Factorial, i(5)), i(120), Vec::new();
    comb_zero_factorial: eq(x(), x()), answer(i(1)), Domain::real(), comb_obligation(), func(FuncKind::Factorial, i(0)), i(1), Vec::new();
    comb_factorial_eight: eq(x(), x()), answer(i(40320)), Domain::real(), comb_obligation(), func(FuncKind::Factorial, i(8)), i(40320), Vec::new();
    comb_choose: eq(x(), x()), answer(i(120)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Choose, vec![i(10), i(3)]), i(120), Vec::new();
    comb_choose_zero: eq(x(), x()), answer(i(1)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Choose, vec![i(10), i(0)]), i(1), Vec::new();
    comb_choose_over: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Choose, vec![i(3), i(5)]), i(0), Vec::new();
    comb_perm: eq(x(), x()), answer(i(720)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Perm, vec![i(10), i(3)]), i(720), Vec::new();
    comb_perm_over: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Perm, vec![i(3), i(5)]), i(0), Vec::new();
    comb_choose_large: eq(x(), x()), answer(i(500)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Choose, vec![i(500), i(1)]), i(500), Vec::new();
    binomial_square: eq(x(), x()), answer(add(vec![pow(x(), i(2)), mul(vec![i(2), x()]), i(1)])), Domain::real(), comb_obligation(), pow(add(vec![x(), i(1)]), i(2)), add(vec![pow(x(), i(2)), mul(vec![i(2), x()]), i(1)]), Vec::new();
    binomial_cube: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), pow(add(vec![x(), sym("y")]), i(3)), add(vec![pow(x(), i(3)), mul(vec![i(3), pow(x(), i(2)), sym("y")]), mul(vec![i(3), x(), pow(sym("y"), i(2))]), pow(sym("y"), i(3))]), Vec::new();
    binomial_fourth: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), pow(add(vec![x(), i(2)]), i(4)), add(vec![pow(x(), i(4)), mul(vec![i(8), pow(x(), i(3))]), mul(vec![i(24), pow(x(), i(2))]), mul(vec![i(32), x()]), i(16)]), Vec::new();
}

rejects! {
    comb_bad_factorial: eq(x(), x()), answer(i(121)), Domain::real(), comb_obligation(), func(FuncKind::Factorial, i(5)), i(121), Vec::new(), VerifyFailure::CombinatoricsMismatch;
    comb_bad_choose: eq(x(), x()), answer(i(119)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Choose, vec![i(10), i(3)]), i(119), Vec::new(), VerifyFailure::CombinatoricsMismatch;
    comb_bad_perm: eq(x(), x()), answer(i(719)), Domain::real(), comb_obligation(), Expr::func(FuncKind::Perm, vec![i(10), i(3)]), i(719), Vec::new(), VerifyFailure::CombinatoricsMismatch;
    comb_factorial_budget: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), func(FuncKind::Factorial, i(501)), i(0), Vec::new(), VerifyFailure::BudgetExceeded("combinatorics_budget");
    comb_negative_factorial: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), func(FuncKind::Factorial, i(-1)), i(0), Vec::new(), VerifyFailure::CombinatoricsMismatch;
    comb_bad_binomial: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), pow(add(vec![x(), i(1)]), i(2)), add(vec![pow(x(), i(2)), mul(vec![i(3), x()]), i(1)]), Vec::new(), VerifyFailure::CombinatoricsMismatch;
    comb_bad_binomial_cube: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), pow(add(vec![x(), i(1)]), i(3)), add(vec![pow(x(), i(3)), mul(vec![i(2), pow(x(), i(2))]), mul(vec![i(2), x()]), i(1)]), Vec::new(), VerifyFailure::CombinatoricsMismatch;
    comb_binomial_budget: eq(x(), x()), answer(i(0)), Domain::real(), comb_obligation(), pow(add(vec![x(), i(1)]), i(17)), i(0), Vec::new(), VerifyFailure::BudgetExceeded("combinatorics_budget");
}

fn a() -> Expr {
    mat2(1, 2, 3, 4)
}
fn b() -> Expr {
    mat2(5, 6, 7, 8)
}
fn identity2() -> Expr {
    mat2(1, 0, 0, 1)
}
fn inverse_a() -> Expr {
    matrix(vec![
        vec![i(-2), i(1)],
        vec![Expr::rat(3, 2), Expr::rat(-1, 2)],
    ])
}
fn vec3(values: (i64, i64, i64)) -> Expr {
    row(vec![i(values.0), i(values.1), i(values.2)])
}
fn vector_columns(values: (i64, i64, i64)) -> Expr {
    column(vec![i(values.0), i(values.1), i(values.2)])
}
fn dot_answer() -> Answer {
    answer(i(32))
}
fn cross_answer() -> Answer {
    answer(column(vec![i(-3), i(6), i(-3)]))
}
fn norm_answer() -> Answer {
    answer(i(5))
}
fn diag_eigen() -> Answer {
    eigen_result(
        char_poly(),
        vec![
            pair(i(2), 1, vec![vec![i(1), i(0)]]),
            pair(i(3), 1, vec![vec![i(0), i(1)]]),
        ],
    )
}
fn triangular_eigen() -> Answer {
    eigen_result(
        char_poly(),
        vec![
            pair(i(2), 1, vec![vec![i(1), i(0)]]),
            pair(i(3), 1, vec![vec![i(1), i(1)]]),
        ],
    )
}

proves! {
    matrix_add: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), add(vec![a(), b()]), matrix(vec![vec![i(6), i(8)], vec![i(10), i(12)]]), Vec::new();
    matrix_sub: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), add(vec![a(), neg(b())]), matrix(vec![vec![i(-4), i(-4)], vec![i(-4), i(-4)]]), Vec::new();
    matrix_scale: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), mul(vec![i(2), a()]), matrix(vec![vec![i(2), i(4)], vec![i(6), i(8)]]), Vec::new();
    matrix_product: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), mul(vec![a(), b()]), matrix(vec![vec![i(19), i(22)], vec![i(43), i(50)]]), Vec::new();
    matrix_square: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), pow(a(), i(2)), matrix(vec![vec![i(7), i(10)], vec![i(15), i(22)]]), Vec::new();
    matrix_cube: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), pow(a(), i(3)), matrix(vec![vec![i(37), i(54)], vec![i(81), i(118)]]), Vec::new();
    matrix_det_2x2: a(), answer(i(-2)), Domain::real(), det_obligation(), Expr::det(a()), i(-2), Vec::new();
    matrix_det_3x3: matrix(vec![vec![i(1), i(2), i(3)], vec![i(4), i(5), i(6)], vec![i(7), i(8), i(10)]]), answer(i(-3)), Domain::real(), det_obligation(), Expr::det(matrix(vec![vec![i(1), i(2), i(3)], vec![i(4), i(5), i(6)], vec![i(7), i(8), i(10)]])), i(-3), Vec::new();
    matrix_det_identity: identity2(), answer(i(1)), Domain::real(), det_obligation(), Expr::det(identity2()), i(1), Vec::new();
    matrix_inverse: a(), answer(inverse_a()), Domain::real(), inverse_obligation(), a(), inverse_a(), vec![a(), inverse_a()];
    matrix_rank_full: a(), answer(i(2)), Domain::real(), rank_obligation(), a(), i(2), Vec::new();
    matrix_rank_deficient: mat2(1, 2, 2, 4), answer(i(1)), Domain::real(), rank_obligation(), mat2(1, 2, 2, 4), i(1), Vec::new();
    matrix_rank_zero: mat2(0, 0, 0, 0), answer(i(0)), Domain::real(), rank_obligation(), mat2(0, 0, 0, 0), i(0), Vec::new();
    eigen_diagonal: mat2(2, 0, 0, 3), diag_eigen(), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new();
    eigen_triangular: mat2(2, 1, 0, 3), triangular_eigen(), Domain::real(), eigen_obligation(), mat2(2, 1, 0, 3), Expr::matrix(vec![]), Vec::new();
    vector_dot: row(vec![i(1), i(2), i(3)]), dot_answer(), Domain::real(), dot_obligation(), vec3((1, 2, 3)), i(32), vec![vec3((1, 2, 3)), vec3((4, 5, 6))];
    vector_dot_columns: column(vec![i(1), i(2), i(3)]), dot_answer(), Domain::real(), dot_obligation(), vector_columns((1, 2, 3)), i(32), vec![vector_columns((1, 2, 3)), vector_columns((4, 5, 6))];
    vector_cross: vec3((1, 2, 3)), cross_answer(), Domain::real(), cross_obligation(), vec3((1, 2, 3)), column(vec![i(-3), i(6), i(-3)]), vec![vec3((1, 2, 3)), vec3((4, 5, 6))];
    vector_norm: row(vec![i(3), i(4)]), norm_answer(), Domain::real(), norm_obligation(), row(vec![i(3), i(4)]), i(5), Vec::new();
    vector_norm_sqrt: row(vec![i(1), i(1)]), answer(sqrt(i(2))), Domain::real(), norm_obligation(), row(vec![i(1), i(1)]), sqrt(i(2)), Vec::new();
}

rejects! {
    matrix_bad_product_order: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), mul(vec![a(), b()]), mul(vec![b(), a()]), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_bad_add: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), add(vec![a(), b()]), matrix(vec![vec![i(6), i(8)], vec![i(10), i(11)]]), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_bad_square: a(), answer(i(0)), Domain::real(), arithmetic_obligation(), pow(a(), i(2)), mat2(7, 10, 15, 21), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_bad_det: a(), answer(i(2)), Domain::real(), det_obligation(), Expr::det(a()), i(2), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_bad_inverse: a(), answer(identity2()), Domain::real(), inverse_obligation(), a(), identity2(), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_singular_inverse: mat2(1, 2, 2, 4), answer(identity2()), Domain::real(), inverse_obligation(), mat2(1, 2, 2, 4), identity2(), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_bad_rank: a(), answer(i(1)), Domain::real(), rank_obligation(), a(), i(1), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_bad_rank_zero: a(), answer(i(0)), Domain::real(), rank_obligation(), a(), i(0), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_nonrectangular: matrix(vec![vec![i(1), i(2)], vec![i(3)]]), answer(i(0)), Domain::real(), arithmetic_obligation(), matrix(vec![vec![i(1), i(2)], vec![i(3)]]), matrix(vec![vec![i(1), i(2)], vec![i(3)]]), Vec::new(), VerifyFailure::MatrixMismatch;
    matrix_oversized: matrix(vec![vec![i(0); 6]; 6]), answer(i(0)), Domain::real(), arithmetic_obligation(), matrix(vec![vec![i(0); 6]; 6]), matrix(vec![vec![i(0); 6]; 6]), Vec::new(), VerifyFailure::BudgetExceeded("MAX_MATRIX_DIM");
    eigen_bad_char_poly: mat2(2, 0, 0, 3), eigen_result(add(vec![pow(lambda(), i(2)), i(6)]), vec![pair(i(2), 1, vec![vec![i(1), i(0)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
    eigen_bad_value: mat2(2, 0, 0, 3), eigen_result(char_poly(), vec![pair(i(4), 1, vec![vec![i(1), i(0)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
    eigen_zero_vector: mat2(2, 0, 0, 3), eigen_result(char_poly(), vec![pair(i(2), 1, vec![vec![i(0), i(0)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
    eigen_unnormalized: mat2(2, 0, 0, 3), eigen_result(char_poly(), vec![pair(i(2), 1, vec![vec![i(2), i(0)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
    eigen_wrong_vector: mat2(2, 0, 0, 3), eigen_result(char_poly(), vec![pair(i(2), 1, vec![vec![i(0), i(1)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
    eigen_unsorted: mat2(2, 0, 0, 3), eigen_result(char_poly(), vec![pair(i(3), 1, vec![vec![i(0), i(1)]]), pair(i(2), 1, vec![vec![i(1), i(0)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
    eigen_dependent: mat2(2, 0, 0, 3), eigen_result(char_poly(), vec![pair(i(2), 2, vec![vec![i(1), i(0)], vec![i(1), i(0)]])]), Domain::real(), eigen_obligation(), mat2(2, 0, 0, 3), Expr::matrix(vec![]), Vec::new(), VerifyFailure::MatrixMismatch;
}
