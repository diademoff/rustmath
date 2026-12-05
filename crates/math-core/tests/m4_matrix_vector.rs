//! M4-07 end-to-end matrix and vector coverage through `solve` and `verify`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Expr, FuncKind, MathConst, MethodId, Opts, Solution, Unsupported,
};
use math_core::canon::canon;
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}

fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(i).collect())
            .collect(),
    )
}

fn left(vector: Vec<i64>) -> Expr {
    Expr::matrix(vec![vector.into_iter().map(i).collect()])
}

fn column(vector: Vec<i64>) -> Expr {
    Expr::matrix(vector.into_iter().map(|value| vec![i(value)]).collect())
}

fn diag(values: &[i64]) -> Expr {
    let size = values.len();
    Expr::matrix(
        (0..size)
            .map(|row| {
                (0..size)
                    .map(|cell| i(if row == cell { values[row] } else { 0 }))
                    .collect()
            })
            .collect(),
    )
}

fn norm(value: Expr) -> Expr {
    canon(&value).unwrap()
}

fn solved(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed());
    assert_eq!(solution.confidence, Confidence::Proved);
    solution
}

fn answer_expr(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        _ => panic!("expected expression answer"),
    }
}

fn eigenvalues(solution: &Solution) -> Vec<Expr> {
    match &solution.answer {
        Answer::Eigen(result) => result
            .pairs
            .iter()
            .map(|pair| pair.eigenvalue.clone())
            .collect(),
        _ => panic!("expected eigen answer"),
    }
}

fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}

macro_rules! expression_cases {
    ($($name:ident: $method:expr, $problem:expr, $opts:expr, $expected:expr;)*) => {
        $(#[test]
        fn $name() {
            let solution = solved(&$problem, &$opts);
            assert_eq!(solution.method, $method);
            assert_eq!(norm(answer_expr(&solution)), norm($expected));
        })*
    };
}

macro_rules! eigen_cases {
    ($($name:ident: $problem:expr, $opts:expr, $expected:expr;)*) => {
        $(#[test]
        fn $name() {
            let solution = solved(&$problem, &$opts);
            assert_eq!(solution.method, MethodId::MatrixEigen);
            let mut actual = eigenvalues(&solution);
            let mut expected = $expected;
            actual.sort();
            expected.sort();
            assert_eq!(actual, expected);
        })*
    };
}

macro_rules! error_cases {
    ($($name:ident: $problem:expr, $opts:expr, $expected:expr;)*) => {
        $(#[test]
        fn $name() {
            assert_eq!(solve(&$problem, &$opts).unwrap_err(), $expected);
        })*
    };
}

fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![i(value)])
}

expression_cases! {
    arith_1x1: MethodId::MatrixArith,
        Expr::mul(vec![i(1), mat(vec![vec![2]])]), Opts::new(), mat(vec![vec![2]]);
    arith_2x2_add: MethodId::MatrixArith,
        Expr::add(vec![mat(vec![vec![1, 2], vec![3, 4]]), mat(vec![vec![5, 6], vec![7, 8]])]),
        Opts::new(), mat(vec![vec![6, 8], vec![10, 12]]);
    arith_3x3_add: MethodId::MatrixArith,
        Expr::add(vec![diag(&[1, 2, 3]), diag(&[4, 5, 6])]), Opts::new(), diag(&[5, 7, 9]);
    arith_5x5_add: MethodId::MatrixArith,
        Expr::add(vec![diag(&[1, 2, 3, 4, 5]), diag(&[5, 4, 3, 2, 1])]),
        Opts::new(), diag(&[6, 6, 6, 6, 6]);
    arith_scale: MethodId::MatrixArith,
        Expr::mul(vec![i(3), mat(vec![vec![1, 2], vec![3, 4]])]),
        Opts::new(), mat(vec![vec![3, 6], vec![9, 12]]);
    arith_product: MethodId::MatrixArith,
        Expr::mul(vec![mat(vec![vec![1, 2], vec![3, 4]]), mat(vec![vec![5, 6], vec![7, 8]])]),
        Opts::new(), mat(vec![vec![19, 22], vec![43, 50]]);
    arith_rect_product: MethodId::MatrixArith,
        Expr::mul(vec![mat(vec![vec![1, 2, 3]]), mat(vec![vec![4], vec![5], vec![6]])]),
        Opts::new(), mat(vec![vec![32]]);
    arith_5x5_product: MethodId::MatrixArith,
        Expr::mul(vec![diag(&[1, 2, 3, 4, 5]), diag(&[1, 1, 2, 2, 3])]),
        Opts::new(), diag(&[1, 2, 6, 8, 15]);
    arith_power_zero: MethodId::MatrixArith,
        Expr::pow(mat(vec![vec![1, 2], vec![3, 4]]), i(0)), Opts::new(), diag(&[1, 1]);
    arith_power_three: MethodId::MatrixArith,
        Expr::pow(mat(vec![vec![1, 2], vec![3, 4]]), i(3)),
        Opts::new(), mat(vec![vec![37, 54], vec![81, 118]]);
    arith_power_five: MethodId::MatrixArith,
        Expr::pow(diag(&[1, 2, 3, 4, 5]), i(2)), Opts::new(), diag(&[1, 4, 9, 16, 25]);
    det_1x1: MethodId::MatrixDet, Expr::det(mat(vec![vec![7]])), Opts::new(), i(7);
    det_2x2: MethodId::MatrixDet, Expr::det(mat(vec![vec![1, 2], vec![3, 4]])), Opts::new(), i(-2);
    det_3x3: MethodId::MatrixDet,
        Expr::det(mat(vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 10]])), Opts::new(), i(-3);
    det_4x4: MethodId::MatrixDet,
        Expr::det(mat(vec![vec![1, 0, 0, 0], vec![0, 2, 0, 0], vec![0, 0, 3, 0], vec![0, 0, 0, 4]])),
        Opts::new(), i(24);
    det_5x5: MethodId::MatrixDet, Expr::det(diag(&[1, 2, 3, 4, 5])), Opts::new(), i(120);
    det_identity: MethodId::MatrixDet, Expr::det(diag(&[1, 1, 1])), Opts::new(), i(1);
    det_singular: MethodId::MatrixDet,
        Expr::det(mat(vec![vec![1, 2], vec![2, 4]])), Opts::new(), i(0);
    det_forced: MethodId::MatrixDet,
        mat(vec![vec![2, 1], vec![1, 3]]), forced(MethodId::MatrixDet), i(5);
    inv_1x1: MethodId::MatrixInverse,
        mat(vec![vec![4]]), forced(MethodId::MatrixInverse),
        Expr::matrix(vec![vec![Expr::rat(1, 4)]]);
    inv_2x2: MethodId::MatrixInverse,
        mat(vec![vec![1, 2], vec![3, 4]]), forced(MethodId::MatrixInverse),
        Expr::matrix(vec![vec![i(-2), i(1)], vec![Expr::rat(3, 2), Expr::rat(-1, 2)]]);
    inv_3x3_diagonal: MethodId::MatrixInverse,
        diag(&[1, 2, 4]), forced(MethodId::MatrixInverse),
        Expr::matrix(vec![
            vec![i(1), i(0), i(0)],
            vec![i(0), Expr::rat(1, 2), i(0)],
            vec![i(0), i(0), Expr::rat(1, 4)],
        ]);
    inv_4x4_diagonal: MethodId::MatrixInverse,
        diag(&[1, 1, 2, 2]), forced(MethodId::MatrixInverse),
        Expr::matrix(vec![
            vec![i(1), i(0), i(0), i(0)],
            vec![i(0), i(1), i(0), i(0)],
            vec![i(0), i(0), Expr::rat(1, 2), i(0)],
            vec![i(0), i(0), i(0), Expr::rat(1, 2)],
        ]);
    inv_5x5_identity: MethodId::MatrixInverse,
        diag(&[1, 1, 1, 1, 1]), forced(MethodId::MatrixInverse), diag(&[1, 1, 1, 1, 1]);
    inv_neg_power: MethodId::MatrixInverse,
        Expr::pow(mat(vec![vec![2, 0], vec![0, 4]]), i(-1)), Opts::new(),
        Expr::matrix(vec![vec![Expr::rat(1, 2), i(0)], vec![i(0), Expr::rat(1, 4)]]);
    rank_zero: MethodId::MatrixRank,
        mat(vec![vec![0, 0], vec![0, 0]]), forced(MethodId::MatrixRank), i(0);
    rank_identity: MethodId::MatrixRank,
        diag(&[1, 1, 1]), forced(MethodId::MatrixRank), i(3);
    rank_deficient: MethodId::MatrixRank,
        mat(vec![vec![1, 2], vec![2, 4]]), forced(MethodId::MatrixRank), i(1);
    rank_rectangular: MethodId::MatrixRank,
        mat(vec![vec![1, 2, 3], vec![0, 1, 4]]), forced(MethodId::MatrixRank), i(2);
    rank_5x5: MethodId::MatrixRank,
        mat(vec![
            vec![1, 2, 3, 4, 5],
            vec![0, 1, 2, 3, 4],
            vec![0, 0, 1, 2, 3],
            vec![0, 0, 0, 1, 2],
            vec![0, 0, 0, 0, 0],
        ]), forced(MethodId::MatrixRank), i(4);
    dot_2d: MethodId::VectorOps,
        Expr::mul(vec![left(vec![1, 2]), left(vec![3, 4])]), forced(MethodId::VectorOps), i(11);
    dot_4d: MethodId::VectorOps,
        Expr::mul(vec![left(vec![1, 2, 3, 4]), left(vec![2, 3, 4, 5])]),
        forced(MethodId::VectorOps), i(40);
    dot_5d: MethodId::VectorOps,
        Expr::mul(vec![left(vec![1, 1, 1, 1, 1]), left(vec![1, 2, 3, 4, 5])]),
        forced(MethodId::VectorOps), i(15);
    dot_columns: MethodId::VectorOps,
        Expr::mul(vec![column(vec![1, 2]), column(vec![5, 6])]),
        forced(MethodId::VectorOps), i(17);
    dot_stacked: MethodId::VectorOps,
        mat(vec![vec![1, 2, 3], vec![4, 5, 6]]), forced(MethodId::VectorOps), i(32);
    cross_standard: MethodId::VectorOps,
        Expr::mul(vec![left(vec![1, 2, 3]), left(vec![4, 5, 6])]),
        forced(MethodId::VectorOps), column(vec![-3, 6, -3]);
    cross_basis: MethodId::VectorOps,
        Expr::mul(vec![left(vec![1, 0, 0]), left(vec![0, 1, 0])]),
        forced(MethodId::VectorOps), column(vec![0, 0, 1]);
    cross_negative: MethodId::VectorOps,
        Expr::mul(vec![left(vec![0, 1, 0]), left(vec![1, 0, 0])]),
        forced(MethodId::VectorOps), column(vec![0, 0, -1]);
    norm_2d: MethodId::VectorOps,
        Expr::func(FuncKind::Abs, vec![left(vec![3, 4])]), Opts::new(), i(5);
    norm_3d: MethodId::VectorOps,
        Expr::func(FuncKind::Abs, vec![left(vec![1, 2, 2])]), Opts::new(), i(3);
    norm_surd: MethodId::VectorOps,
        Expr::func(FuncKind::Abs, vec![left(vec![1, 1])]), Opts::new(), sqrt(2);
    norm_column: MethodId::VectorOps,
        Expr::func(FuncKind::Abs, vec![column(vec![0, 5])]), Opts::new(), i(5);
    norm_forced: MethodId::VectorOps,
        left(vec![6, 8]), forced(MethodId::VectorOps), i(10);
    norm_5d: MethodId::VectorOps,
        Expr::func(FuncKind::Abs, vec![left(vec![1, 1, 1, 1, 2])]), Opts::new(),
        Expr::mul(vec![i(2), sqrt(2)]);
}

eigen_cases! {
    eigen_1x1: mat(vec![vec![4]]), forced(MethodId::MatrixEigen), vec![i(4)];
    eigen_diagonal_2x2: mat(vec![vec![2, 0], vec![0, 3]]),
        forced(MethodId::MatrixEigen), vec![i(2), i(3)];
    eigen_triangular_2x2: mat(vec![vec![2, 1], vec![0, 3]]),
        forced(MethodId::MatrixEigen), vec![i(2), i(3)];
    eigen_symmetric_2x2: mat(vec![vec![2, 1], vec![1, 2]]),
        forced(MethodId::MatrixEigen), vec![i(1), i(3)];
    eigen_surd_2x2: mat(vec![vec![0, 2], vec![1, 0]]),
        forced(MethodId::MatrixEigen), vec![Expr::mul(vec![i(-1), sqrt(2)]), sqrt(2)];
    eigen_repeated: mat(vec![vec![2, 0], vec![0, 2]]),
        forced(MethodId::MatrixEigen), vec![i(2)];
    eigen_defective: mat(vec![vec![2, 1], vec![0, 2]]),
        forced(MethodId::MatrixEigen), vec![i(2)];
    eigen_diagonal_3x3: diag(&[1, 2, 3]),
        forced(MethodId::MatrixEigen), vec![i(1), i(2), i(3)];
    eigen_triangular_3x3: mat(vec![vec![1, 2, 3], vec![0, 4, 5], vec![0, 0, 6]]),
        forced(MethodId::MatrixEigen), vec![i(1), i(4), i(6)];
    eigen_mixed_3x3: mat(vec![vec![2, 0, 0], vec![1, 3, 0], vec![0, 0, 4]]),
        forced(MethodId::MatrixEigen), vec![i(2), i(3), i(4)];
    eigen_triangular_5x5: mat(vec![
        vec![1, 1, 0, 0, 0],
        vec![0, 2, 1, 0, 0],
        vec![0, 0, 3, 1, 0],
        vec![0, 0, 0, 4, 1],
        vec![0, 0, 0, 0, 5],
    ]), forced(MethodId::MatrixEigen), vec![i(1), i(2), i(3), i(4), i(5)];
    eigen_complex_2x2: mat(vec![vec![0, -1], vec![1, 0]]),
        Opts::new().with_allow_complex(true).with_method(MethodId::MatrixEigen),
        vec![Expr::mul(vec![i(-1), Expr::constant(MathConst::I)]), Expr::constant(MathConst::I)];
    eigen_complex_3x3: mat(vec![vec![1, 0, 0], vec![0, 0, -1], vec![0, 1, 0]]),
        Opts::new().with_allow_complex(true).with_method(MethodId::MatrixEigen),
        vec![i(1), Expr::mul(vec![i(-1), Expr::constant(MathConst::I)]), Expr::constant(MathConst::I)];
}

error_cases! {
    eigen_irreducible_cubic: mat(vec![vec![0, 0, 2], vec![1, 0, 0], vec![0, 1, 0]]),
        forced(MethodId::MatrixEigen), Unsupported::OutOfScope("eigen_irreducible_charpoly_deg_gt_2");
    inverse_singular: mat(vec![vec![1, 2], vec![2, 4]]),
        forced(MethodId::MatrixInverse), Unsupported::OutOfScope("singular_matrix");
    arith_dimension_mismatch: Expr::add(vec![mat(vec![vec![1, 2]]), mat(vec![vec![1, 2], vec![3, 4]])]),
        Opts::new(), Unsupported::OutOfScope("matrix_dim_or_nesting");
    arith_oversized: Expr::add(vec![mat(vec![vec![0; 6]; 6]), mat(vec![vec![0; 6]; 6])]),
        Opts::new(), Unsupported::OutOfScope("matrix_dim_or_nesting");
    det_non_square: Expr::det(mat(vec![vec![1, 2, 3], vec![4, 5, 6]])),
        Opts::new(), Unsupported::OutOfScope("matrix_dim_or_nesting");
    inverse_non_square: mat(vec![vec![1, 2, 3], vec![4, 5, 6]]),
        forced(MethodId::MatrixInverse), Unsupported::OutOfScope("matrix_dim_or_nesting");
    vector_too_short: left(vec![1]), forced(MethodId::VectorOps),
        Unsupported::OutOfScope("matrix_dim_or_nesting");
}

#[test]
fn non_commutative_product_order() {
    let a = mat(vec![vec![1, 2], vec![3, 4]]);
    let b = mat(vec![vec![5, 6], vec![7, 8]]);
    let forward = solved(&Expr::mul(vec![a.clone(), b.clone()]), &Opts::new());
    let backward = solved(&Expr::mul(vec![b, a]), &Opts::new());
    assert_eq!(
        norm(answer_expr(&forward)),
        mat(vec![vec![19, 22], vec![43, 50]])
    );
    assert_eq!(
        norm(answer_expr(&backward)),
        mat(vec![vec![23, 34], vec![31, 46]])
    );
    assert_ne!(answer_expr(&forward), answer_expr(&backward));
}

#[test]
fn inverse_multiplies_to_identity() {
    let matrix = mat(vec![vec![2, 1], vec![1, 1]]);
    let solution = solved(&matrix, &forced(MethodId::MatrixInverse));
    let inverse = answer_expr(&solution);
    let product = solved(&Expr::mul(vec![matrix, inverse]), &Opts::new());
    assert_eq!(norm(answer_expr(&product)), diag(&[1, 1]));
}

#[test]
fn eigen_vectors_are_normalized() {
    let solution = solved(
        &mat(vec![vec![2, 1], vec![0, 3]]),
        &forced(MethodId::MatrixEigen),
    );
    let Answer::Eigen(result) = &solution.answer else {
        panic!("expected eigen answer");
    };
    for pair in &result.pairs {
        for vector in &pair.eigenvectors {
            assert_eq!(vector.first(), Some(&i(1)));
        }
    }
}

#[test]
fn complex_eigenvalue_uses_quadratic_factor() {
    let solution = solved(
        &mat(vec![vec![0, -1], vec![1, 0]]),
        &Opts::new()
            .with_allow_complex(true)
            .with_method(MethodId::MatrixEigen),
    );
    let mut actual = eigenvalues(&solution);
    let mut expected = vec![
        Expr::mul(vec![i(-1), Expr::constant(MathConst::I)]),
        Expr::constant(MathConst::I),
    ];
    actual.sort();
    expected.sort();
    assert_eq!(actual, expected);
}
