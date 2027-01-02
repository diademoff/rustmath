use math_cert::CertError;
use math_cert::linear::{
    Limits, Mode, Op, Program, Term, VERSION,
    matrix::{self, Certificate, Operation, Report, Request, Witness},
};

fn num(q: &str) -> Term {
    Term::Number { decimal: q.into() }
}
fn apply(op: Op, args: &[u32]) -> Term {
    Term::Apply {
        op,
        args: args.to_vec(),
    }
}
fn row_strings(xs: &[&str]) -> Vec<String> {
    xs.iter().map(|s| (*s).to_owned()).collect()
}
fn mat_program(rows: &[&[&str]]) -> Program {
    let mut terms = Vec::new();
    let mut row_ids = Vec::new();
    for r in rows {
        let mut cell_ids = Vec::new();
        for &cell in *r {
            let id = terms.len() as u32;
            terms.push(num(cell));
            cell_ids.push(id);
        }
        let rid = terms.len() as u32;
        terms.push(apply(Op::List, &cell_ids));
        row_ids.push(rid);
    }
    terms.push(apply(Op::Matrix, &row_ids));
    Program { terms }
}

#[test]
fn inverse_and_product_residuals_reject_any_tampered_entry() {
    let a = mat_program(&[&["2", "1"], &["1", "1"]]);
    let cert = Certificate {
        version: VERSION,
        request: Request {
            mode: Mode::School,
            operation: Operation::Inverse { matrix: a.clone() },
        },
        report: Report::Inverse {
            matrix: vec![row_strings(&["1", "-1"]), row_strings(&["-1", "2"])],
        },
        witness: Witness::Residual,
    };
    assert!(matrix::verify(&cert.request, &cert, Limits::default()).is_ok());

    let mut bad = cert.clone();
    bad.report = Report::Inverse {
        matrix: vec![row_strings(&["1", "-1"]), row_strings(&["-1", "3"])],
    };
    assert_eq!(
        matrix::verify(&bad.request, &bad, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );

    let b = mat_program(&[&["3", "0"], &["0", "2"]]);
    let prod = Certificate {
        version: VERSION,
        request: Request {
            mode: Mode::School,
            operation: Operation::Product { left: a, right: b },
        },
        report: Report::Product {
            matrix: vec![row_strings(&["6", "2"]), row_strings(&["3", "2"])],
        },
        witness: Witness::Residual,
    };
    assert!(matrix::verify(&prod.request, &prod, Limits::default()).is_ok());
    let mut bad_prod = prod.clone();
    bad_prod.report = Report::Product {
        matrix: vec![row_strings(&["6", "2"]), row_strings(&["3", "1"])],
    };
    assert_eq!(
        matrix::verify(&bad_prod.request, &bad_prod, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn singular_kernel_rejects_zero_and_bad_witnesses() {
    let sing = mat_program(&[&["1", "2"], &["2", "4"]]);
    let ok_sing = Certificate {
        version: VERSION,
        request: Request {
            mode: Mode::School,
            operation: Operation::Inverse { matrix: sing },
        },
        report: Report::Singular,
        witness: Witness::Kernel {
            vector: row_strings(&["-2", "1"]),
        },
    };
    assert!(matrix::verify(&ok_sing.request, &ok_sing, Limits::default()).is_ok());

    let mut zero_kernel = ok_sing.clone();
    zero_kernel.witness = Witness::Kernel {
        vector: row_strings(&["0", "0"]),
    };
    assert_eq!(
        matrix::verify(&zero_kernel.request, &zero_kernel, Limits::default()),
        Err(CertError::CompletenessUnproved)
    );

    let mut bad_kernel = ok_sing;
    bad_kernel.witness = Witness::Kernel {
        vector: row_strings(&["1", "1"]),
    };
    assert_eq!(
        matrix::verify(&bad_kernel.request, &bad_kernel, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn nullspace_minor_rejects_missing_basis_and_bad_lu() {
    let sing = mat_program(&[&["1", "2"], &["2", "4"]]);
    let ok_ns = Certificate {
        version: VERSION,
        request: Request {
            mode: Mode::School,
            operation: Operation::Nullspace { matrix: sing },
        },
        report: Report::Nullspace {
            rank: 1,
            basis: vec![row_strings(&["-2", "1"])],
        },
        witness: Witness::PivotMinor {
            rows: vec![0],
            columns: vec![0],
            lu: vec![row_strings(&["1"])],
        },
    };
    assert!(matrix::verify(&ok_ns.request, &ok_ns, Limits::default()).is_ok());

    let mut missing_basis = ok_ns.clone();
    missing_basis.report = Report::Nullspace {
        rank: 1,
        basis: vec![],
    };
    assert_eq!(
        matrix::verify(&missing_basis.request, &missing_basis, Limits::default()),
        Err(CertError::CompletenessUnproved)
    );

    let mut bad_minor = ok_ns;
    bad_minor.witness = Witness::PivotMinor {
        rows: vec![0],
        columns: vec![0],
        lu: vec![row_strings(&["0"])],
    };
    assert_eq!(
        matrix::verify(&bad_minor.request, &bad_minor, Limits::default()),
        Err(CertError::CompletenessUnproved)
    );
}

#[test]
fn closed_matrix_programs_reject_non_arithmetic_ops() {
    let req_mat = Program {
        terms: vec![
            num("1"),
            num("0"),
            apply(Op::Require, &[0, 1]),
            apply(Op::List, &[2]),
            apply(Op::Matrix, &[3]),
        ],
    };
    let cert = Certificate {
        version: VERSION,
        request: Request {
            mode: Mode::School,
            operation: Operation::Inverse { matrix: req_mat },
        },
        report: Report::Inverse {
            matrix: vec![row_strings(&["1"])],
        },
        witness: Witness::Residual,
    };
    assert_eq!(
        matrix::verify(&cert.request, &cert, Limits::default()),
        Err(CertError::UnsupportedOperator)
    );
}
