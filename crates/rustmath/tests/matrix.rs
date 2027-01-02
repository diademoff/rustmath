use rustmath::{
    Interpretation, MatrixResult, MatrixTask, Profile, Rational, Result, Session, Status,
};
use serde_json::json;

#[test]
fn matrix_inverse_product_and_nullspace_certify_and_replay() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let a = r"\begin{pmatrix}2&1\\1&-1\end{pmatrix}";
    let inv = s.matrix_inverse(a, b)?;
    assert_eq!(inv.conclusion().status, Status::Certified);
    let MatrixResult::Inverse {
        matrix,
        latex: inv_latex,
    } = &inv.conclusion().result
    else {
        return Err(rustmath::Error::Invariant("expected inverse result"));
    };
    assert_eq!(
        matrix,
        &vec![
            vec![r"\frac{1}{3}".to_string(), r"\frac{1}{3}".to_string()],
            vec![r"\frac{1}{3}".to_string(), r"-\frac{2}{3}".to_string()],
        ]
    );
    let wire = inv.export(b)?;
    assert_eq!(
        s.verify_matrix_certificate(MatrixTask::Inverse, a, None, &wire, b)?,
        inv
    );

    // Chaining canonical inverse LaTeX into matrix_product certifies A * A^{-1} = I.
    let prod = s.matrix_product(a, inv_latex, b)?;
    assert_eq!(
        prod.matrix_values(b)?,
        Some(vec![
            vec![Rational::one(), Rational::zero()],
            vec![Rational::zero(), Rational::one()],
        ])
    );
    let prod_wire = prod.export(b)?;
    assert_eq!(
        s.verify_matrix_certificate(MatrixTask::Product, a, Some(inv_latex), &prod_wire, b)?,
        prod
    );
    Ok(())
}

#[test]
fn matrix_singular_and_nullspace_certify_and_replay() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let sing = r"\begin{pmatrix}1&2&3\\4&5&6\\7&8&9\end{pmatrix}";
    let res = s.matrix_inverse(sing, b)?;
    assert_eq!(res.conclusion().result, MatrixResult::Singular);
    assert_eq!(res.matrix_values(b)?, None);
    let sing_wire = res.export(b)?;
    assert_eq!(
        s.verify_matrix_certificate(MatrixTask::Inverse, sing, None, &sing_wire, b)?,
        res
    );

    // Rectangular nullspace certifies exact rank and canonical basis.
    let rect = r"\begin{pmatrix}1&2&1&0\\2&4&0&2\\3&6&1&2\end{pmatrix}";
    let ns = s.matrix_nullspace(rect, b)?;
    assert_eq!(
        ns.conclusion().result,
        MatrixResult::Nullspace {
            rank: 2,
            free_indices: vec![1, 3],
            basis: vec![
                vec!["-2".into(), "1".into(), "0".into(), "0".into()],
                vec!["-1".into(), "0".into(), "1".into(), "1".into()],
            ],
        }
    );
    assert_eq!(ns.nullspace_basis(b)?.map(|v| v.len()), Some(2));
    let ns_wire = ns.export(b)?;
    assert_eq!(
        s.verify_matrix_certificate(MatrixTask::Nullspace, rect, None, &ns_wire, b)?,
        ns
    );
    Ok(())
}

#[test]
fn tampered_matrix_certificates_and_invalid_inputs_are_rejected() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let a = r"\begin{pmatrix}2&1\\1&1\end{pmatrix}";
    let inv = s.matrix_inverse(a, b)?;
    let mut bad = json!(inv.certificate());
    bad["report"]["matrix"][0][0] = json!("2");
    assert!(
        s.verify_matrix_certificate(MatrixTask::Inverse, a, None, &bad.to_string(), b)
            .is_err()
    );
    assert!(
        s.verify_matrix_certificate(
            MatrixTask::Inverse,
            r"\begin{pmatrix}2&1\\1&2\end{pmatrix}",
            None,
            &inv.export(b)?,
            b
        )
        .is_err()
    );

    for bad_input in [
        r"\begin{pmatrix}x&1\\0&1\end{pmatrix}",
        r"\begin{pmatrix}1&2&3\\4&5&6\end{pmatrix}",
        "x=1",
    ] {
        assert!(s.matrix_inverse(bad_input, b).is_err(), "{bad_input}");
    }
    assert!(s.assuming("x>0", b)?.matrix_inverse(a, b).is_err());
    assert!(s.for_variable("x", b)?.matrix_nullspace(a, b).is_err());

    // Closed arithmetic expressions inside matrix cells certify cleanly and bind exact mode.
    let frac = r"\begin{pmatrix}1+1&\frac{3}{2}\\1&\frac{1}{2}\end{pmatrix}";
    let checked = s.matrix_inverse(frac, b)?;
    let wire = checked.export(b)?;
    assert_eq!(
        s.verify_matrix_certificate(MatrixTask::Inverse, frac, None, &wire, b)?,
        checked
    );
    let prog = Session::new(Interpretation::Programmable, Profile::Interactive);
    assert!(
        prog.verify_matrix_certificate(MatrixTask::Inverse, frac, None, &wire, b)
            .is_err()
    );
    Ok(())
}
