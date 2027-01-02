use math_algebra::{
    Budget, MatrixInverse, Q, Result, determinant, identity, inverse, matmul, matvec, nullspace,
    rank, residual, transpose,
};

fn mat(rows: &[&[i64]]) -> Vec<Vec<Q>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| Q::from(v)).collect())
        .collect()
}

fn is_zero_matrix(m: &[Vec<Q>]) -> bool {
    m.iter().all(|row| row.iter().all(Q::is_zero))
}

#[test]
fn invertible_matrices_satisfy_both_sided_identity_residuals() -> Result<()> {
    let b = &mut Budget::default();
    let cases = [
        mat(&[&[5]]),
        mat(&[&[2, 1], &[1, -1]]),
        mat(&[&[1, 2, 3], &[0, 1, 4], &[5, 6, 0]]),
        vec![
            vec![Q::ratio(1, 2)?, Q::ratio(1, 3)?, Q::ratio(1, 4)?],
            vec![Q::ratio(1, 3)?, Q::ratio(1, 4)?, Q::ratio(1, 5)?],
            vec![Q::ratio(1, 4)?, Q::ratio(1, 5)?, Q::ratio(1, 6)?],
        ],
    ];
    for a in cases {
        let n = a.len();
        assert_eq!(rank(&a, b)?, n);
        assert!(!determinant(&a, b)?.is_zero());
        let MatrixInverse::Invertible { inverse: inv } = inverse(&a, b)? else {
            return Err(math_algebra::Error::Invariant("expected invertible matrix"));
        };
        let eye = identity(n, b)?;
        assert!(is_zero_matrix(&residual(&a, &inv, &eye, b)?));
        assert!(is_zero_matrix(&residual(&inv, &a, &eye, b)?));
        let at = transpose(&a, b)?;
        let MatrixInverse::Invertible { inverse: at_inv } = inverse(&at, b)? else {
            return Err(math_algebra::Error::Invariant(
                "expected invertible transpose",
            ));
        };
        assert_eq!(at_inv, transpose(&inv, b)?);
    }
    Ok(())
}

#[test]
fn singular_matrices_produce_exact_nonzero_kernel_witness() -> Result<()> {
    let b = &mut Budget::default();
    let cases = [
        mat(&[&[0]]),
        mat(&[&[1, 2], &[2, 4]]),
        mat(&[&[1, 2, 3], &[4, 5, 6], &[7, 8, 9]]),
        mat(&[&[0, 1, 0], &[0, 2, 0], &[0, 3, 0]]),
    ];
    for a in cases {
        assert!(determinant(&a, b)?.is_zero());
        let MatrixInverse::Singular { kernel } = inverse(&a, b)? else {
            return Err(math_algebra::Error::Invariant("expected singular matrix"));
        };
        assert_eq!(kernel.len(), a.len());
        assert!(kernel.iter().any(|v| !v.is_zero()));
        let prod = matvec(&a, &kernel, b)?;
        assert!(prod.iter().all(Q::is_zero));
    }
    Ok(())
}

#[test]
fn nullspace_basis_and_rank_hold_for_rectangular_and_zero_matrices() -> Result<()> {
    let b = &mut Budget::default();
    let rect = mat(&[&[1, 2, 1, 0], &[2, 4, 0, 2], &[3, 6, 1, 2]]);
    let ns = nullspace(&rect, b)?;
    assert_eq!(ns.rank, 2);
    assert_eq!(ns.free_indices, vec![1, 3]);
    assert_eq!(ns.basis.len(), 2);
    for (k, v) in ns.basis.iter().enumerate() {
        assert!(matvec(&rect, v, b)?.iter().all(Q::is_zero));
        for (i, &idx) in ns.free_indices.iter().enumerate() {
            assert_eq!(v[idx], if i == k { Q::one() } else { Q::zero() });
        }
    }

    let zero = mat(&[&[0, 0, 0], &[0, 0, 0]]);
    let ns_zero = nullspace(&zero, b)?;
    assert_eq!(ns_zero.rank, 0);
    assert_eq!(ns_zero.free_indices, vec![0, 1, 2]);
    assert_eq!(ns_zero.basis, identity(3, b)?);

    let left = mat(&[&[1, 2, 3], &[4, 5, 6]]);
    let right = mat(&[&[7, 8], &[9, 10], &[11, 12]]);
    assert_eq!(matmul(&left, &right, b)?, mat(&[&[58, 64], &[139, 154]]));
    assert!(matmul(&left, &left, b).is_err());
    assert!(inverse(&left, b).is_err());
    assert!(matvec(&left, &[Q::one()], b).is_err());
    Ok(())
}
