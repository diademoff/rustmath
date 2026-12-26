//! Standalone v1: each mutation is also supplied as the expected claim.
use math_cert::{Budget, CertError, Verdict, verify_certificate_json};
use serde_json::{Value, json};

fn check(eq: Value, result: Value, expected: Result<Verdict, CertError>) {
    let targets = if eq["family"] == "radical_cos_system" {
        json!(["x", "y"])
    } else {
        json!(["x"])
    };
    let claim = json!({
        "problem":{"op":"school_algebra","equation":eq},"targets":targets,
        "base_set":"reals","domain_restrictions":[],"assumptions":[],
        "completeness":"complete","conclusion":result
    });
    let wire =
        json!({"version":1,"claim":claim,"witness":{"route":"school_algebra_q"}}).to_string();
    let decoded = serde_json::from_value(claim);
    assert!(decoded.is_ok(), "{decoded:?}");
    let Ok(expected_claim) = decoded else { return };
    let mut budget = Budget::default();
    assert_eq!(
        verify_certificate_json(&wire, &expected_claim, &budget),
        expected,
        "{wire}"
    );
    if expected.is_ok() {
        budget.max_nodes = if eq["family"] == "acos_sine" { 16 } else { 15 };
        assert!(matches!(
            verify_certificate_json(&wire, &expected_claim, &budget),
            Err(CertError::BudgetExceeded(_))
        ));
    }
}

fn grid(den: i64, period: i64, offsets: &[i64]) -> Value {
    json!({"kind":"pi_grid","den":den,"period":period,"offsets":offsets})
}

#[test]
fn guarded_product_filters_cosine_zeros_and_merges_boundary_roots() {
    let eq = |k, p, q| json!({"family":"guarded_product","k":k,"p":p,"q":q});
    let answer = grid(12, 24, &[8, 9, 21]);
    check(eq(1, 1, 4), answer.clone(), Ok(Verdict::Accepted));
    for bad in [
        grid(12, 24, &[8, 9, 16, 21]), // Negative radicand at 4π/3.
        grid(12, 24, &[8, 9]),
        grid(12, 12, &[8, 9, 21]),
        grid(12, 24, &[9, 16, 21]),
    ] {
        check(eq(1, 1, 4), bad, Err(CertError::ConclusionMismatch));
    }
    check(
        eq(2, 5, 4),
        grid(24, 24, &[9, 16, 21]),
        Ok(Verdict::Accepted),
    );
    check(eq(1, 0, 1), grid(3, 6, &[0, 2, 3]), Ok(Verdict::Accepted));
    check(eq(2, 1, 3), grid(6, 6, &[2, 5]), Ok(Verdict::Accepted));
    check(
        eq(2, 1, 3),
        grid(6, 6, &[2, 2, 5]),
        Err(CertError::ConclusionMismatch),
    );
    for bad in [eq(0, 1, 4), eq(1, 1, 0), eq(1, 2, 8), eq(1, 2, 1)] {
        check(bad, answer.clone(), Err(CertError::UnsupportedOperator));
    }
}

#[test]
fn radical_sine_preserves_sign_and_counts_tangent_root_once() {
    let eq = |k, a| json!({"family":"radical_sine","k":k,"a":a});
    let answer = grid(12, 12, &[0, 3]);
    check(eq(2, 2), answer.clone(), Ok(Verdict::Accepted));
    for bad in [&[0, 3, 9][..], &[0, 9], &[3], &[0, 0, 3]] {
        check(
            eq(2, 2),
            grid(12, 12, bad),
            Err(CertError::ConclusionMismatch),
        );
    }
    let cases: [(u8, &[i64]); 4] = [(1, &[0, 4]), (3, &[0, 2]), (4, &[0]), (255, &[0])];
    for (a, roots) in cases {
        check(eq(255, a), grid(1530, 12, roots), Ok(Verdict::Accepted));
    }
    check(
        eq(1, 4),
        grid(6, 12, &[0, 0]),
        Err(CertError::ConclusionMismatch),
    );
    for bad in [eq(0, 2), eq(2, 0)] {
        check(bad, answer.clone(), Err(CertError::UnsupportedOperator));
    }
}

#[test]
fn acos_sine_restricts_both_branches_to_principal_angles() {
    let eq = |k| json!({"family":"acos_sine","k":k});
    let cos = |den, rs: &[i64]| json!({"kind":"cos_grid","den":den,"offsets":rs});
    check(eq(3), cos(18, &[1, 5, 13, 17]), Ok(Verdict::Accepted));
    check(eq(2), cos(12, &[1, 5]), Ok(Verdict::Accepted));
    for bad in [
        cos(18, &[1, 5, 13, 17, 25]),
        cos(18, &[0, 1, 5, 13, 17, 18]),
        cos(18, &[1, 5, 13]),
        cos(18, &[1, 5, 13, 13, 17]),
        grid(18, 0, &[1, 5, 13, 17]),
    ] {
        check(eq(3), bad, Err(CertError::ConclusionMismatch));
    }
    check(eq(0), cos(1, &[]), Err(CertError::UnsupportedOperator));
}

#[test]
fn radical_cos_system_excludes_negative_sines_and_preserves_independent_periods() {
    let eq = |k, l| json!({"family":"radical_cos_system","k":k,"l":l});
    let grid = |dens: [i64; 2], periods: [i64; 2], pairs: &[[i64; 2]]| {
        json!({
            "kind":"pi_pair_grid","dens":dens,"periods":periods,"pairs":pairs
        })
    };
    let pairs = &[[1, 1], [3, 1]];
    let answer = grid([4, 2], [8, 2], pairs);
    check(eq(1, 1), answer.clone(), Ok(Verdict::Accepted));
    check(eq(2, 3), grid([8, 6], [8, 2], pairs), Ok(Verdict::Accepted));
    for bad in [
        grid([4, 2], [8, 2], &[[1, 1], [3, 1], [5, 1]]),
        grid([4, 2], [8, 2], &[[0, 1], [1, 1], [3, 1]]),
        grid([4, 2], [8, 2], &[[1, 1], [1, 1]]),
        grid([4, 2], [4, 2], pairs),
        grid([4, 2], [8, 4], pairs),
    ] {
        check(eq(1, 1), bad, Err(CertError::ConclusionMismatch));
    }
    for bad in [eq(0, 1), eq(1, 0)] {
        check(bad, answer.clone(), Err(CertError::UnsupportedOperator));
    }
}
