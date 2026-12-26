//! Standalone v1 replay: even a forged conclusion is bound to the expected claim.
use math_cert::{Budget, CertError, Verdict, verify_certificate_json};
use serde_json::{Result, Value, json};

fn check(
    problem: &Value,
    result: Value,
    expected: std::result::Result<Verdict, CertError>,
) -> Result<()> {
    let claim = json!({
        "problem":{"op":"school_algebra","equation":{"family":"log_inequality","problem":problem}},
        "targets":["x"],"base_set":"reals","domain_restrictions":[],"assumptions":[],
        "completeness":"complete","conclusion":result
    });
    let wire =
        json!({"version":1,"claim":claim,"witness":{"route":"school_algebra_q"}}).to_string();
    let expected_claim = serde_json::from_value(claim)?;
    let mut budget = Budget::default();
    assert_eq!(
        verify_certificate_json(&wire, &expected_claim, &budget),
        expected,
        "{wire}"
    );
    if expected.is_ok() {
        budget.max_nodes = 15;
        assert!(matches!(
            verify_certificate_json(&wire, &expected_claim, &budget),
            Err(CertError::BudgetExceeded(_))
        ));
    }
    Ok(())
}

fn interval((l, d): (i64, i64), left: bool, (r, e): (i64, i64), right: bool) -> Value {
    json!({"kind":"interval_set","intervals":[{
        "lower":{"value":{"num":l,"den":d},"closed":left},
        "upper":{"value":{"num":r,"den":e},"closed":right}
    }]})
}

#[test]
fn radical_log_keeps_both_signs_and_includes_zero_radicand() -> Result<()> {
    let eq = |b, n, r| json!({"family":"radical_log","b":b,"n":n,"r":r});
    let band = |b, p, q, n| {
        json!({
            "kind":"log_square_band","base":b,"lower":{"num":p,"den":q},"upper":n
        })
    };
    let answer = band(2, 3, 4, 7);
    check(&eq(2, 7, 4), answer.clone(), Ok(Verdict::Accepted))?;
    check(&eq(5, 2, 3), band(5, 1, 1, 2), Ok(Verdict::Accepted))?;
    for bad in [band(2, 3, 8, 7), band(2, 3, 4, 6), band(3, 3, 4, 7)] {
        check(&eq(2, 7, 4), bad, Err(CertError::ConclusionMismatch))?;
    }
    for bad in [eq(1, 7, 4), eq(2, 2, 4), eq(2, 2, 2)] {
        check(&bad, answer.clone(), Err(CertError::UnsupportedOperator))?;
    }
    Ok(())
}

#[test]
fn surd_base_checks_monotonicity_and_minimum_before_cancelling() -> Result<()> {
    let eq = |m, n, h, c| json!({"family":"surd_base","m":m,"n":n,"h":h,"c":c});
    let answer = interval((-3, 1), false, (-1, 1), false);
    check(&eq(6, 2, 2, 11), answer.clone(), Ok(Verdict::Accepted))?;
    check(
        &eq(16, 1, -1, 14),
        interval((-1, 1), false, (3, 1), false),
        Ok(Verdict::Accepted),
    )?;
    check(
        &eq(6, 2, 2, 12),
        json!({"kind":"interval_set","intervals":[]}),
        Ok(Verdict::Accepted),
    )?;
    for bad in [
        interval((-3, 1), true, (-1, 1), false),
        interval((1, 1), false, (3, 1), false),
    ] {
        check(&eq(6, 2, 2, 11), bad, Err(CertError::ConclusionMismatch))?;
    }
    for bad in [
        eq(4, 1, 0, 4),
        eq(5, 2, 0, 7),
        eq(9, 1, 0, 6),
        eq(16, 1, 0, 15),
        eq(255, 1, -128, 1),
    ] {
        check(&bad, answer.clone(), Err(CertError::UnsupportedOperator))?;
    }
    Ok(())
}

#[test]
fn ratio_excludes_pole_and_stops_at_first_domain_boundary() -> Result<()> {
    let eq = |b, p, q, k| json!({"family":"log_ratio","b":b,"p":p,"q":q,"k":k});
    let answer = interval((2, 9), true, (1, 2), false);
    check(&eq(3, 3, 2, 2), answer.clone(), Ok(Verdict::Accepted))?;
    check(
        &eq(2, 6, 1, 1),
        interval((1, 9), true, (1, 6), false),
        Ok(Verdict::Accepted),
    )?;
    for bad in [
        interval((2, 9), true, (1, 2), true),
        interval((2, 9), false, (1, 2), false),
        interval((2, 9), true, (2, 3), false),
    ] {
        check(&eq(3, 3, 2, 2), bad, Err(CertError::ConclusionMismatch))?;
    }
    for bad in [
        eq(1, 3, 2, 2),
        eq(3, 6, 4, 2),
        eq(3, 3, 0, 2),
        eq(3, 3, 2, 0),
        eq(2, 1, 1, 1),
    ] {
        check(&bad, answer.clone(), Err(CertError::UnsupportedOperator))?;
    }
    Ok(())
}

#[test]
fn nested_half_reverses_order_and_reduces_square_endpoints() -> Result<()> {
    let eq = |b, shift| json!({"family":"nested_half","b":b,"shift":shift});
    let band = |s, b| json!({"kind":"shifted_sqrt_band","shift":s,"radicand":b});
    check(&eq(3, 2), band(2, 3), Ok(Verdict::Accepted))?;
    check(&eq(7, -2), band(-2, 7), Ok(Verdict::Accepted))?;
    check(
        &eq(9, -2),
        interval((-1, 1), false, (1, 1), true),
        Ok(Verdict::Accepted),
    )?;
    check(&eq(9, -2), band(-2, 9), Err(CertError::ConclusionMismatch))?;
    check(&eq(3, 2), band(3, 3), Err(CertError::ConclusionMismatch))?;
    check(&eq(1, 2), band(2, 3), Err(CertError::UnsupportedOperator))
}

#[test]
fn shared_factor_preserves_strict_domain_at_equal_cut() -> Result<()> {
    let eq = |b, a, c| json!({"family":"shared_factor","b":b,"a":a,"c":c});
    let answer = interval((1, 2), false, (3, 1), true);
    check(&eq(3, 2, 1), answer.clone(), Ok(Verdict::Accepted))?;
    for (a, closed) in [(9, false), (10, true)] {
        check(
            &eq(3, a, 1),
            interval((1, 9), closed, (3, 1), true),
            Ok(Verdict::Accepted),
        )?;
    }
    check(
        &eq(3, 1, 3),
        json!({"kind":"interval_set","intervals":[]}),
        Ok(Verdict::Accepted),
    )?;
    for bad in [
        interval((1, 9), true, (3, 1), true),
        interval((1, 2), true, (3, 1), true),
    ] {
        check(&eq(3, 2, 1), bad, Err(CertError::ConclusionMismatch))?;
    }
    for bad in [eq(0, 2, 1), eq(3, 0, 1), eq(3, 2, 0)] {
        check(&bad, answer.clone(), Err(CertError::UnsupportedOperator))?;
    }
    Ok(())
}
