//! Standalone v1 replay with each proposed conclusion bound to the expected claim.
use math_cert::{Budget, CertError, Verdict, verify_certificate_json};
use serde_json::{Result, Value, json};

fn check(
    problem: &Value,
    result: Value,
    expected: std::result::Result<Verdict, CertError>,
) -> Result<()> {
    let claim = json!({
        "problem":{"op":"school_algebra","equation":{"family":"absolute","problem":problem}},
        "targets":["x"],"base_set":"reals","domain_restrictions":[],"assumptions":[],
        "completeness":"complete","conclusion":result
    });
    let wire =
        json!({"version":1,"claim":claim,"witness":{"route":"school_algebra_q"}}).to_string();
    let expected_claim = serde_json::from_value(claim)?;
    assert_eq!(
        verify_certificate_json(&wire, &expected_claim, &Budget::default()),
        expected,
        "{wire}"
    );
    Ok(())
}

fn rat(n: i64, d: i64) -> Value {
    json!({"num":n,"den":d})
}

fn roots(values: &[Value]) -> Value {
    json!({"kind":"root_set","roots":values})
}

fn interval(lo: Value, left: bool, hi: Value, right: bool) -> Value {
    json!({"kind":"interval_set","intervals":[{
        "lower":{"value":lo,"closed":left},"upper":{"value":hi,"closed":right}
    }]})
}

#[test]
fn t2_16_nested_keeps_the_whole_flat_segment() -> Result<()> {
    let eq = |a, b, c| json!({"family":"nested","a":a,"b":b,"c":c});
    let problem = eq(1, 5, 6);
    let ok = Ok(Verdict::Accepted);
    check(&problem, interval(rat(1, 2), true, rat(3, 1), true), ok)?;
    for bad in [
        roots(&[rat(1, 2), rat(3, 1)]),
        interval(rat(1, 2), false, rat(3, 1), true),
        interval(rat(1, 2), true, rat(6, 1), true),
    ] {
        check(&problem, bad, Err(CertError::ConclusionMismatch))?;
    }
    check(&eq(1, 5, 4), roots(&[rat(0, 1)]), Ok(Verdict::Accepted))?;
    check(&eq(1, 5, 7), roots(&[rat(13, 4)]), Ok(Verdict::Accepted))?;
    check(
        &eq(7, 5, 2),
        interval(Value::Null, false, rat(1, 1), true),
        Ok(Verdict::Accepted),
    )?;
    check(&eq(8, 5, 2), roots(&[]), Ok(Verdict::Accepted))?;
    check(
        &eq(1, 5, 0),
        roots(&[]),
        Err(CertError::UnsupportedOperator),
    )
}

#[test]
fn t2_17_distance_sum_distinguishes_minimum_and_two_roots() -> Result<()> {
    let eq = |m, a, b, r| json!({"family":"distance_sum","m":m,"a":a,"b":b,"r":r});
    let problem = eq(2, 15, -7, 22);
    let answer = interval(rat(-7, 2), true, rat(15, 2), true);
    check(&problem, answer.clone(), Ok(Verdict::Accepted))?;
    for bad in [
        roots(&[rat(-7, 2), rat(15, 2)]),
        interval(rat(-7, 2), true, rat(15, 2), false),
        interval(rat(-7, 1), true, rat(15, 1), true),
    ] {
        check(&problem, bad, Err(CertError::ConclusionMismatch))?;
    }
    check(&eq(2, 15, -7, 21), roots(&[]), Ok(Verdict::Accepted))?;
    check(
        &eq(2, -7, 15, 23),
        roots(&[rat(-15, 4), rat(31, 4)]),
        Ok(Verdict::Accepted),
    )?;
    check(&eq(3, 2, 2, 0), roots(&[rat(2, 3)]), Ok(Verdict::Accepted))?;
    check(
        &eq(0, 15, -7, 22),
        answer,
        Err(CertError::UnsupportedOperator),
    )
}

#[test]
fn t2_22_radical_enforces_domain_branch_and_strict_upper_bound() -> Result<()> {
    let eq = |a, b, c, d| json!({"family":"radical","a":a,"b":b,"c":c,"d":d});
    let problem = eq(8, 6, 3, 5);
    let answer = interval(rat(-5, 1), true, rat(20, 1), false);
    check(&problem, answer.clone(), Ok(Verdict::Accepted))?;
    for bad in [
        interval(rat(-6, 1), true, rat(20, 1), false),
        interval(rat(-5, 1), false, rat(20, 1), false),
        interval(rat(-5, 1), true, rat(20, 1), true),
        // t=1 is a root of the wrong branch.
        interval(rat(-4, 1), false, rat(20, 1), false),
    ] {
        check(&problem, bad, Err(CertError::ConclusionMismatch))?;
    }
    check(
        &eq(11, 2, 1, -1),
        interval(rat(1, 1), true, rat(17, 1), false),
        Ok(Verdict::Accepted),
    )?;
    for bad in [eq(4, 6, 3, 5), eq(10, 2, 1, -1), eq(8, 0, 3, 5)] {
        check(&bad, answer.clone(), Err(CertError::UnsupportedOperator))?;
    }
    Ok(())
}
