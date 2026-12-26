//! Exact school equations: the caller and the envelope agree even on forged answers.
use math_cert::{
    Budget, CertError, CertRat, CertificateEnvelope, Verdict, verify_certificate_json,
};
use serde_json::{Result, Value, json};

fn envelope(mut equation: Value, result: Value) -> Value {
    if equation["family"] != "log_square" {
        equation = json!({"family":"exponential","problem":equation});
    }
    json!({"version":1,"witness":{"route":"school_algebra_q"},"claim":{
        "problem":{"op":"school_algebra","equation":equation},"targets":["x"],
        "base_set":"reals","domain_restrictions":[],"assumptions":[],
        "completeness":"complete","conclusion":result
    }})
}

fn check(
    problem: &Value,
    answer: Value,
    verdict: std::result::Result<Verdict, CertError>,
) -> Result<()> {
    let wire = envelope(problem.clone(), answer);
    let env: CertificateEnvelope = serde_json::from_value(wire.clone())?;
    let verify = |budget| verify_certificate_json(&wire.to_string(), &env.claim, &budget);
    assert_eq!(verify(Budget::default()), verdict, "{wire}");
    if verdict.is_ok() {
        let small = Budget {
            max_nodes: 1,
            ..Budget::default()
        };
        assert!(matches!(verify(small), Err(CertError::BudgetExceeded(_))));
    }
    Ok(())
}

fn replay(problem: Value, answer: Value, forged: &[Value]) -> Result<()> {
    check(&problem, answer, Ok(Verdict::Accepted))?;
    for bad in forged {
        check(&problem, bad.clone(), Err(CertError::ConclusionMismatch))?;
    }
    Ok(())
}

fn roots(xs: &[i64]) -> Value {
    let roots: Vec<_> = xs.iter().copied().map(CertRat::from_int).collect();
    json!({"kind":"root_set","roots":roots})
}

#[test]
fn log_square_discards_the_irrational_root_with_negative_base() -> Result<()> {
    let log = |arg: [i64; 3], base: [i64; 2]| json!({"family":"log_square","arg":arg,"base":base});
    let surds = |a, b: &[i64], r, d| json!({"kind":"surd_roots","offset":a,"coefficients":b,"radicand":r,"den":d});
    replay(
        log([6, -8, 2], [2, 2]),
        surds(-4, &[1], 17, 1),
        &[
            surds(-4, &[-1, 1], 17, 1),
            surds(-4, &[-1], 17, 1),
            roots(&[]),
        ],
    )?;
    // Both signs of sqrt(2) work for B=3-x, neither works for B=-3-x.
    replay(
        log([7, -6, 2], [3, -1]),
        surds(0, &[-1, 1], 2, 1),
        &[surds(0, &[1, -1], 2, 1), surds(0, &[-2, 2], 2, 2)],
    )?;
    replay(
        log([7, 6, 2], [-3, -1]),
        roots(&[]),
        &[surds(0, &[-1], 2, 1)],
    )?;
    replay(
        log([-1, 0, 3], [0, -1]),
        surds(0, &[-1], 2, 2),
        &[roots(&[])],
    )
}

#[test]
fn product_of_shifted_logs_needs_both_branches_and_exact_arguments() -> Result<()> {
    let eq = |b, n| json!({"family":"log_product","b":b,"n":n});
    let logs = |b, args: &[CertRat]| json!({"kind":"log_roots","base":CertRat::from_int(b),"arguments":args});
    let small = CertRat::new(28, 27);
    let large = CertRat::from_int(10);
    replay(
        eq(3, 2),
        logs(3, &[small.clone(), large.clone()]),
        &[
            logs(3, std::slice::from_ref(&small)),
            logs(2, &[small.clone(), large.clone()]),
            logs(3, &[large, small]),
        ],
    )?;
    replay(
        eq(2, 1),
        logs(2, &[CertRat::new(5, 4), CertRat::from_int(3)]),
        &[roots(&[])],
    )
}

#[test]
fn principal_log_radicals_are_increasing_on_their_common_domain() -> Result<()> {
    let eq = |b, r| json!({"family":"radical_log_sum","b":b,"r":r});
    replay(
        eq(2, 4),
        roots(&[8]),
        &[roots(&[-8, 8]), roots(&[3]), roots(&[])],
    )?;
    replay(eq(3, 4), roots(&[27]), &[roots(&[8])])?;
    replay(eq(5, 1), roots(&[]), &[roots(&[5])])
}

#[test]
fn large_derived_log_exponents_respect_the_budget_before_exponentiation() -> Result<()> {
    for r in [24, 140] {
        let eq = json!({"family":"radical_log_sum","b":2,"r":r});
        check(
            &eq,
            roots(&[]),
            Err(CertError::BudgetExceeded("school_algebra")),
        )?;
    }
    Ok(())
}

#[test]
fn reciprocal_surd_exponentials_use_a_strictly_increasing_sequence() -> Result<()> {
    let eq = |d, sum| json!({"family":"reciprocal_surds","d":d,"sum":sum});
    replay(
        eq(2, 4),
        roots(&[-2, 2]),
        &[roots(&[2]), roots(&[0]), roots(&[2, -2])],
    )?;
    replay(eq(2, 14), roots(&[-4, 4]), &[roots(&[-2, 2])])?;
    replay(eq(3, 2), roots(&[0]), &[roots(&[0, 0])])?;
    replay(eq(5, 1), roots(&[]), &[roots(&[0])])
}

#[test]
fn exponential_balance_rejects_negative_x_and_repeated_roots() -> Result<()> {
    let eq = |b, d| json!({"family":"balance","b":b,"d":d});
    replay(
        eq(3, 2),
        roots(&[3, 4]),
        &[roots(&[-3, 3, 4]), roots(&[1, 3, 4]), roots(&[4])],
    )?;
    replay(eq(4, 2), roots(&[4]), &[roots(&[4, 4])])?;
    replay(eq(3, 6), roots(&[9, 27]), &[roots(&[4, 27])])
}

fn span(lo: Option<CertRat>, left: bool, hi: Option<CertRat>, right: bool) -> Value {
    json!({"lower":{"value":lo,"closed":left},"upper":{"value":hi,"closed":right}})
}

#[test]
fn reciprocal_inequality_excludes_both_poles_and_the_equality() -> Result<()> {
    let eq = |b| json!({"family":"reciprocal_difference","b":b});
    let ranges = |b, hi, left, right| {
        let low = span(Some(CertRat::from_int(1)), left, Some(hi), right);
        let high = span(Some(CertRat::from_int(b)), false, None, false);
        json!({"kind":"exponential_intervals","base":b,"intervals":[low,high]})
    };
    let t = CertRat::new(4, 3);
    replay(
        eq(2),
        ranges(2, t.clone(), false, false),
        &[
            ranges(2, t.clone(), true, false),
            ranges(2, t, false, true),
            ranges(2, CertRat::new(3, 2), false, false),
        ],
    )?;
    replay(
        eq(3),
        ranges(3, CertRat::new(3, 2), false, false),
        &[roots(&[])],
    )
}

#[test]
fn sign_product_includes_both_cuts_and_coalesces_coincident_cuts() -> Result<()> {
    let eq = |b, p, r| json!({"family":"sign_product","b":b,"p":p,"r":r});
    let outside = |lo, hi, closed| {
        let left = span(None, false, Some(CertRat::from_int(lo)), closed);
        let right = span(Some(CertRat::from_int(hi)), closed, None, false);
        json!({"kind":"interval_set","intervals":[left,right]})
    };
    let all = json!({"kind":"interval_set","intervals":[span(None,false,None,false)]});
    replay(
        eq(2, 3, 1),
        outside(1, 2, true),
        &[outside(1, 2, false), all.clone()],
    )?;
    replay(eq(2, 5, 4), outside(2, 4, true), &[outside(4, 2, true)])?;
    replay(eq(3, 3, 3), all, &[outside(3, 3, true)])
}

#[test]
fn reject_degenerate_bases_unrepresentable_roots_and_even_powers() -> Result<()> {
    for eq in [
        json!({"family":"log_product","b":1,"n":2}),
        json!({"family":"log_product","b":255,"n":15}),
        json!({"family":"radical_log_sum","b":2,"r":3}),
        json!({"family":"reciprocal_surds","d":1,"sum":2}),
        json!({"family":"reciprocal_surds","d":2,"sum":5}),
        json!({"family":"balance","b":2,"d":3}),
        json!({"family":"reciprocal_difference","b":1}),
        json!({"family":"sign_product","b":2,"p":2,"r":1}),
    ] {
        check(&eq, roots(&[]), Err(CertError::UnsupportedOperator))?;
    }
    Ok(())
}
