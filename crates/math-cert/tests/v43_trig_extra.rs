//! Every forged conclusion is also placed in the caller's expected claim.
use math_cert::{Budget, CertError, Verdict, verify_certificate_json};
use serde_json::{Value, json};

fn check(problem: &Value, result: Value, expected: Result<Verdict, CertError>) {
    check_with_budget(problem, result, expected, &Budget::default());
}

fn check_with_budget(
    problem: &Value,
    result: Value,
    expected: Result<Verdict, CertError>,
    budget: &Budget,
) {
    let targets = if problem["family"] == "tan_sum" {
        json!(["x", "y", "z"])
    } else {
        json!(["x"])
    };
    let claim = json!({
        "problem":{"op":"school_algebra","equation":{"family":"trig","problem":problem}},
        "targets":targets,"base_set":"reals","domain_restrictions":[],"assumptions":[],
        "completeness":"complete","conclusion":result
    });
    let wire = json!({"version":1,"claim":claim,"witness":{"route":"school_algebra_q"}});
    let decoded = serde_json::from_value(claim);
    assert!(decoded.is_ok(), "{decoded:?}");
    if let Ok(expected_claim) = decoded {
        assert_eq!(
            verify_certificate_json(&wire.to_string(), &expected_claim, budget),
            expected,
            "{wire}"
        );
    }
}

fn replay(problem: Value, answer: Value, forged: Value) {
    check(&problem, answer, Ok(Verdict::Accepted));
    check(&problem, forged, Err(CertError::ConclusionMismatch));
}

fn grid(den: i64, period: i64, offsets: &[i64]) -> Value {
    json!({"kind":"pi_grid","den":den,"period":period,"offsets":offsets})
}

fn rat(num: i64, den: i64) -> Value {
    json!({"num":num,"den":den})
}

#[test]
fn cosine_hole_excludes_even_multiples_of_pi() {
    for k in [1, 255] {
        replay(
            json!({"family":"cos_hole","k":k}),
            grid(12 * k, 24, &[1, 5, 12, 13, 17]),
            grid(12 * k, 24, &[0, 1, 5, 12, 13, 17]),
        );
    }
}

#[test]
fn log_product_requires_all_distinct_tangents() {
    let eq = |a| json!({"family":"log_product","a":a,"b":1});
    let answer = json!({"kind":"atan_grid","values":[rat(1,1),rat(2,1)]});
    replay(
        eq(3),
        answer.clone(),
        json!({"kind":"atan_grid","values":[rat(2,1)]}),
    );
    replay(eq(2), json!({"kind":"atan_grid","values":[]}), answer);
}

#[test]
fn exponential_sine_filters_range_and_merges_extrema() {
    let eq = |n, b| json!({"family":"exp_sine","n":n,"b":b});
    replay(eq(5, 18), grid(6, 12, &[1, 5]), grid(6, 12, &[1]));
    replay(
        eq(2, 5),
        grid(6, 12, &[0, 3, 6]),
        grid(6, 12, &[0, 3, 3, 6]),
    );
    check(
        &eq(16, 5),
        grid(6, 12, &[]),
        Err(CertError::UnsupportedOperator),
    );
}

#[test]
fn peak_product_requires_matching_signs() {
    let eq = |k| json!({"family":"peak_product","k":k});
    replay(eq(4), grid(6, 12, &[]), grid(6, 12, &[1, 7]));
    replay(eq(3), grid(6, 12, &[1, 7]), grid(6, 12, &[1]));
    replay(eq(9), grid(6, 12, &[]), grid(6, 12, &[1, 7]));
}

#[test]
fn radical_equality_requires_a_root_of_unity() {
    let eq = |a, k| json!({"family":"radical_bound","a":a,"k":k});
    let empty = json!({"kind":"root_set","roots":[]});
    replay(
        eq(2, 3),
        empty.clone(),
        json!({"kind":"root_set","roots":[rat(0,1)]}),
    );
    check(&eq(1, 4), empty, Err(CertError::UnsupportedOperator));
}

#[test]
fn nested_sine_includes_negative_angles_only_in_range() {
    let eq = |k| json!({"family":"sine_cosine","k":k});
    let roots = |den, rs: &[i64]| json!({"kind":"acos_pi_grid","den":den,"offsets":rs});
    replay(eq(3), roots(18, &[1, 5]), roots(18, &[-7, 1, 5]));
    replay(eq(4), roots(24, &[-7, 1, 5]), roots(24, &[1, 5]));
}

#[test]
fn nested_sine_resolves_the_close_cut_at_445_pi() {
    let problem = json!({"family":"sine_cosine","k":233});
    let budget = Budget {
        max_nodes: 3000,
        ..Budget::default()
    };
    let answer = |upper| {
        let offsets: Vec<_> = (-444_i64..=upper)
            .filter(|r| matches!(r.rem_euclid(12), 1 | 5))
            .collect();
        json!({"kind":"acos_pi_grid","den":1398,"offsets":offsets})
    };
    check(
        &problem,
        answer(444),
        Err(CertError::BudgetExceeded("school_algebra")),
    );
    check_with_budget(&problem, answer(444), Ok(Verdict::Accepted), &budget);
    check_with_budget(
        &problem,
        answer(445),
        Err(CertError::ConclusionMismatch),
        &budget,
    );
}

#[test]
fn shifted_cosine_filters_the_outside_root() {
    let eq = |a| json!({"family":"shifted_cosine","a":a,"b":8});
    replay(
        eq(3),
        json!({"kind":"acos_half_grid","values":[rat(-1,3)]}),
        json!({"kind":"acos_half_grid","values":[rat(-1,3),rat(3,1)]}),
    );
    check(
        &eq(0),
        grid(6, 12, &[]),
        Err(CertError::UnsupportedOperator),
    );
}

#[test]
fn half_plane_keeps_closed_endpoints() {
    let eq = |a, b, c| json!({"family":"sine_half_plane","a":a,"b":b,"c":c});
    replay(
        eq(1, -5, 2),
        json!({"kind":"asin_grid","values":[rat(1,2)]}),
        json!({"kind":"asin_grid","values":[rat(-3,1),rat(1,2)]}),
    );
    replay(
        eq(0, 0, 1),
        json!({"kind":"asin_grid","values":[rat(-1,1),rat(1,1)]}),
        json!({"kind":"asin_grid","values":[rat(1,1)]}),
    );
}

#[test]
fn tangent_sum_preserves_coordinate_order_and_excludes_zero_tangent() {
    let eq = |a, b| json!({"family":"tan_sum","a":a,"b":b});
    let answer = json!({"kind":"tan_sum_grid","squares":[[rat(1,1),rat(4,1)]]});
    replay(
        eq(3, 6),
        answer.clone(),
        json!({"kind":"tan_sum_grid","squares":[[rat(4,1),rat(1,1)]]}),
    );
    replay(
        eq(2, 2),
        json!({"kind":"tan_sum_grid","squares":[]}),
        answer,
    );
}
