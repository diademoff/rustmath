//! Wire-level T2/T3a examples and mutations of the complete claimed set.
use math_cert::{
    Budget, CertError, CertExpr, CertificateEnvelope, Verdict, export_certificate_lean,
    verify_certificate, verify_certificate_json,
};
use serde_json::{Result, Value, json};

fn envelope(problem: Value, answer: Value) -> Value {
    let targets = if problem["family"] == "sin_tan" {
        vec!["x", "y"]
    } else {
        vec!["x"]
    };
    json!({"version":1,"witness":{"route":"school_algebra_q"},"claim":{
        "problem":{"op":"school_algebra","equation":problem},"targets":targets,"base_set":"reals",
        "domain_restrictions":[],"assumptions":[],"completeness":"complete","conclusion":answer
    }})
}

fn check(problem: Value, answer: Value, wrong: &[Value]) -> Result<()> {
    let mut env = envelope(problem, answer);
    let mut budget = Budget::default();
    let parsed: CertificateEnvelope = serde_json::from_value(env.clone())?;
    let claim = &parsed.claim;
    assert_eq!(
        verify_certificate_json(&env.to_string(), claim, &budget),
        Ok(Verdict::Accepted),
        "{env}"
    );
    assert_eq!(
        export_certificate_lean(&parsed, "school", &budget),
        Err(CertError::UnsupportedRoute)
    );
    for bad in wrong {
        let mut forged = env.clone();
        forged["claim"]["conclusion"] = bad.clone();
        let mismatch = verify_certificate_json(&forged.to_string(), claim, &budget);
        assert_eq!(mismatch, Err(CertError::ClaimMismatch));
        reject(&forged)?;
    }
    reject_parameters(env.clone())?;
    budget.max_nodes = 1;
    assert!(matches!(
        verify_certificate_json(&env.to_string(), claim, &budget),
        Err(CertError::BudgetExceeded(_))
    ));
    for (field, invalid) in [
        ("targets", json!(["y"])),
        ("base_set", json!("integers")),
        ("completeness", json!("sound_only")),
        ("assumptions", json!([{"op":"var","name":"x"}])),
        ("domain_restrictions", json!([{"op":"var","name":"x"}])),
    ] {
        let mut forged = env.clone();
        forged["claim"][field] = invalid;
        reject(&forged)?;
    }
    env["witness"]["roots"] = json!([]);
    reject(&env)
}

fn reject_parameters(mut invalid: Value) -> Result<()> {
    let eq = &mut invalid["claim"]["problem"]["equation"];
    match eq["family"].as_str() {
        Some("log_square") => eq["base"][1] = json!(0),
        Some("exp_ratio" | "cos_bound") => eq["b"] = json!(1),
        Some("sin_cos_window") => eq["n"] = json!(0),
        Some("nested_log") => eq["n"] = json!(1),
        Some("power") => eq["b"] = json!(2),
        Some("exp_quadratic") => eq["v"] = eq["u"].clone(),
        _ if eq.get("k").is_some() => eq["k"] = json!(0),
        _ => eq["b"] = json!(0),
    }
    reject(&invalid)
}

fn reject(env: &Value) -> Result<()> {
    let claim = serde_json::from_value(env["claim"].clone())?;
    assert!(
        verify_certificate_json(&env.to_string(), &claim, &Budget::default()).is_err(),
        "{env}"
    );
    Ok(())
}

fn ab(family: &str, a: i64, b: i64) -> Value {
    json!({"family":family,"a":a,"b":b})
}

fn roots(xs: &[i64]) -> Value {
    let rs: Vec<_> = xs.iter().map(|x| json!({"num":x,"den":1})).collect();
    json!({"kind":"root_set","roots":rs})
}

#[test]
fn envelope_requires_named_fields_even_when_the_values_match() -> Result<()> {
    let env = envelope(ab("log_power", 1, 2), roots(&[2]));
    let claim = serde_json::from_value(env["claim"].clone())?;
    let array = json!([env["version"], env["claim"], env["witness"]]);
    assert!(matches!(
        verify_certificate_json(&array.to_string(), &claim, &Budget::default()),
        Err(CertError::MalformedEnvelope(_))
    ));
    Ok(())
}

#[test]
fn parsed_claim_checks_side_condition_depth_before_structural_comparison() -> Result<()> {
    let mut env: CertificateEnvelope =
        serde_json::from_value(envelope(ab("log_power", 1, 2), roots(&[2])))?;
    let mut nested = CertExpr::Var { name: "x".into() };
    for _ in 0..8 {
        nested = CertExpr::Pow {
            base: Box::new(nested),
            exp: 2,
        };
    }
    let expected = env.claim.clone();
    env.claim.domain_restrictions.push(nested);
    let budget = Budget {
        max_depth: 2,
        ..Budget::default()
    };
    for claim in [&expected, &env.claim] {
        assert!(matches!(
            verify_certificate(&env, claim, &budget),
            Err(CertError::BudgetExceeded(_))
        ));
    }
    Ok(())
}

fn intervals(bounds: &[(Option<i64>, i64, bool)]) -> Value {
    let parts: Vec<_> = bounds
        .iter()
        .map(|&(l, r, closed)| {
            json!({
                "lower":{"value":l.map(|n| json!({"num":n,"den":1})),"closed":l.is_some()},
                "upper":{"value":{"num":r,"den":1},"closed":closed}
            })
        })
        .collect();
    json!({"kind":"interval_set","intervals":parts})
}

#[test]
fn variable_log_base() -> Result<()> {
    // x^log_{sqrt(x)}(a*x) = b^2; x=1 is a hole.
    for (a, b, x) in [(2, 2, None), (2, 6, Some(3)), (3, 12, Some(4))] {
        let omitted = if x.is_some() { roots(&[]) } else { roots(&[2]) };
        let bad = [roots(&[1]), roots(&[0]), roots(&[-1]), omitted];
        check(ab("log_power", a, b), roots(x.as_slice()), &bad)?;
    }
    Ok(())
}

#[test]
fn log_square_domain_and_completeness() -> Result<()> {
    let log = |arg: [i64; 3], base: [i64; 2]| json!({"family":"log_square","arg":arg,"base":base});
    for arg in [[3, -4, 2], [0, -3, 2], [-6, -1, 2], [-3, 1, 1], [9, -6, 2]] {
        let bad = [1, 0, -2, 3].map(|x| roots(&[x, 3]));
        check(log(arg, [0, 1]), roots(&[3]), &bad)?;
    }
    let half = json!({"num":1,"den":2});
    let three = json!({"num":3,"den":2});
    let set = |xs: Value| json!({"kind":"root_set","roots":xs});
    check(
        log([4, -4, 8], [1, 2]),
        set(json!([half, three])),
        &[set(json!([half])), set(json!([three, half])), roots(&[])],
    )?;
    check(log([4, 0, 0], [0, 1]), roots(&[2]), &[roots(&[-2, 2])])?;
    for arg in [[0, 0, 1], [2, 0, 0]] {
        reject(&envelope(log(arg, [0, 1]), roots(&[])))?;
    }
    Ok(())
}

#[test]
fn exponential_pole() -> Result<()> {
    // a^(x-1)/(b^x-1) < 0
    for (a, b) in [(3, 2), (2, 7)] {
        let ray = |end, closed| intervals(&[(None, end, closed)]);
        let bad = [ray(0, true), ray(1, false), intervals(&[])];
        check(ab("exp_ratio", a, b), ray(0, false), &bad)?;
    }
    Ok(())
}

#[test]
fn fourth_root_extrema() -> Result<()> {
    for (a, b, xs) in [
        (17, 2, vec![]),
        (8, 2, vec![-8, 8]),
        (16, 4, vec![0]),
        (128, 4, vec![-128, 128]),
    ] {
        let other = roots(if xs.is_empty() { &[0] } else { &[] });
        let bad = [roots(&[a]), roots(&[-a]), roots(&[a + 1]), other];
        check(ab("fourth_sum", a, b), roots(&xs), &bad)?;
    }
    reject(&envelope(ab("fourth_sum", 4, 2), roots(&[])))
}

#[test]
fn absolute_distance() -> Result<()> {
    check(
        ab("abs_squares", 0, 2),
        intervals(&[(Some(-2), 2, true)]),
        &[
            intervals(&[(Some(-2), 2, false)]),
            intervals(&[(Some(0), 2, true)]),
        ],
    )?;
    for (a, b) in [(2, 3), (1, 7)] {
        let left = (Some(-b), -a, true);
        let right = (Some(a), b, true);
        let bad = [
            intervals(&[right]),
            intervals(&[left, (Some(a), b, false)]),
            intervals(&[(Some(-b), b, true)]),
        ];
        check(ab("abs_squares", a, b), intervals(&[left, right]), &bad)?;
    }
    Ok(())
}

fn grid(den: i64, period: i64, offsets: &[i64]) -> Value {
    json!({"kind":"pi_grid","den":den,"period":period,"offsets":offsets})
}

#[test]
fn guarded_sine_ratio() -> Result<()> {
    for k in [1, 3] {
        let g = |xs: &[i64]| grid(4 * k, 8, xs);
        let bad = [grid(4 * k, 4, &[1, 3]), g(&[1]), g(&[0, 1, 3]), g(&[5, 7])];
        check(json!({"family":"sin_ratio","k":k}), g(&[1, 3]), &bad)?;
    }
    Ok(())
}

#[test]
fn bounded_cosine() -> Result<()> {
    for (a, b) in [(2, 3), (5, 8)] {
        check(ab("cos_bound", a, b), roots(&[]), &[roots(&[0])])?;
    }
    Ok(())
}

#[test]
fn principal_acot() -> Result<()> {
    for (k, xs) in [(5, vec![1, 5, 9]), (2, vec![1])] {
        let cot = |xs: &[i64]| json!({"kind":"cot_grid","den":2*k,"offsets":xs});
        let bad = [cot(&[]), cot(&[1, 5]), cot(&[0, 1]), cot(&[1, 5, 9, 13])];
        check(json!({"family":"acot_sine","k":k}), cot(&xs), &bad)?;
    }
    Ok(())
}

#[test]
fn open_trig_interval() -> Result<()> {
    for (n, xs) in [
        (3, vec![]),
        (4, vec![6, 7]),
        (5, vec![6, 7]),
        (6, vec![6, 7, 11]),
        (10, vec![6, 7, 11, 18, 19]),
    ] {
        let g = |xs: &[i64]| grid(6, 0, xs);
        let bad = [grid(6, 12, &xs), g(&[6]), g(&[0, 6, 7]), g(&[6, 7, 11, 18])];
        check(json!({"family":"sin_cos_window","n":n}), g(&xs), &bad)?;
    }
    Ok(())
}

#[test]
fn independent_periods_and_correlated_signs() -> Result<()> {
    for k in [1, 2] {
        let lattice = |px, py, pairs: &[[i64; 2]]| {
            json!({"kind":"sin_tan_grid",
            "den":4*k,"x_period":px,"y_period":py,"pairs":pairs})
        };
        let pairs = [[1, -1], [3, -1], [5, 1], [7, 1]];
        check(
            json!({"family":"sin_tan","k":k}),
            lattice(8, 1, &pairs),
            &[
                lattice(4, 1, &pairs),
                lattice(8, 2, &pairs),
                lattice(8, 1, &pairs[..3]),
                lattice(8, 1, &[[1, 1], [3, -1], [5, 1], [7, 1]]),
            ],
        )?;
    }
    Ok(())
}

fn q(num: i64, den: i64) -> Value {
    json!({"num":num,"den":den})
}

fn span(lo: Value, hi: Value) -> Value {
    json!({"lower":{"value":lo,"closed":false},"upper":{"value":hi,"closed":false}})
}

fn union(parts: &[Value]) -> Value {
    json!({"kind":"interval_set","intervals":parts})
}

#[test]
fn nested_log_strict_domain() -> Result<()> {
    // log_{x/A}(log_x(sqrt(A-x))) > 0, A=n(n+1).
    for (n, end) in [(2, 5), (3, 11), (255, 65279)] {
        let open = |l, r| union(&[span(q(l, 1), q(r, 1))]);
        let closed = intervals(&[(Some(n), end, true)]);
        let bad = [closed, open(1, end), open(n, end + 1), union(&[])];
        check(json!({"family":"nested_log","n":n}), open(n, end), &bad)?;
    }
    Ok(())
}

#[test]
fn power_strict_sign_changes_and_zero_base() -> Result<()> {
    // |x-b|^(2x²-(2b+1)x) > 1.
    for b in [3, 6, 255] {
        let tail = span(q(b + 1, 1), Value::Null);
        let head = span(Value::Null, q(0, 1));
        let mid = |x| span(q(b - 1, 1), x);
        let half = q(2 * b + 1, 2);
        let parts = [
            head.clone(),
            mid(q(b, 1)),
            span(q(b, 1), half.clone()),
            tail.clone(),
        ];
        let mut closed = union(&parts);
        closed["intervals"][2]["upper"]["closed"] = json!(true);
        let merged = union(&[head, mid(half), tail]);
        let bad = [closed, merged, union(&parts[1..]), union(&parts[..3])];
        check(json!({"family":"power","b":b}), union(&parts), &bad)?;
    }
    Ok(())
}

#[test]
fn radical_difference_rejects_the_extraneous_squared_branch() -> Result<()> {
    // sqrt(1-a*x)-sqrt(b+x)>1. The original boundary is (-9-sqrt(61))/8.
    let surd = |sign, rad| {
        json!({"kind":"surd_interval","lower":-5,
        "offset":-9,"coefficient":sign,"radicand":rad,"den":8})
    };
    let bad = [
        surd(1, 61),
        surd(-1, 60),
        intervals(&[(Some(-5), -2, false)]),
    ];
    check(ab("radical_difference", 3, 5), surd(-1, 61), &bad)?;
    // D=27 requires square extraction and a common factor of two to be removed.
    let reduced = json!({"kind":"surd_interval","lower":-13,
        "offset":-12,"coefficient":-3,"radicand":3,"den":2});
    let raw = json!({"kind":"surd_interval","lower":-13,
        "offset":-24,"coefficient":-2,"radicand":27,"den":4});
    check(ab("radical_difference", 1, 13), reduced, &[raw])?;
    for (a, b, top) in [(3, 4, q(-7, 4)), (3, 2, q(-1, 1)), (1, 4, q(-3, 1))] {
        let mut correct = union(&[span(q(-b, 1), top)]);
        let open = correct.clone();
        correct["intervals"][0]["lower"]["closed"] = json!(true);
        let mut closed = correct.clone();
        closed["intervals"][0]["upper"]["closed"] = json!(true);
        check(
            ab("radical_difference", a, b),
            correct,
            &[open, closed, union(&[])],
        )?;
    }
    Ok(())
}

#[test]
fn exp_quadratic_complete_positive_log_arguments() -> Result<()> {
    // c*u^(2x) + b*(uv)^x + a*v^(2x) = 0, coefficients [c,b,a].
    let eq = |u, v, coeffs: [i64; 3]| json!({"family":"exp_quadratic","u":u,"v":v,"coeffs":coeffs});
    let logs =
        |base: Value, args: &[Value]| json!({"kind":"log_roots","base":base,"arguments":args});
    let pair = [q(1, 2), q(3, 1)];
    let base = q(5, 2);
    let bad = [
        logs(q(2, 5), &pair),
        logs(q(10, 4), &pair),
        logs(q(-5, -2), &pair),
        logs(q(5, 0), &pair),
        logs(base.clone(), &[q(2, 4), q(3, 1)]),
        logs(base.clone(), &pair[..1]),
        logs(base.clone(), &[q(1, 2), q(2, 1)]),
        logs(base.clone(), &[q(3, 1), q(1, 2)]),
    ];
    for coeffs in [[3, -7, 2], [-3, 7, -2]] {
        check(eq(2, 5, coeffs), logs(base.clone(), &pair), &bad)?;
    }
    for coeffs in [[1, -2, 1], [-1, 0, 1], [0, -1, 1]] {
        let roots = |xs: &[Value]| logs(q(2, 1), xs);
        let bad = [
            roots(&[]),
            roots(&[q(1, 1), q(1, 1)]),
            roots(&[q(0, 1), q(1, 1)]),
        ];
        check(eq(3, 6, coeffs), roots(&[q(1, 1)]), &bad)?;
    }
    let empty = logs(q(2, 1), &[]);
    check(eq(1, 2, [1, 0, 1]), empty.clone(), &[roots(&[0])])?;
    for coeffs in [[-2, 0, 1], [0, 0, 0]] {
        reject(&envelope(eq(1, 2, coeffs), empty.clone()))?;
    }
    Ok(())
}

#[test]
fn radical_wire_rejects_bad_denominators_unknown_fields_and_small_budgets() -> Result<()> {
    let answer = json!({"kind":"surd_interval","lower":-5,
        "offset":-9,"coefficient":-1,"radicand":61,"den":8});
    let env = envelope(ab("radical_difference", 3, 5), answer);
    let claim = serde_json::from_value(env["claim"].clone())?;
    for den in [0, -8, i64::MIN] {
        let mut bad = env.clone();
        bad["claim"]["conclusion"]["den"] = json!(den);
        reject(&bad)?;
    }
    for path in ["/claim/problem/equation", "/claim/conclusion"] {
        let mut bad = env.clone();
        if let Some(node) = bad.pointer_mut(path) {
            node["trusted"] = json!(true);
        }
        assert!(matches!(
            verify_certificate_json(&bad.to_string(), &claim, &Budget::default()),
            Err(CertError::MalformedEnvelope(_))
        ));
    }
    let budget = Budget {
        max_nodes: 16,
        ..Budget::default()
    };
    assert!(matches!(
        verify_certificate_json(&env.to_string(), &claim, &budget),
        Err(CertError::BudgetExceeded(_))
    ));
    Ok(())
}
