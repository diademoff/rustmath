use super::*;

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
