//! Independent TCB tests in `math-cert` for Stage 17c:
//! deferred high integer powers and cell-wise shifted heterogeneous sums.
use super::{Result, apply, n, program, query, run, signs, with_levels, witness, x};
use math_cert::{CertError, real::*};

fn high_power_radical_request() -> Request {
    // x^1991 + 1 = sqrt(5 - x)
    let terms = vec![
        x(),
        n("1991"),
        apply(Op::Power, &[0, 1]), // 2: x^1991
        n("1"),
        apply(Op::Add, &[2, 3]), // 4: x^1991 + 1
        n("5"),
        apply(Op::Subtract, &[5, 0]), // 6: 5 - x
        apply(Op::Sqrt, &[6]),        // 7: sqrt(5 - x)
        apply(Op::Equal, &[4, 7]),    // 8: =
    ];
    query(Goal::Solve, vec![program(terms)])
}

fn with_sqrt_two_image(mut w: Witness) -> Witness {
    w.power_images.push(PowerImage {
        index: 2,
        source: vec!["-2".into(), "1".into()],
        image: vec!["-4".into(), "1".into()],
        separators: vec![],
    });
    w
}

#[test]
fn deferred_high_power_shifted_sum_replays_and_rejects_tampering() -> Result {
    use State::{False, True, Undefined};
    let q = high_power_radical_request();
    // Basis: x * (x - 1) * (x - 5) = x^3 - 6x^2 + 5x; roots 0, 1, 5.
    let valid = with_sqrt_two_image(with_levels(
        &["-1", "1"],
        &["0", "5", "-6", "1"],
        &["0", "1", "5"],
    ));
    assert_eq!(
        signs(&run(&q, &valid)?),
        [False, False, False, True, False, False, Undefined]
    );
    // Dropping either shift level must fail closed.
    for bad_levels in [
        &[][..],
        &["-1"][..],
        &["1"][..],
        &["-3", "3"][..],
        &["-1", "2"][..],
    ] {
        let bad = with_sqrt_two_image(with_levels(
            bad_levels,
            &["0", "5", "-6", "1"],
            &["0", "1", "5"],
        ));
        assert!(run(&q, &bad).is_err(), "bad levels {bad_levels:?}");
    }
    // Dropping the root cut x = 1 must fail closed.
    let missing_root =
        with_sqrt_two_image(with_levels(&["-1", "1"], &["0", "-5", "1"], &["0", "5"]));
    assert_eq!(
        run(&q, &missing_root),
        Err(CertError::TranscendentalSignUnproved)
    );
    // Dropping the radical domain boundary x = 5 must fail closed.
    let missing_domain =
        with_sqrt_two_image(with_levels(&["-1", "1"], &["0", "-1", "1"], &["0", "1"]));
    assert_eq!(
        run(&q, &missing_domain),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn punctured_shifted_sum_preserves_domain_hole() -> Result {
    use State::{False, Undefined};
    // x^1991 + (x - 1)/(x - 1) = sqrt(5 - x): x = 1 is a hole, NEVER a root.
    let terms = vec![
        x(),
        n("1991"),
        apply(Op::Power, &[0, 1]), // 2: x^1991
        n("1"),
        apply(Op::Subtract, &[0, 3]), // 4: x - 1
        apply(Op::Divide, &[4, 4]),   // 5: (x - 1)/(x - 1)
        apply(Op::Add, &[2, 5]),      // 6: lhs
        n("5"),
        apply(Op::Subtract, &[7, 0]), // 8: 5 - x
        apply(Op::Sqrt, &[8]),        // 9: sqrt(5 - x)
        apply(Op::Equal, &[6, 9]),    // 10: =
    ];
    let q = query(Goal::Solve, vec![program(terms)]);
    let w = with_sqrt_two_image(with_levels(
        &["-1", "1"],
        &["0", "5", "-6", "1"],
        &["0", "1", "5"],
    ));
    assert_eq!(
        signs(&run(&q, &w)?),
        [False, False, False, Undefined, False, False, Undefined]
    );
    Ok(())
}

#[test]
fn exponential_and_multi_root_shifted_sums_replay() -> Result {
    use State::{False, True};
    // 2^x + x = 3 -> unique root x = 1 (levels -2, 2).
    // Basis (x - 1)(x - 3) = x^2 - 4x + 3.
    let exp_lin = vec![
        n("2"),
        x(),
        apply(Op::Power, &[0, 1]), // 2: 2^x
        apply(Op::Add, &[2, 1]),   // 3: 2^x + x
        n("3"),
        apply(Op::Equal, &[3, 4]), // 5: = 3
    ];
    let q_exp = query(Goal::Solve, vec![program(exp_lin)]);
    let w_exp = with_levels(&["-2", "2"], &["3", "-4", "1"], &["1", "3"]);
    assert_eq!(
        signs(&run(&q_exp, &w_exp)?),
        [False, True, False, False, False]
    );
    let w_no_levels = witness(&["3", "-4", "1"], &["1", "3"]);
    assert_eq!(
        run(&q_exp, &w_no_levels),
        Err(CertError::TranscendentalSignUnproved)
    );

    // x^2000 + x^1998 = 2 -> two roots {-1, 1} (levels -2, 1).
    // Basis x*(x^2 - 1) = x^3 - x; roots -1, 0, 1.
    let even_pair = vec![
        x(),
        n("2000"),
        apply(Op::Power, &[0, 1]), // 2: x^2000
        n("1998"),
        apply(Op::Power, &[0, 3]), // 4: x^1998
        apply(Op::Add, &[2, 4]),   // 5: sum
        n("2"),
        apply(Op::Equal, &[5, 6]), // 7: = 2
    ];
    let q_even = query(Goal::Solve, vec![program(even_pair)]);
    let w_even = with_levels(&["-2", "1"], &["0", "-1", "0", "1"], &["-1", "0", "1"]);
    assert_eq!(
        signs(&run(&q_even, &w_even)?),
        [False, True, False, False, False, True, False]
    );
    Ok(())
}

#[test]
fn non_unit_high_power_comparison_fails_closed_without_budget_exhaustion() {
    // x^1991 = 2 must reject cleanly with UnsupportedOperator, not BudgetExceeded.
    let terms = vec![
        x(),
        n("1991"),
        apply(Op::Power, &[0, 1]),
        n("2"),
        apply(Op::Equal, &[2, 3]),
    ];
    let q = query(Goal::Solve, vec![program(terms)]);
    let w = witness(&["0", "1"], &["0"]);
    assert_eq!(run(&q, &w), Err(CertError::UnsupportedOperator));
}

#[test]
fn zero_huge_negative_power_stays_undefined_and_shifted_loops_are_metered() -> Result {
    // 0^(-100000) = 1 has empty domain and must not hit BudgetExceeded("exponent").
    let terms = vec![
        n("0"),
        n("100000"),
        apply(Op::Negate, &[1]),
        apply(Op::Power, &[0, 2]),
        n("1"),
        apply(Op::Equal, &[3, 4]),
    ];
    let q = query(Goal::Solve, vec![program(terms)]);
    let r = run(&q, &witness(&["1"], &[]))?;
    assert_eq!(signs(&r), [State::Undefined]);

    // Shifted-sum pair_pass and apply_tuple must respect tight operation limits.
    let exp_lin = vec![
        n("2"),
        x(),
        apply(Op::Power, &[0, 1]),
        apply(Op::Add, &[2, 1]),
        n("3"),
        apply(Op::Equal, &[3, 4]),
    ];
    let q_exp = query(Goal::Solve, vec![program(exp_lin)]);
    let w_many = with_levels(
        &["-5", "-4", "-3", "-2", "-1", "1", "2", "3", "4", "5"],
        &["3", "-4", "1"],
        &["1", "3"],
    );
    let tight = Limits {
        operations: 600,
        ..Limits::default()
    };
    assert_eq!(
        replay(&q_exp, &w_many, tight),
        Err(CertError::BudgetExceeded("operations"))
    );
    Ok(())
}
