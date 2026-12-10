//! End-to-end coverage for trigonometric equations and basic inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, MethodId, Opts, PeriodicFamily, PeriodicInterval,
    SymbolId,
};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str) -> math_core::Solution {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    solution
}

fn same(actual: &Expr, expected: &str) -> bool {
    let expected = expr(&format!("{{{expected}}}"));
    if actual == &expected {
        return true;
    }
    matches!((canon(actual), canon(&expected)), (Ok(left), Ok(right)) if left == right)
}

fn families(input: &str) -> Vec<PeriodicFamily> {
    let solution = solved(input);
    assert_eq!(solution.method, MethodId::TrigEquation, "{input}");
    match solution.answer {
        Answer::PeriodicSet { families, .. } => {
            assert!(!families.is_empty(), "{input}");
            families
        }
        other => panic!("{input}: unexpected answer {other:?}"),
    }
}

fn assert_families(input: &str, expected: &[(&str, &str)]) {
    let families = families(input);
    assert_eq!(families.len(), expected.len(), "{input}");
    for (family, (base, period)) in families.iter().zip(expected) {
        assert!(same(&family.base, base), "{input}: base {}", family.base);
        assert!(
            same(&family.period, period),
            "{input}: period {}",
            family.period
        );
    }
}

fn intervals(input: &str) -> Vec<PeriodicInterval> {
    let solution = solved(input);
    assert_eq!(solution.method, MethodId::TrigInequality, "{input}");
    match solution.answer {
        Answer::PeriodicIntervalSet { intervals, .. } => {
            assert!(!intervals.is_empty(), "{input}");
            intervals
        }
        other => panic!("{input}: unexpected answer {other:?}"),
    }
}

fn assert_interval(input: &str, lower: &str, upper: &str, period: &str) {
    let intervals = intervals(input);
    assert_eq!(intervals.len(), 1, "{input}");
    let interval = &intervals[0];
    assert!(
        same(&interval.lower, lower),
        "{input}: lower {}",
        interval.lower
    );
    assert!(
        same(&interval.upper, upper),
        "{input}: upper {}",
        interval.upper
    );
    assert!(
        same(&interval.period, period),
        "{input}: period {}",
        interval.period
    );
}

#[test]
fn basic_special_values_give_pi_rational_families() {
    assert_families(
        "{sin({x})=frac({1},{2})}",
        &[("pi/6", "2*pi"), ("5*pi/6", "2*pi")],
    );
    assert_families(
        "{cos({x})=frac({1},{2})}",
        &[("pi/3", "2*pi"), ("-pi/3", "2*pi")],
    );
    assert_families("{tan({x})=1}", &[("pi/4", "pi")]);
    assert_families("{cot({x})=root2({3})}", &[("pi/6", "pi")]);
    assert_eq!(
        solved("{sin({x})=frac({1},{2})}").confidence,
        Confidence::Proved
    );
}

#[test]
fn linear_argument_is_back_solved() {
    assert_families(
        "{sin({2x+pi})=frac({1},{2})}",
        &[("-5*pi/12", "pi"), ("-pi/12", "pi")],
    );
    assert_families("{tan({2x})=root2({3})}", &[("pi/6", "pi/2")]);
}

#[test]
fn general_inverse_trig_values_stay_numeric() {
    let solution = solved("{sin({x})=frac({1},{3})}");
    assert_eq!(solution.method, MethodId::TrigEquation);
    assert_eq!(solution.confidence, Confidence::Numeric);
    let Answer::PeriodicSet { families, .. } = solution.answer else {
        panic!("expected a periodic set");
    };
    assert_eq!(families.len(), 2);
    assert!(same(&families[0].base, "asin({frac({1},{3})})"));
    assert!(same(&families[1].base, "pi-asin({frac({1},{3})})"));
    assert!(same(&families[0].period, "2*pi"));
}

#[test]
fn quadratic_in_trig_merges_valid_roots() {
    assert_families("{sin({x})^2+sin({x})-2=0}", &[("pi/2", "2*pi")]);
    let families = families("{2*cos({x})^2-cos({x})-1=0}");
    assert_eq!(families.len(), 3);
}

#[test]
fn pythagorean_normalization_is_used() {
    let families = families("{sin({x})^2+cos({x})-1=0}");
    assert_eq!(families.len(), 3);
}

#[test]
fn homogeneous_and_auxiliary_forms() {
    assert_families("{sin({x})+cos({x})=0}", &[("-pi/4", "pi")]);
    assert_families("{sin({x})+cos({x})=1}", &[("0", "2*pi"), ("pi/2", "2*pi")]);
    let solution = solved("{sin({x})+2*cos({x})=1}");
    assert_eq!(solution.confidence, Confidence::Numeric);
    let Answer::PeriodicSet { families, .. } = solution.answer else {
        panic!("expected a periodic set");
    };
    assert_eq!(families.len(), 2);
}

#[test]
fn out_of_range_equations_have_no_solution() {
    for input in ["{sin({x})=2}", "{cos({2x})=-3}", "{sin({x})+cos({x})=2}"] {
        let solution = solved(input);
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert!(
            matches!(solution.answer, Answer::NoSolution { .. }),
            "{input}: {:?}",
            solution.answer
        );
    }
}

#[test]
fn basic_inequalities_use_principal_periods() {
    assert_interval("{sin({x})>frac({1},{2})}", "pi/6", "5*pi/6", "2*pi");
    assert_interval("{sin({x})<=frac({1},{2})}", "5*pi/6", "13*pi/6", "2*pi");
    assert_interval("{cos({x})>=frac({1},{2})}", "-pi/3", "pi/3", "2*pi");
    assert_interval("{tan({x})<1}", "-pi/2", "pi/4", "pi");
}

#[test]
fn inequality_boundary_cases() {
    let solution = solved("{sin({x})>2}");
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
    let interval = &intervals("{cos({x})>=-1}")[0];
    assert!(interval.lower_closed && interval.upper_closed);
    assert!(same(&interval.period, "2*pi"));
}

#[test]
fn forged_base_angle_is_rejected() {
    let mut solution = solved("{sin({x})=frac({1},{2})}");
    if let Answer::PeriodicSet { families, .. } = &mut solution.answer {
        families[0].base = expr("{pi/4}");
    }
    assert!(!verify(&solution).passed());
}

#[test]
fn forged_period_is_rejected() {
    let mut solution = solved("{sin({x})=frac({1},{2})}");
    if let Answer::PeriodicSet { families, .. } = &mut solution.answer {
        families[0].period = expr("{pi}");
    }
    assert!(!verify(&solution).passed());
}

#[test]
fn forged_interval_is_rejected() {
    let mut solution = solved("{sin({x})>frac({1},{2})}");
    if let Answer::PeriodicIntervalSet { intervals, .. } = &mut solution.answer {
        intervals[0].upper = expr("{11*pi/6}");
    }
    assert!(!verify(&solution).passed());
}

#[test]
fn periodic_answers_keep_explicit_targets() {
    let solution = solved("{cos({3x})=0}");
    assert_eq!(solution.target_vars, vec![SymbolId::new("x")]);
    let Answer::PeriodicSet {
        completeness,
        families,
        ..
    } = solution.answer
    else {
        panic!("expected a periodic set");
    };
    assert_eq!(completeness, Completeness::Complete);
    assert_eq!(families[0].param, SymbolId::new("k"));
}

#[test]
fn double_angle_and_factored_trig_equations_are_proved() {
    let cos2_sin = solved("{cos({2*x})=sin({x})}");
    assert_eq!(cos2_sin.confidence, Confidence::Proved);
    assert_eq!(families("{cos({2*x})=sin({x})}").len(), 3);

    let sin2_cos = solved("{sin({2*x})=cos({x})}");
    assert_eq!(sin2_cos.confidence, Confidence::Proved);
    assert_families(
        "{sin({2*x})=cos({x})}",
        &[
            ("pi/2", "2*pi"),
            ("-pi/2", "2*pi"),
            ("pi/6", "2*pi"),
            ("5*pi/6", "2*pi"),
        ],
    );

    let cos2_cos = solved("{cos({2*x})=cos({x})}");
    assert_eq!(cos2_cos.confidence, Confidence::Proved);
    assert_eq!(families("{cos({2*x})=cos({x})}").len(), 3);

    let sin2_sin = solved("{sin({2*x})=sin({x})}");
    assert_eq!(sin2_sin.confidence, Confidence::Proved);
    assert_families(
        "{sin({2*x})=sin({x})}",
        &[
            ("0", "2*pi"),
            ("pi", "2*pi"),
            ("pi/3", "2*pi"),
            ("-pi/3", "2*pi"),
        ],
    );

    let sin2_out_of_range_branch = solved("{sin({2*x})=3*cos({x})}");
    assert_eq!(sin2_out_of_range_branch.confidence, Confidence::Proved);
    assert_families(
        "{sin({2*x})=3*cos({x})}",
        &[("pi/2", "2*pi"), ("-pi/2", "2*pi")],
    );

    let product_one = solved("{2*sin({x})*cos({x})=1}");
    assert_eq!(product_one.confidence, Confidence::Proved);
    assert_families("{2*sin({x})*cos({x})=1}", &[("pi/4", "pi")]);

    assert_families(
        "{2*sin({x})*cos({x})=frac({1},{2})}",
        &[("pi/12", "pi"), ("5*pi/12", "pi")],
    );

    let mut forged = solved("{sin({2*x})=cos({x})}");
    if let Answer::PeriodicSet { families, .. } = &mut forged.answer {
        families[0].base = expr("{pi/4}");
    }
    assert!(!verify(&forged).passed());
}

#[test]
fn equal_trig_and_cofunction_equations_solve_and_prune_subsets() {
    assert_families(
        "{sin({4*x})=sin({x})}",
        &[("0", "2*pi/3"), ("pi/5", "2*pi/5")],
    );
    assert_families("{sin({3*x})=sin({x})}", &[("0", "pi"), ("pi/4", "pi/2")]);
    assert_eq!(
        solved("{sin({3*x})=sin({x})}").confidence,
        Confidence::Proved
    );

    assert_families("{sin({3*x})=cos({x})}", &[("pi/8", "pi/2"), ("pi/4", "pi")]);
    assert_families(
        "{sin({4*x})=cos({x})}",
        &[("pi/10", "2*pi/5"), ("pi/6", "2*pi/3")],
    );

    // cos(3x) = cos(x) prunes k*pi inside (pi/2)*k and proves exactly.
    let cos3 = solved("{cos({3*x})=cos({x})}");
    assert_eq!(cos3.confidence, Confidence::Proved);
    assert_families("{cos({3*x})=cos({x})}", &[("0", "pi/2")]);

    // Identity sin(x) = -sin(-x) must not emit a partial periodic set.
    assert!(solve(&expr("{sin({x})=-sin({-x})}"), &Opts::new()).is_err());

    let mut forged = solved("{sin({3*x})=cos({x})}");
    if let Answer::PeriodicSet { families, .. } = &mut forged.answer {
        families[0].base = expr("{pi/3}");
    }
    assert!(!verify(&forged).passed());
}

#[test]
fn surd_auxiliary_angle_equations_are_proved() {
    let sol = solved("{root2({3})*sin({x})+cos({x})=1}");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert_families(
        "{root2({3})*sin({x})+cos({x})=1}",
        &[("0", "2*pi"), ("2*pi/3", "2*pi")],
    );
    let sol2 = solved("{sin({x})+root2({3})*cos({x})=1}");
    assert_eq!(sol2.confidence, Confidence::Proved);
    let empty = solved("{root2({3})*sin({x})+cos({x})=3}");
    assert_eq!(empty.confidence, Confidence::Proved);
    assert!(matches!(empty.answer, Answer::NoSolution { .. }));
}

#[test]
fn equal_tangent_equations_filter_poles_and_prove() {
    let t3 = solved("{tan({3*x})=tan({x})}");
    assert_eq!(t3.confidence, Confidence::Proved);
    assert_families("{tan({3*x})=tan({x})}", &[("0", "pi")]);
    assert_families("{tan({2*x})=tan({x})}", &[("0", "pi")]);
    assert_families("{tan({4*x})=tan({x})}", &[("0", "pi/3")]);

    let cot2 = solved("{cot({2*x})=cot({x})}");
    assert_eq!(cot2.confidence, Confidence::Proved);
    assert!(matches!(cot2.answer, Answer::NoSolution { .. }));

    let cot3 = solved("{cot({3*x})=cot({x})}");
    assert_eq!(cot3.confidence, Confidence::Proved);
    assert_families("{cot({3*x})=cot({x})}", &[("pi/2", "pi")]);

    // Forging NoSolution on cot(3x) = cot(x) must fail verification.
    let mut forged = cot2.clone();
    forged.problem = expr("{cot({3*x})=cot({x})}");
    assert!(!verify(&forged).passed());
}

#[test]
fn affine_trig_inequalities_solve_and_verify() {
    assert_interval("{cos({x})+frac({1},{2})<=0}", "2*pi/3", "4*pi/3", "2*pi");
    assert_interval("{root2({3})*tan({x})+1>=0}", "-pi/6", "pi/2", "pi");
}
