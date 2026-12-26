use super::{
    ABS, ACOT, Answer, Completeness, Expr, MathConst, PAIR, SymbolId, compare, expr, reject_all,
    solve,
};

fn split_turns(strides: [i64; 2]) -> Answer {
    let mut answer = solve(ABS);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    let original = std::mem::take(families);
    assert_eq!(original.len(), 2);
    for (f, n) in original.into_iter().zip(strides) {
        for i in 0..n {
            let mut residue = f.clone();
            let offset = Expr::mul(vec![Expr::int(i), f.period.clone()]);
            residue.base = Expr::add(vec![f.base.clone(), offset]);
            residue.period = Expr::mul(vec![Expr::int(n), f.period.clone()]);
            families.push(residue);
        }
    }
    answer
}

#[test]
fn split_turns_require_all_residue_classes_even_with_coprime_strides() {
    for strides in [[2, 2], [31, 33]] {
        let mut answer = split_turns(strides);
        compare(ABS, answer.clone(), true);
        let Answer::PeriodicSet { families, .. } = &mut answer else {
            panic!("periodic")
        };
        families.pop();
        compare(ABS, answer, false);
    }
}

fn tangent_pairs(angle: &str, x_stride: &str, y_stride: &str) -> Answer {
    let tuples = [1, 3, 5, 7]
        .into_iter()
        .map(|n| {
            let base = Expr::mul(vec![Expr::rat(n, 4), Expr::constant(MathConst::Pi)]);
            let x = Expr::add(vec![base, expr(x_stride)]);
            let sign = Expr::int(if n < 4 { -1 } else { 1 });
            let y = Expr::add(vec![Expr::mul(vec![sign, expr(angle)]), expr(y_stride)]);
            [(SymbolId::new("x"), x), (SymbolId::new("y"), y)].into()
        })
        .collect();
    Answer::SolutionTuples {
        vars: vec![SymbolId::new("x"), SymbolId::new("y")],
        tuples,
        completeness: Completeness::Complete,
    }
}

#[test]
fn equivalent_inverse_angles_preserve_the_exact_periodic_set() {
    for angle in [
        "{asin({frac({1},{root2({3})})})}",
        "{acos({root2({frac({2},{3})})})}",
    ] {
        compare(PAIR, tangent_pairs(angle, r"{2*\pi*k}", r"{\pi*m}"), true);
    }
}

#[test]
fn repeated_parameter_in_a_linear_stride_is_valid() {
    let angle = "{atan({frac({1},{root2({2})})})}";
    compare(PAIR, tangent_pairs(angle, r"{\pi*(k+k)}", r"{\pi*m}"), true);
}

#[test]
fn tangent_poles_and_missing_or_coupled_turns_are_rejected() {
    let angle = "{atan({frac({1},{root2({2})})})}";
    let pair = |a, dy| tangent_pairs(a, r"{2*\pi*k}", dy);
    compare(PAIR, pair(angle, r"{\pi*m}"), true);
    let bad = [
        pair(r"{frac({\pi},{2})}", r"{\pi*m}"),
        pair(angle, r"{2*\pi*m}"),
        pair(angle, r"{\pi*k}"),
        pair(angle, r"{\pi*m+frac({1},{1000000000000})}"),
    ];
    reject_all(PAIR, bad);
}

#[test]
fn sound_only_claims_do_not_certify_completeness() {
    for input in [ABS, PAIR, ACOT] {
        let mut answer = solve(input);
        let completeness = match &mut answer {
            Answer::PeriodicSet { completeness, .. }
            | Answer::SolutionTuples { completeness, .. }
            | Answer::RootSet { completeness, .. } => completeness,
            _ => panic!("missing completeness claim"),
        };
        *completeness = Completeness::SoundOnly;
        let full = answer.clone();
        match &mut answer {
            Answer::PeriodicSet { families, .. } => {
                families.pop();
            }
            Answer::SolutionTuples { tuples, .. } => {
                tuples.pop();
            }
            Answer::RootSet { roots, .. } => {
                roots.pop();
            }
            _ => panic!("missing completeness claim"),
        }
        reject_all(input, [full, answer]);
    }
}

#[test]
fn cancelling_an_oversized_intermediate_does_not_skip_the_budget() {
    let mut answer = solve(ACOT);
    let Answer::RootSet { roots, .. } = &mut answer else {
        panic!("roots")
    };
    let mut big = Expr::int(1_000_000_000_000_000_000);
    for _ in 0..9 {
        big = Expr::pow(big, Expr::int(2));
    }
    let zero = Expr::mul(vec![Expr::int(0), big]);
    roots[0].expr = Expr::add(vec![roots[0].expr.clone(), zero]);
    compare(ACOT, answer, false);
}
