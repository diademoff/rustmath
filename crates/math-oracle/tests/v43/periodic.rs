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

#[test]
fn redundant_long_period_does_not_inflate_a_complete_partition() {
    let mut answer = split_turns([2, 1]);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    let mut rare = families[0].clone();
    rare.period = expr(r"{2062*\pi}");
    families.push(rare);
    compare(ABS, answer.clone(), true);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    families.remove(1);
    compare(ABS, answer, false);
}

#[test]
fn mixed_partition_proves_coverage_despite_a_redundant_large_stride() {
    let mut answer = split_turns([4, 1]);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    // Even turns plus 1 and 3 mod 4 cover all turns. The extra stride is redundant.
    families[0].period = expr(r"{4*\pi}");
    families[2].period = expr(r"{2062*\pi}");
    compare(ABS, answer.clone(), true);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    families.remove(3);
    compare(ABS, answer, false);
}

#[test]
fn nested_turns_cover_the_whole_line_without_expanding_the_final_period() {
    let mut answer = solve(ABS);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    let original = families.pop().expect("second residue");
    let split = |i, stride| {
        let mut f = original.clone();
        let offset = Expr::mul(vec![Expr::int(i), original.period.clone()]);
        f.base = Expr::add(vec![original.base.clone(), offset]);
        f.period = Expr::mul(vec![Expr::int(stride), original.period.clone()]);
        f
    };
    // At depth k only the turns congruent to -1 modulo 2^k remain.
    for k in 1..=16 {
        families.push(split((1 << (k - 1)) - 1, 1 << k));
    }
    families.push(split(65535, 65536));
    compare(ABS, answer.clone(), true);
    if let Answer::PeriodicSet { families, .. } = &mut answer {
        *families.last_mut().expect("last class") = split(32767, 65536);
    }
    compare(ABS, answer, false);
}

#[test]
fn finite_box_canonicalizes_angles_without_wrapping_or_hiding_duplicates() {
    let input = super::generate(43)
        .into_iter()
        .find(|p| p.contains("{<({y}"))
        .expect("bounded system");
    let row = |x: &str| {
        [
            (SymbolId::new("x"), expr(x)),
            (SymbolId::new("y"), expr(r"{frac({\pi},{2})}")),
        ]
        .into()
    };
    let answer = |tuples| Answer::SolutionTuples {
        vars: vec![SymbolId::new("x"), SymbolId::new("y")],
        tuples,
        completeness: Completeness::Complete,
    };
    let mut tuples = vec![
        row("{atan({frac({1},{2})})+atan({frac({1},{3})})}"),
        row(r"{\pi-atan({frac({1},{2})})-atan({frac({1},{3})})}"),
    ];
    compare(&input, answer(tuples.clone()), true);
    tuples.push(row(r"{frac({\pi},{4})}"));
    compare(&input, answer(tuples.clone()), false);
    tuples.pop();
    tuples[0] = row(r"{frac({9*\pi},{4})}");
    compare(&input, answer(tuples), false);
}

#[test]
fn exact_arctangent_sum_can_describe_one_turn() {
    let mut answer = solve(ABS);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    families[0].period = expr("{8*(atan({frac({1},{2})})+atan({frac({1},{3})}))}");
    let mut shifted = families.clone();
    shifted[0].period = expr("{8*(atan({2})+atan({3}))}");
    compare(ABS, answer.clone(), true);
    if let Answer::PeriodicSet { families, .. } = &mut answer {
        *families = shifted;
    }
    // atan(2) + atan(3) = 3π/4, so the altered stride misses two turns in three.
    compare(ABS, answer, false);
}

#[test]
fn reciprocal_arctangents_preserve_the_logarithm_domain() {
    let problem = "{log({3*sin({x})-cos({x})},{2})+log({cos({x})},{2})=0}";
    let mut answer = solve(problem);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("periodic")
    };
    assert_eq!(families.len(), 2);
    families[0].base = expr(r"{frac({\pi},{4})}");
    families[1].base = expr(r"{frac({\pi},{2})-atan({frac({1},{2})})}");
    compare(problem, answer.clone(), true);
    if let Answer::PeriodicSet { families, .. } = &mut answer {
        families[1].base = expr(r"{-frac({\pi},{2})-atan({frac({1},{2})})}");
    }
    compare(problem, answer, false);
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
        "{acot({root2({2})})}",
    ] {
        compare(PAIR, tangent_pairs(angle, r"{2*\pi*k}", r"{\pi*m}"), true);
    }
}

#[test]
fn finite_trig_roots_are_listed_once_with_unit_multiplicity() {
    let answer = solve(ACOT);
    let bad_roots = [0, 2, 255].map(|m| {
        let mut bad = answer.clone();
        let Answer::RootSet { roots, .. } = &mut bad else {
            panic!("finite roots")
        };
        roots[0].multiplicity = m;
        bad
    });
    reject_all(ACOT, bad_roots);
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
fn school_acot_accepts_an_absolute_value_root() {
    let input = "{sin({2*acot({x})})=1}";
    let mut answer = solve(input);
    let Answer::RootSet { roots, .. } = &mut answer else {
        panic!("roots")
    };
    roots[0].expr = expr("{abs({-1})}");
    compare(input, answer, true);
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
    let magnitude = Expr::func(math_core::ast::FuncKind::Abs, vec![big]);
    let zero = Expr::mul(vec![Expr::int(0), magnitude]);
    roots[0].expr = Expr::add(vec![roots[0].expr.clone(), zero]);
    compare(ACOT, answer, false);
}
