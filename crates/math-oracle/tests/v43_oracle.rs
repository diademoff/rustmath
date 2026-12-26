//! Differential contract for v4.3. The checker receives no solver proof or expected answer.
#![allow(clippy::expect_used, clippy::panic)]

use std::collections::BTreeSet;

use math_core::{
    Answer, Bound, Completeness, Expr, Interval, MathConst, Opts, SymbolId, parse_protocol,
    solve_with_report, to_expr,
};
use math_oracle::v43::{check, generate};

#[path = "v43/intervals.rs"]
mod intervals;
#[path = "v43/periodic.rs"]
mod periodic;

const PRODUCT: &str = r"{(1+2*cos({x}))*root2({sin({x+frac({\pi},{4})})})=0}";
const MINUS_PRODUCT: &str = r"{(1-2*cos({x}))*root2({sin({x+frac({\pi},{4})})})=0}";
const ABS: &str = "{frac({abs({sin({x})})},{sin({x})})=1-cos({2*x})}";
const RADICAL: &str = "{root2({1-cos({2*x})})=sin({2*x})}";
const ACOT: &str = "{sin({5*acot({x})})=1}";
const PAIR: &str = "{system({=({sin({x})+tan({y})},{0})},{=({(sin({x}))^2+(tan({y}))^2},{1})})}";
const GUARDED_PAIR: &str =
    "{system({=({root2({sin({x})})*cos({y})},{0})},{=({2*(sin({x}))^2-cos({2*y})-2},{0})})}";
const LOG: &str = "{log({log({root2({6-x})},{x})},{frac({x},{6})})>0}";
const POWER: &str = "{abs({x-3})^(2*x^2-7*x)>1}";

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).expect("protocol")).expect("typed expression")
}

fn solve(input: &str) -> Answer {
    let mut opts = Opts::default();
    if !input.starts_with("{system(") {
        opts = opts.with_target_var(SymbolId::new("x"));
    }
    let (solution, report) =
        solve_with_report(&expr(input), &opts).unwrap_or_else(|error| panic!("{input}: {error:?}"));
    assert!(report.passed(), "{input}: {report:?}");
    solution.answer
}

fn compare(input: &str, answer: Answer, expected: bool) {
    let result = check(&[(input.to_owned(), answer)]).expect("supported SymPy comparison");
    assert_eq!(result.sympy_version, "1.14.0");
    assert_eq!(result.total, 1);
    assert_eq!(result.agreed, usize::from(expected), "{input}: {result:?}");
    assert_eq!(result.disagreements.len(), usize::from(!expected));
    for failure in result.disagreements {
        assert!(!failure.detail.is_empty());
    }
}

#[test]
fn seeded_corpus_is_reproducible_and_every_case_agrees() {
    let mut inputs = BTreeSet::new();
    for seed in 0..=64 {
        let batch = generate(seed);
        assert_eq!(batch, generate(seed));
        let unique: BTreeSet<_> = batch.iter().map(String::as_str).collect();
        assert_eq!(unique.len(), batch.len());
        for required in [PRODUCT, ABS, RADICAL, ACOT, PAIR, GUARDED_PAIR, LOG, POWER] {
            assert!(unique.contains(required), "seed {seed}: missing {required}");
        }
        inputs.extend(batch);
    }
    assert_ne!(generate(43), generate(44));
    assert!(inputs.len() >= 65);
    assert!(!inputs.contains(MINUS_PRODUCT), "known solver gap");
    let cases: Vec<_> = inputs.into_iter().map(|p| (p.clone(), solve(&p))).collect();
    for k in 2_usize..=10 {
        let input = format!("{{sin({{{k}*acot({{x}})}})=1}}");
        let Some((_, Answer::RootSet { roots, .. })) = cases.iter().find(|(p, _)| p == &input)
        else {
            panic!("missing finite roots for {input}");
        };
        // Exactly ceil(k/2) angles (pi/2 + 2*pi*j)/k lie in (0, pi).
        assert_eq!(roots.len(), k.div_ceil(2), "{input}");
        assert!(roots.iter().all(|r| r.multiplicity == 1), "{input}");
    }
    let result = check(&cases).expect("generated cases must be supported");
    assert_eq!(result.sympy_version, "1.14.0");
    assert_eq!(result.total, cases.len());
    assert!(result.all_agreed(), "{result:?}");
}

#[test]
fn minus_product_is_checked_independently_of_solver_support() {
    // Only borrow a non-exhaustive family container, then replace every value.
    let mut answer = solve(PRODUCT);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("expected periodic families");
    };
    let mut family = families[0].clone();
    families.clear();
    family.param = SymbolId::new("k");
    family.base = expr(r"{frac({3*\pi},{4})}");
    family.period = Expr::constant(MathConst::Pi);
    families.push(family.clone());
    family.base = expr(r"{frac({\pi},{3})}");
    family.period = expr(r"{2*\pi}");
    families.push(family.clone());
    compare(MINUS_PRODUCT, answer.clone(), true);
    // The other cosine root makes the radicand negative.
    family.base = expr(r"{frac({5*\pi},{3})}");
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("expected periodic families");
    };
    families.push(family);
    compare(MINUS_PRODUCT, answer, false);
}

#[test]
fn changed_input_cannot_cancel_away_a_domain_hole() {
    for changed in [
        "{frac({x},{x})*sin({5*acot({x})})=1}",
        "{sin({5*acot({x})})+0*frac({1},{x})=1}",
    ] {
        let error = check(&[(changed.to_owned(), solve(ACOT))])
            .expect_err("the extra denominator excludes the root x = 0");
        assert!(
            matches!(error, math_oracle::OracleError::InvalidCorpus(message) if message.contains(changed))
        );
    }
}

#[test]
fn periodic_tuple_cannot_cancel_a_parameter_pole() {
    let mut answer = solve(PAIR);
    let Answer::SolutionTuples { tuples, .. } = &mut answer else {
        panic!("expected periodic tuples");
    };
    let coordinate = tuples[0]
        .get_mut(&SymbolId::new("x"))
        .expect("x coordinate");
    let symbols = coordinate.free_symbols();
    let param = Expr::Symbol(symbols.iter().next().expect("integer parameter").clone());
    *coordinate = Expr::mul(vec![
        coordinate.clone(),
        param.clone(),
        Expr::pow(param, Expr::int(-1)),
    ]);
    compare(PAIR, answer, false);
}

#[test]
fn constants_cannot_hide_a_denominator_or_a_nonreal_subexpression() {
    let mut cases = Vec::new();
    for factor in ["{frac({x},{x})}", "{(-1)*(root2({-1}))^2}", "{0^0}"] {
        let mut bad = solve(ACOT);
        let Answer::RootSet { roots, .. } = &mut bad else {
            panic!("expected finite roots");
        };
        roots[0].expr = Expr::mul(vec![roots[0].expr.clone(), expr(factor)]);
        cases.push((ACOT.to_owned(), bad));
    }
    let result = check(&cases).expect("invalid answers are disagreements");
    assert_eq!(result.disagreements.len(), cases.len());
}

#[test]
fn periodic_solution_must_target_x_and_use_a_distinct_parameter() {
    let answer = solve(ABS);
    for wrong_target in [true, false] {
        let mut bad = answer.clone();
        let Answer::PeriodicSet { var, families, .. } = &mut bad else {
            panic!("expected periodic families");
        };
        if wrong_target {
            *var = SymbolId::new("y");
        } else {
            families[0].param = var.clone();
        }
        compare(ABS, bad, false);
    }
}

#[test]
fn shared_decoder_uses_school_acot_for_negative_zero_and_positive_arguments() {
    let mut answer = solve(ABS);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("expected periodic families");
    };
    let mut template = families[0].clone();
    template.period = expr("{4*acot({0})}");
    families.clear();
    for angle in ["{acot({1})}", "{acot({-1})}"] {
        template.base = expr(angle);
        families.push(template.clone());
    }
    compare(ABS, answer, true);
}

#[test]
fn school_acot_needs_all_three_angles_in_zero_to_pi() {
    // cot(pi/10), cot(pi/2), cot(9*pi/10).
    let Answer::RootSet { mut roots, .. } = solve(ACOT) else {
        panic!("expected finite acot roots");
    };
    let template = roots.first().expect("at least one root").clone();
    roots.clear();
    for value in [
        "{root2({5+2*root2({5})})}",
        "{0}",
        "{-root2({5+2*root2({5})})}",
    ] {
        let mut root = template.clone();
        root.expr = expr(value);
        roots.push(root);
    }
    let answer = |roots| Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    };
    compare(ACOT, answer(roots.clone()), true);
    roots.pop();
    compare(ACOT, answer(roots.clone()), false);
    roots.push(roots[0].clone());
    compare(ACOT, answer(roots), false);
}

#[test]
fn rejects_invalid_guard_pole_squaring_and_missing_periods() {
    let pi = Expr::constant(MathConst::Pi);
    for (input, invalid) in [
        (PRODUCT, Expr::mul(vec![Expr::rat(4, 3), pi.clone()])),
        (ABS, Expr::int(0)),
        (RADICAL, Expr::mul(vec![Expr::rat(3, 4), pi.clone()])),
    ] {
        let mut answer = solve(input);
        compare(input, answer.clone(), true);
        let Answer::PeriodicSet { families, .. } = &mut answer else {
            panic!("expected periodic families for {input}");
        };
        let mut extra = families[0].clone();
        extra.base = invalid;
        extra.period = Expr::mul(vec![Expr::int(2), pi.clone()]);
        families.push(extra);
        compare(input, answer, false);
    }
    let mut answer = solve(ABS);
    let Answer::PeriodicSet { families, .. } = &mut answer else {
        panic!("expected periodic families");
    };
    for family in families {
        family.period = Expr::mul(vec![Expr::int(2), family.period.clone()]);
    }
    compare(ABS, answer, false);
}

#[test]
fn periodic_pairs_require_independent_parameters_and_full_coverage() {
    for input in [PAIR, GUARDED_PAIR] {
        let answer = solve(input);
        compare(input, answer.clone(), true);
        for remove in [true, false] {
            let mut bad = answer.clone();
            let Answer::SolutionTuples { tuples, .. } = &mut bad else {
                panic!("expected solution tuples for {input}");
            };
            if remove {
                tuples.pop();
            } else {
                // A tangent pole for PAIR, a valid but incomplete slice for GUARDED_PAIR.
                for tuple in tuples {
                    tuple.insert(SymbolId::new("y"), expr(r"{frac({\pi},{2})}"));
                }
            }
            compare(input, bad, false);
        }
    }
}

#[test]
fn finite_box_checks_boundary_targets_and_hidden_symbols() {
    let input = generate(43)
        .into_iter()
        .find(|p| p.contains("{<({y}"))
        .expect("bounded system");
    let answer = solve(&input);
    compare(&input, answer.clone(), true);
    let mut cases = Vec::new();
    for mutation in ["boundary", "duplicate", "target", "coordinate", "hidden"] {
        let mut bad = answer.clone();
        let Answer::SolutionTuples { vars, tuples, .. } = &mut bad else {
            panic!("expected finite tuples");
        };
        let y = SymbolId::new("y");
        match mutation {
            "boundary" => {
                let mut extra = tuples[0].clone();
                extra.insert(y, expr(r"{frac({3*\pi},{2})}"));
                tuples.push(extra);
            }
            "duplicate" => tuples.push(tuples[0].clone()),
            "target" => vars[0] = SymbolId::new("z"),
            "coordinate" => {
                let value = tuples[0].remove(&y).expect("y coordinate");
                tuples[0].insert(SymbolId::new("z"), value);
            }
            _ => {
                let value = tuples[0].get_mut(&y).expect("y coordinate");
                *value = Expr::add(vec![value.clone(), expr("{x-x}")]);
            }
        }
        cases.push((input.clone(), bad));
    }
    let result = check(&cases).expect("invalid finite tuples are disagreements");
    assert_eq!(result.disagreements.len(), cases.len());
}

#[test]
fn strict_inequalities_exclude_undefined_bases_and_equality() {
    for (input, points) in [(LOG, [1, 6]), (POWER, [3, 4])] {
        let answer = solve(input);
        compare(input, answer.clone(), true);
        for point in points {
            let mut bad = answer.clone();
            let Answer::IntervalSet { intervals, .. } = &mut bad else {
                panic!("expected intervals for {input}");
            };
            intervals.push(Interval::point(Expr::int(point)));
            compare(input, bad, false);
        }
    }
}

#[test]
fn unsupported_inputs_are_explicit_errors() {
    let error = check(&[("{sin({x^x})=x}".to_owned(), solve(ACOT))])
        .expect_err("unknown problem must not count as a mathematical disagreement");
    assert!(format!("{error:?}").contains("sin({x^x})"));
}

fn reject_all(input: &str, answers: impl IntoIterator<Item = Answer>) {
    let batch: Vec<_> = answers.into_iter().map(|a| (input.to_owned(), a)).collect();
    let result = check(&batch).expect("invalid candidates must be disagreements");
    assert_eq!(
        result.disagreements.len(),
        batch.len(),
        "{input}: {result:?}"
    );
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
