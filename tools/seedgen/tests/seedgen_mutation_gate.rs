//! Systematic mutation-transformer kill-rate gate and adversarial nasty-case suite.
//!
//! Tests `oracle_check::check_case` in isolation (zero calls to `math_core::verify`)
//! across all active generator families and 11 systematic mutation classes.

#![forbid(unsafe_code)]

mod mutation_support;
mod oracle_support;

use std::collections::BTreeMap;

use math_core::ast::{Answer, Bound, Expr, Interval};
use mutation_support::MutationClass;
use mutation_support::runner::{ClassStats, run_family_seed};
use oracle_support::{TestResult, case, verdict_full, verdict_with};
use seedgen::oracle_check::{MismatchCode, RenderedCard};
use seedgen::registry::{all_families, build_family};
use seedgen::truth::{BuiltCase, PlantedLinEq, PlantedTruth};
use seedgen::{AnswerKind, ExpectedOutcome, ProblemOpts, Tier};

const SEEDS_PER_FAMILY: usize = 6;

#[test]
fn systematic_mutation_transformers_achieve_90_percent_kill_rate() -> TestResult {
    let mut stats: BTreeMap<MutationClass, ClassStats> = BTreeMap::new();
    let mut active_families = 0usize;
    for &spec in all_families() {
        if spec.tier == Tier::T7 {
            continue;
        }
        active_families += 1;
        let mut fam_total = 0usize;
        for k in 0..SEEDS_PER_FAMILY {
            fam_total += run_family_seed(spec, k, SEEDS_PER_FAMILY, &mut stats)?;
        }
        assert!(fam_total > 0, "family {} had 0 mutations applied", spec.id);
    }
    assert!(active_families >= 75, "expected >= 75 active families");

    let (mut total_applied, mut total_killed) = (0usize, 0usize);
    for &class in MutationClass::ALL {
        let st = stats
            .get(&class)
            .ok_or_else(|| format!("dead mutation class {}", class.slug()))?;
        assert!(
            st.applied >= 5 && st.killed * 10 >= st.applied * 9,
            "class {} failed gate ({}/{}): survivors={:?}",
            class.slug(),
            st.killed,
            st.applied,
            st.survivors
        );
        println!(
            "mutation_class {:<28}: {:>4}/{:<4} killed ({:.1}%)",
            class.slug(),
            st.killed,
            st.applied,
            (st.killed as f64 * 100.0) / (st.applied as f64)
        );
        total_applied += st.applied;
        total_killed += st.killed;
    }
    println!(
        "mutation_total {:<28}: {:>4}/{:<4} killed ({:.1}%)",
        "ALL_11_CLASSES",
        total_killed,
        total_applied,
        (total_killed as f64 * 100.0) / (total_applied as f64)
    );
    assert!(total_killed * 10 >= total_applied * 9);
    Ok(())
}

#[test]
fn antiderivative_constant_invariance_and_perturbation() -> TestResult {
    for fam_id in ["m3_int_poly", "m3_int_parts", "m3_int_partial_frac"] {
        let spec = seedgen::find_family(fam_id).ok_or_else(|| format!("missing {fam_id}"))?;
        let (_, built) = build_family(spec, 1, 4_000, None, None)?;
        let plus_const = verdict_with(&built, |sol| {
            if let Answer::Antiderivative { expr, .. } = &mut sol.answer {
                *expr = Expr::add(vec![expr.clone(), Expr::int(42)]);
            }
        })?;
        assert_eq!(plus_const, None, "{fam_id}: +C must remain valid");
        let plus_var = verdict_with(&built, |sol| {
            if let Answer::Antiderivative { expr, .. } = &mut sol.answer {
                *expr = Expr::add(vec![expr.clone(), Expr::sym("x")]);
            }
        })?;
        assert_eq!(plus_var, Some(MismatchCode::Value));
    }
    Ok(())
}

#[test]
fn adversarial_parametric_alt_underdet_and_render_mutations() -> TestResult {
    check_parametric_and_alt_mutations()?;
    check_complement_and_underdet()?;
    check_multiplicity_and_render_traps()
}

fn check_parametric_and_alt_mutations() -> TestResult {
    let param_spec = seedgen::find_family("m2_param_quad_eq").ok_or("missing m2_param_quad_eq")?;
    let (_, param_built) = build_family(param_spec, 2, 5_000, None, None)?;
    let base_sol = oracle_support::solve_protocol(&param_built.protocol, &param_built.opts)?;
    let Answer::Conditional { branches } = &base_sol.answer else {
        return Err("expected Conditional".to_owned());
    };
    assert!(branches.len() >= 3);
    for idx in 0..branches.len() {
        let res = verdict_with(&param_built, |sol| {
            if let Answer::Conditional { branches } = &mut sol.answer
                && let Some(b) = branches.get_mut(idx)
            {
                match b.answer.as_mut() {
                    Answer::RootSet { roots, .. } => {
                        if let Some(r) = roots.first_mut() {
                            r.expr = Expr::add(vec![r.expr.clone(), Expr::int(1)]);
                        }
                    }
                    _ => *b.answer = Answer::Identity(math_core::ast::Domain::real()),
                }
            }
        })?;
        assert!(res.is_some(), "unprobed parametric branch #{idx}");
    }

    let sys_spec = seedgen::find_family("m2_sys_general").ok_or("missing m2_sys_general")?;
    let (_, sys_built) = build_family(sys_spec, 0, 3_000, None, None)?;
    let alt_val = verdict_with(&sys_built, |sol| {
        if let Some(Answer::SystemSolution { assignments, .. }) =
            sol.alternatives.last_mut().map(|a| &mut a.answer)
            && let Some((_, e)) = assignments.iter_mut().next()
        {
            *e = Expr::add(vec![e.clone(), Expr::int(1)]);
        }
    })?;
    assert_eq!(alt_val, Some(MismatchCode::SystemValue));
    let alt_parity = verdict_full(
        &sys_built,
        |_| {},
        |v| {
            if let Some(alt) = v.en_alts.last_mut() {
                alt.steps.pop();
            }
        },
    )?;
    assert_eq!(alt_parity, Some(MismatchCode::StepParity));
    Ok(())
}

fn check_complement_and_underdet() -> TestResult {
    // Set-theoretic complement (-inf, -2] U [2, +inf) on {x^2-4<0} preserves endpoints -2, 2.
    let ineq = case(
        "{x^2-4<0}",
        ExpectedOutcome::Solved(AnswerKind::IntervalSet),
        PlantedTruth::Inequality {
            probes: vec![(-3.0, false), (0.0, true), (3.0, false)],
            boundaries: vec![(-2.0, false), (2.0, false)],
        },
    );
    let comp = verdict_with(&ineq, |sol| {
        if let Answer::IntervalSet { intervals, .. } = &mut sol.answer
            && let (Ok(left), Ok(right)) = (
                Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(-2))),
                Interval::new(Bound::closed(Expr::int(2)), Bound::pos_inf()),
            )
        {
            *intervals = vec![left, right];
        }
    })?;
    assert_eq!(comp, Some(MismatchCode::IntervalProbe));

    let underdet = BuiltCase {
        protocol: "{system({=({x+2*y},{4})},{=({2*x+4*y},{8})})}".to_owned(),
        opts: ProblemOpts {
            system_vars: Some(vec!["x".to_owned(), "y".to_owned()]),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::SystemSolution),
        truth: PlantedTruth::SystemUnderdetermined {
            free_count: 1,
            equations: vec![PlantedLinEq {
                coeffs: vec![("x", 1), ("y", 2)],
                rhs: 4,
            }],
        },
        var: None,
        notes: None,
    };
    let slope_dropped = verdict_with(&underdet, |sol| {
        if let Answer::SystemSolution { assignments, .. } = &mut sol.answer {
            assignments.insert(math_core::SymbolId::new("x"), Expr::int(4));
        }
    })?;
    assert_eq!(slope_dropped, Some(MismatchCode::Residual));
    Ok(())
}

fn check_multiplicity_and_render_traps() -> TestResult {
    let dbl = seedgen::find_family("m1_quad_double_root").ok_or("missing m1_quad_double_root")?;
    let (_, dbl_built) = build_family(dbl, 3, 5_000, None, None)?;
    let bad_mult = verdict_with(&dbl_built, |sol| {
        if let Answer::RootSet { roots, .. } = &mut sol.answer
            && let Some(r) = roots.first_mut()
        {
            r.multiplicity = 1;
        }
    })?;
    assert_eq!(bad_mult, Some(MismatchCode::Multiplicity));
    let empty_step = verdict_full(
        &dbl_built,
        |_| {},
        |v| {
            if let Some(s) = v.ru.steps.first_mut() {
                *s = "   ";
            }
        },
    )?;
    assert_eq!(empty_step, Some(MismatchCode::EmptyStep));
    let nan_ans = verdict_full(
        &dbl_built,
        |_| {},
        |v| {
            v.en = RenderedCard {
                steps: v.en.steps.clone(),
                answer: "x = NaN",
            };
        },
    )?;
    assert_eq!(nan_ans, Some(MismatchCode::NanAnswer));
    Ok(())
}
