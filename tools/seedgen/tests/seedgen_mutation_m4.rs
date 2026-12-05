//! M4 (T7) mutation probes: each planted-truth kind must reject a targeted corruption.

#![forbid(unsafe_code)]

mod oracle_support;

use math_core::ast::{Answer, ConicKind, Expr, Parity, Solution};
use math_steps::Locale;
use oracle_support::{TestResult, verdict, verdict_with};
use seedgen::coverage::scale_for_sample;
use seedgen::inspect::inspect_case;
use seedgen::oracle_check::MismatchCode;
use seedgen::registry::{all_families, build_family, find_family};
use seedgen::truth::BuiltCase;
use seedgen::{Tier, sweep_seeds};

fn m4_built(family_id: &str, seed: u64) -> Result<BuiltCase, String> {
    let spec = find_family(family_id).ok_or_else(|| format!("missing {family_id}"))?;
    build_family(spec, seed, 4_000, None, None).map(|(_, built)| built)
}

fn shift_cell(sol: &mut Solution) {
    if let Answer::Expr(Expr::Matrix(rows)) = &mut sol.answer
        && let Some(cell) = rows.first_mut().and_then(|r| r.first_mut())
    {
        *cell = Expr::add(vec![cell.clone(), Expr::int(1)]);
    }
}

fn zero_modulus(sol: &mut Solution) {
    if let Answer::Complex(form) = &mut sol.answer {
        form.modulus = Expr::int(0);
    }
}

fn shift_eigen(sol: &mut Solution) {
    if let Answer::Eigen(result) = &mut sol.answer
        && let Some(pair) = result.pairs.first_mut()
    {
        pair.eigenvalue = Expr::add(vec![pair.eigenvalue.clone(), Expr::int(1)]);
    }
}

fn break_series(sol: &mut Solution) {
    if let Answer::Series(series) = &mut sol.answer {
        series.sum = Some(Expr::int(999));
    }
}

fn flip_conic(sol: &mut Solution) {
    if let Answer::Conic(props) = &mut sol.answer {
        props.kind = ConicKind::Hyperbola;
    }
}

fn flip_func(sol: &mut Solution) {
    if let Answer::FunctionAnalysis(analysis) = &mut sol.answer {
        analysis.parity = Parity::Odd;
    }
}

fn break_ode(sol: &mut Solution) {
    use math_core::ast::RelOp;
    if let Answer::Ode(ode) = &mut sol.answer {
        ode.relation = Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1));
    }
}

fn m4probe(family: &str, seed: u64, mutate: fn(&mut Solution), want: MismatchCode) -> TestResult {
    let built = m4_built(family, seed)?;
    assert_eq!(verdict(&built)?, None);
    assert_eq!(verdict_with(&built, mutate)?, Some(want));
    Ok(())
}

#[test]
fn m4_probe_complex_polar_killed() -> TestResult {
    m4probe("m4_complex_polar", 1, zero_modulus, MismatchCode::Value)
}

#[test]
fn m4_probe_matrix_cell_killed() -> TestResult {
    m4probe("m4_matrix_mul", 1, shift_cell, MismatchCode::Value)
}

#[test]
fn m4_probe_eigen_swap_killed() -> TestResult {
    m4probe("m4_matrix_eigen", 1, shift_eigen, MismatchCode::Value)
}

#[test]
fn m4_probe_series_sum_killed() -> TestResult {
    m4probe("m4_series_converge", 0, break_series, MismatchCode::Value)
}

#[test]
fn m4_probe_conic_kind_killed() -> TestResult {
    m4probe("m4_conic_central", 1, flip_conic, MismatchCode::Value)
}

#[test]
fn m4_probe_func_parity_killed() -> TestResult {
    m4probe("m4_func_poly", 1, flip_func, MismatchCode::Value)
}

#[test]
fn m4_probe_ode_residual_killed() -> TestResult {
    m4probe("m4_ode_first_ivp", 1, break_ode, MismatchCode::Residual)
}

#[test]
fn m4_all_t7_families_pass_oracle() -> TestResult {
    for &spec in all_families() {
        if spec.tier != Tier::T7 {
            continue;
        }
        for k in 0..3u64 {
            let (p, b) = build_family(spec, k, scale_for_sample(k as usize, 3), None, None)?;
            let r = inspect_case(p, &b, Locale::En);
            assert!(
                !r.is_hard_error() && r.oracle_passed,
                "{} {k}: {:?}",
                spec.id,
                r.oracle_mismatch
            );
            if spec.expected_methods.is_empty() {
                assert_eq!(r.status, "out_of_scope", "{}", spec.id);
            } else {
                assert_eq!(
                    r.method,
                    Some(spec.expected_methods[0].as_str()),
                    "{}",
                    spec.id
                );
            }
        }
    }
    Ok(())
}

#[test]
fn m4_sweep_includes_t7() -> TestResult {
    assert!(Tier::active_tiers().contains(&Tier::T7));
    assert!(
        sweep_seeds(9, false)
            .iter()
            .any(|&s| Tier::from_seed(s) == Tier::T7)
    );
    Ok(())
}
