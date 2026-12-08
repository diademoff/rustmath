//! Step-granularity gate: collapsed chains are rejected, real output passes.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{CalcKind, Expr, Opts, Step, StepDetail};
use math_core::{parse_protocol, solve, to_expr};
use seedgen::eval_granularity::violations;

fn calc_step(steps: &[Step]) -> Option<&Step> {
    for step in steps {
        if matches!(
            &step.detail,
            Some(StepDetail::Calculations(lines))
                if lines.iter().any(|line| matches!(line.kind, CalcKind::ExprChain))
        ) {
            return Some(step);
        }
        if let Some(found) = calc_step(&step.substeps) {
            return Some(found);
        }
    }
    None
}

fn collapsed_step() -> Step {
    let node = parse_protocol("{x^2-5*x+6=0}").unwrap();
    let solution = solve(&to_expr(&node).unwrap(), &Opts::new()).unwrap();
    let mut step = calc_step(&solution.steps)
        .expect("calculation step")
        .clone();
    let formula = Expr::add(vec![
        Expr::pow(Expr::sym("b"), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), Expr::sym("a"), Expr::sym("c")]),
    ]);
    if let Some(StepDetail::Calculations(lines)) = &mut step.detail
        && let Some(line) = lines
            .iter_mut()
            .find(|line| matches!(line.kind, CalcKind::ExprChain))
    {
        line.chain = vec![formula, Expr::int(1)];
    }
    step
}

#[test]
fn collapsed_formula_to_scalar_is_flagged() {
    let failures = violations(&[collapsed_step()]);
    assert!(
        failures.iter().any(|failure| failure.contains("collapses")),
        "missing collapsed-chain finding: {failures:?}"
    );
}

#[test]
fn real_solver_output_passes_the_gate() {
    let node = parse_protocol("{x^2-5*x+6=0}").unwrap();
    let problem = to_expr(&node).unwrap();
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(violations(&solution.steps).is_empty());
    for alternative in &solution.alternatives {
        assert!(
            violations(&alternative.steps).is_empty(),
            "alternative {} failed: {:?}",
            alternative.method.as_str(),
            violations(&alternative.steps)
        );
    }
}
