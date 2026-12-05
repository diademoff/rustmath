//! Mutation classes 5-8: conics, functions, ODEs, IVP/budget.

use super::solutions::{conic_bases, function_bases, ivp_bases, ode_bases, ode_nonlinear_bases};
use super::{Gate, add, int, pow, sym};
use math_core::ast::{
    Answer, Completeness, ConicKind, Domain, Expr, FuncKind, MethodId, Obligation, Parity,
    Solution, SymbolId,
};
use math_core::verify::fixtures;

fn swap_kind(kind: ConicKind) -> ConicKind {
    match kind {
        ConicKind::Circle => ConicKind::Ellipse,
        ConicKind::Ellipse => ConicKind::Hyperbola,
        ConicKind::Hyperbola => ConicKind::Parabola,
        ConicKind::Parabola => ConicKind::Ellipse,
        ConicKind::DegeneratePoint => ConicKind::DegenerateEmpty,
        ConicKind::DegenerateEmpty => ConicKind::DegenerateLines,
        _ => ConicKind::DegeneratePoint,
    }
}

fn conic_mutation(answer: &mut Answer, variant: usize) {
    let Answer::Conic(props) = answer else {
        panic!("expected conic answer")
    };
    match variant % 5 {
        0 => props.kind = swap_kind(props.kind),
        1 => {
            if let Some((first, _)) = props.center.as_mut() {
                *first = add(vec![first.clone(), int(1)]);
            } else {
                props.kind = swap_kind(props.kind);
            }
        }
        2 => {
            if let Some(asymptote) = props.asymptotes.first_mut() {
                *asymptote = add(vec![asymptote.clone(), int(1)]);
            } else {
                props.kind = swap_kind(props.kind);
            }
        }
        3 => {
            if props.rotation.is_some() {
                props.rotation = None;
            } else {
                props.kind = swap_kind(props.kind);
            }
        }
        _ => props.kind = swap_kind(props.kind),
    }
}

#[test]
fn conic_kind_and_rotation_mutations_are_rejected() {
    let bases = conic_bases();
    println!("mutation bases: conic={}", bases.len());
    let mut gate = Gate::new("conic_wrong_kind_or_rotation");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        conic_mutation(&mut solution.answer, index / bases.len());
        gate.check(&solution, &format!("kind-rotation-{index}"));
    }
    gate.finish();
}

fn flip_parity(parity: Parity) -> Parity {
    match parity {
        Parity::Even => Parity::Odd,
        Parity::Odd => Parity::Even,
        _ => Parity::Even,
    }
}

fn function_mutation(answer: &mut Answer, variant: usize) {
    let Answer::FunctionAnalysis(analysis) = answer else {
        panic!("expected function analysis")
    };
    match variant % 6 {
        0 => analysis.parity = flip_parity(analysis.parity),
        1 => {
            if analysis.critical_points.is_empty() {
                analysis.parity = flip_parity(analysis.parity);
            } else {
                for point in &mut analysis.critical_points {
                    *point = add(vec![point.clone(), Expr::rat(1, 2)]);
                }
            }
        }
        2 => {
            if let Some(value) = analysis.y_intercept.as_mut() {
                *value = add(vec![value.clone(), int(1)]);
            } else {
                analysis.parity = flip_parity(analysis.parity);
            }
        }
        3 => {
            if analysis.x_intercepts.is_empty() {
                analysis.parity = flip_parity(analysis.parity);
            } else {
                for point in &mut analysis.x_intercepts {
                    *point = add(vec![point.clone(), Expr::rat(1, 2)]);
                }
            }
        }
        4 => {
            if let Some(asymptote) = analysis.asymptotes.first_mut() {
                asymptote.expr = add(vec![asymptote.expr.clone(), int(1)]);
            } else {
                analysis.parity = flip_parity(analysis.parity);
            }
        }
        _ => {
            let point = analysis
                .graph_samples
                .iter_mut()
                .find_map(|segment| segment.first_mut());
            if let Some(point) = point {
                point.1 = point.1.saturating_add(10);
            } else {
                analysis.parity = flip_parity(analysis.parity);
            }
        }
    }
}

#[test]
fn function_pole_and_sample_mutations_are_rejected() {
    let bases = function_bases();
    println!("mutation bases: function={}", bases.len());
    let mut gate = Gate::new("func_pole_or_sample_breach");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        function_mutation(&mut solution.answer, index / bases.len());
        gate.check(&solution, &format!("pole-sample-{index}"));
    }
    gate.finish();
}

fn refers_to_y(expr: &Expr) -> bool {
    expr.free_symbols().contains(&SymbolId::new("y"))
}

fn perturb_relation(relation: &Expr, variant: usize) -> Expr {
    let delta = pow(sym("x"), int(3 + i64::try_from(variant % 3).unwrap()));
    match relation {
        Expr::Rel(op, left, right) => {
            if refers_to_y(left) {
                Expr::rel(
                    *op,
                    add(vec![left.as_ref().clone(), delta]),
                    right.as_ref().clone(),
                )
            } else {
                Expr::rel(
                    *op,
                    left.as_ref().clone(),
                    add(vec![right.as_ref().clone(), delta]),
                )
            }
        }
        other => add(vec![other.clone(), delta]),
    }
}

fn ode_residual_mutation(answer: &mut Answer, variant: usize) {
    let Answer::Ode(ode) = answer else {
        panic!("expected ODE answer")
    };
    ode.relation = perturb_relation(&ode.relation, variant);
}

#[test]
fn ode_residual_mutations_are_rejected() {
    let bases = ode_bases();
    println!("mutation bases: ode={}", bases.len());
    let mut gate = Gate::new("ode_wrong_residual_or_completeness");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        ode_residual_mutation(&mut solution.answer, index / bases.len());
        gate.check(&solution, &format!("residual-{index}"));
    }
    gate.finish();
}

#[test]
fn ode_completeness_forgeries_are_rejected() {
    let bases = ode_nonlinear_bases();
    let mut gate = Gate::new("ode_wrong_residual_or_completeness");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        if let Answer::Ode(ode) = &mut solution.answer {
            ode.completeness = Completeness::Complete;
        }
        gate.check(&solution, &format!("completeness-{index}"));
    }
    gate.finish();
}

#[test]
fn ivp_constant_mutations_are_rejected() {
    let bases = ivp_bases();
    let mut gate = Gate::new("ivp_and_budget_bypass");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        if let Answer::Ode(ode) = &mut solution.answer {
            ode.relation = perturb_relation(&ode.relation, index / bases.len());
        }
        gate.check(&solution, &format!("ivp-constant-{index}"));
    }
    gate.finish();
}

fn forged_budget(n: i64) -> Solution {
    let problem = Expr::func(FuncKind::Factorial, vec![int(n)]);
    let bogus = int(1);
    let step = fixtures::step(
        "m4-budget",
        problem.clone(),
        bogus.clone(),
        Obligation::CombinatoricsCheck,
    );
    fixtures::solution(
        problem,
        MethodId::CombinatoricsEval,
        vec![step],
        Answer::Expr(bogus),
        Vec::new(),
        Domain::real(),
    )
}

#[test]
fn budget_bypass_forgeries_are_rejected() {
    let mut gate = Gate::new("ivp_and_budget_bypass");
    for n in 501..=720 {
        gate.check(&forged_budget(n), &format!("budget-bypass-{n}"));
    }
    gate.finish();
}
