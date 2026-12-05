//! Mutation classes 1-4: complex, combinatorics, matrices, series.

use super::solutions::{
    MatrixKind, SeriesKind, comb_bases, complex_expr_bases, complex_polar_bases,
    complex_root_bases, matrix_other_bases, matrix_product_bases, series_bases,
};
use super::{Gate, add, int, interval_with, mul, neg, replace_expr, shift_bound, toggle_bound};
use math_core::ast::{Answer, Confidence, Expr, MathConst, SeriesConvergence};

fn complex_expr_mutation(value: &Expr, variant: usize) -> Expr {
    match variant % 4 {
        0 => add(vec![value.clone(), Expr::constant(MathConst::I)]),
        1 => add(vec![value.clone(), neg(Expr::constant(MathConst::I))]),
        2 => mul(vec![Expr::constant(MathConst::I), value.clone()]),
        _ => neg(value.clone()),
    }
}

#[test]
fn complex_rectangular_mutations_are_rejected() {
    let bases = complex_expr_bases();
    let mut gate = Gate::new("complex_wrong_part_or_arg");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        let Answer::Expr(value) = &solution.answer else {
            panic!("expected expression")
        };
        let bad = complex_expr_mutation(value, index / bases.len());
        replace_expr(&mut solution, bad);
        gate.check(&solution, &format!("rectangular-{index}"));
    }
    gate.finish();
}

fn polar_or_root_mutation(answer: &mut Answer, variant: usize) {
    match answer {
        Answer::Complex(form) => match variant % 4 {
            0 => form.argument = mul(vec![int(3), Expr::constant(MathConst::Pi)]),
            1 => form.argument = mul(vec![Expr::rat(-5, 4), Expr::constant(MathConst::Pi)]),
            2 => form.modulus = add(vec![form.modulus.clone(), int(1)]),
            _ => form.argument = neg(form.argument.clone()),
        },
        Answer::RootSet { roots, .. } => match variant % 3 {
            0 => {
                roots.pop();
            }
            1 => {
                for root in roots.iter_mut() {
                    root.expr = add(vec![root.expr.clone(), int(1)]);
                }
            }
            _ => {
                for root in roots.iter_mut() {
                    root.expr = mul(vec![int(2), root.expr.clone()]);
                }
            }
        },
        _ => panic!("expected polar or root answer"),
    }
}

#[test]
fn complex_polar_and_root_mutations_are_rejected() {
    let mut bases = complex_polar_bases();
    bases.extend(complex_root_bases());
    println!("mutation bases: polar+roots={}", bases.len());
    let mut gate = Gate::new("complex_wrong_part_or_arg");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        polar_or_root_mutation(&mut solution.answer, index / bases.len());
        gate.check(&solution, &format!("polar-or-root-{index}"));
    }
    gate.finish();
}

#[test]
fn combinatorics_off_by_one_mutations_are_rejected() {
    let bases = comb_bases();
    let mut gate = Gate::new("comb_off_by_one");
    for index in 0..220usize {
        let mut solution = bases[index % bases.len()].clone();
        let Answer::Expr(value) = &solution.answer else {
            panic!("expected expression")
        };
        let bad = match (index / bases.len()) % 4 {
            0 => add(vec![value.clone(), int(1)]),
            1 => add(vec![value.clone(), int(-1)]),
            2 => mul(vec![int(2), value.clone()]),
            _ => add(vec![value.clone(), super::sym("x")]),
        };
        replace_expr(&mut solution, bad);
        gate.check(&solution, "off-by-one");
    }
    gate.finish();
}

#[test]
fn matrix_commutativity_mutations_are_rejected() {
    let bases = matrix_product_bases();
    let mut gate = Gate::new("matrix_commutativity_and_eigen");
    for index in 0..220usize {
        let case = &bases[index % bases.len()];
        let MatrixKind::Product { left, right } = &case.kind else {
            panic!("expected product")
        };
        let mut solution = case.solution.clone();
        let Answer::Expr(value) = &solution.answer else {
            panic!("expected expression")
        };
        let bad = match (index / bases.len()) % 3 {
            0 => mul(vec![right.clone(), left.clone()]),
            1 => neg(value.clone()),
            _ => mul(vec![int(2), value.clone()]),
        };
        replace_expr(&mut solution, bad);
        gate.check(&solution, &format!("commutativity-{index}"));
    }
    gate.finish();
}

fn mutate_inverse(answer: &Answer, variant: usize) -> Expr {
    let Answer::Expr(Expr::Matrix(rows)) = answer else {
        panic!("expected inverse matrix")
    };
    let mut rows = rows.clone();
    let cell = rows[0][0].clone();
    rows[0][0] = match variant % 3 {
        0 => add(vec![cell, int(1)]),
        1 => neg(cell),
        _ => mul(vec![int(2), cell]),
    };
    Expr::Matrix(rows)
}

fn mutate_eigen(answer: &mut Answer, variant: usize) {
    let Answer::Eigen(result) = answer else {
        panic!("expected eigen answer")
    };
    match variant % 3 {
        0 => {
            if let Some(pair) = result.pairs.first_mut() {
                pair.eigenvalue = add(vec![pair.eigenvalue.clone(), int(1)]);
            }
        }
        1 => result.char_poly = add(vec![result.char_poly.clone(), int(1)]),
        _ => {
            if let Some(pair) = result.pairs.first_mut()
                && let Some(vector) = pair.eigenvectors.first_mut()
                && let Some(cell) = vector.first_mut()
            {
                *cell = add(vec![cell.clone(), int(1)]);
            }
        }
    }
}

#[test]
fn matrix_det_inverse_eigen_mutations_are_rejected() {
    let bases = matrix_other_bases();
    let mut gate = Gate::new("matrix_commutativity_and_eigen");
    for index in 0..220usize {
        let case = &bases[index % bases.len()];
        let mut solution = case.solution.clone();
        let variant = index / bases.len();
        match &case.kind {
            MatrixKind::Det => {
                let Answer::Expr(value) = &solution.answer else {
                    panic!("expected determinant")
                };
                let bad = match variant % 3 {
                    0 => neg(value.clone()),
                    1 => add(vec![value.clone(), int(1)]),
                    _ => mul(vec![int(2), value.clone()]),
                };
                replace_expr(&mut solution, bad);
            }
            MatrixKind::Inverse => {
                let mutated = mutate_inverse(&solution.answer, variant);
                replace_expr(&mut solution, mutated.clone());
                if let Some(step) = solution.steps.last_mut()
                    && step.args.len() >= 2
                {
                    step.args[1] = mutated;
                }
            }
            MatrixKind::Eigen => mutate_eigen(&mut solution.answer, variant),
            MatrixKind::Product { .. } => panic!("unexpected product"),
        }
        gate.check(&solution, &format!("det-inverse-eigen-{index}"));
    }
    gate.finish();
}

fn series_mutation(
    case: &super::solutions::SeriesCase,
    variant: usize,
) -> Option<SeriesConvergence> {
    let Answer::Series(series) = &case.solution.answer else {
        return None;
    };
    let mut series = series.clone();
    match case.kind {
        SeriesKind::Finite => return None,
        SeriesKind::Convergence => {
            series.verdict = match series.verdict {
                math_core::ast::ConvergenceVerdict::Diverges => {
                    math_core::ast::ConvergenceVerdict::ConvergesAbsolutely
                }
                _ => math_core::ast::ConvergenceVerdict::Diverges,
            };
        }
        SeriesKind::Power => match variant % 4 {
            0 => {
                if let Some(interval) = series.interval.take() {
                    series.interval = Some(interval_with(
                        toggle_bound(interval.lower()),
                        interval.upper().clone(),
                    ));
                }
            }
            1 => {
                if let Some(interval) = series.interval.take() {
                    series.interval = Some(interval_with(
                        interval.lower().clone(),
                        toggle_bound(interval.upper()),
                    ));
                }
            }
            2 => {
                if let Some(interval) = series.interval.take() {
                    series.interval = Some(interval_with(
                        shift_bound(interval.lower(), 1),
                        interval.upper().clone(),
                    ));
                }
            }
            _ => {
                if let Some(radius) = series.radius.take() {
                    series.radius = Some(add(vec![radius, int(1)]));
                }
            }
        },
    }
    Some(series)
}

#[test]
fn series_finite_and_endpoint_mutations_are_rejected() {
    let cases = series_bases();
    let mut gate = Gate::new("series_false_proved_and_endpoint");
    for index in 0..220usize {
        let case = &cases[index % cases.len()];
        let mut solution = case.solution.clone();
        let variant = index / cases.len();
        if matches!(case.kind, SeriesKind::Finite) {
            let Answer::Expr(value) = &solution.answer else {
                panic!("expected finite sum")
            };
            let bad = match variant % 2 {
                0 => add(vec![value.clone(), int(1)]),
                _ => mul(vec![int(2), value.clone()]),
            };
            replace_expr(&mut solution, bad);
        } else if let Some(series) = series_mutation(case, variant) {
            solution.answer = Answer::Series(series);
        }
        gate.check(&solution, &format!("finite-or-endpoint-{index}"));
    }
    gate.finish();
}

#[test]
fn series_false_proved_mutations_are_rejected() {
    let cases = series_bases();
    let mut gate = Gate::new("series_false_proved_and_endpoint");
    for index in 0..220usize {
        let mut solution = cases[index % cases.len()].solution.clone();
        solution.confidence = Confidence::Proved;
        if let Some(step) = solution.steps.last_mut() {
            step.confidence = Confidence::Numeric;
        }
        gate.check(&solution, &format!("forged-proved-{index}"));
    }
    gate.finish();
}
