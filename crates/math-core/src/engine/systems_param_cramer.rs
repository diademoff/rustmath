//! Cramer's rule on the open set where the parameter determinant is nonzero.
use std::collections::{BTreeMap, BTreeSet};

use super::kernels::KernelOutcome;
use super::m4_matrix_steps::{assemble, step};
use super::matrix_ops::Matrix;
use super::parametric_helpers::substitute_into;
use crate::ast::{
    Answer, CalcKind, CalcLine, Completeness, Confidence, Constraint, Expr, FuncKind,
    MatrixStepKind, Obligation, StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::{canon, canon_expand};
use crate::poly::multivar::MultiPoly;

const UNSUPPORTED: Unsupported = Unsupported::OutOfScope("parametric_linear_system");

pub(super) fn trig_linear(problem: &Expr, vars: &[SymbolId]) -> bool {
    let Expr::System(items) = problem else {
        return false;
    };
    vars.len() == 2
        && items.len() == 2
        && problem.node_count() <= 192
        && super::classifier_m3::contains_transcendental(problem)
        && items.iter().all(|e| {
            super::poly_extract::equation_residual(e)
                .and_then(|r| degree(&r, vars))
                .is_some_and(|d| d <= 1)
        })
}

/// Infers the 2 algebraic unknowns of a 2x2 trigonometric-coefficient linear system
/// when the unknowns never appear inside `sin`/`cos`/`tan` and all parameters do.
pub(super) fn trig_linear_unknowns(problem: &Expr) -> Option<Vec<SymbolId>> {
    let Expr::System(items) = problem else {
        return None;
    };
    if items.len() != 2 || !super::classifier_m3::contains_transcendental(problem) {
        return None;
    }
    let mut trig_syms = BTreeSet::new();
    collect_trig_arg_symbols(problem, false, &mut trig_syms);
    if trig_syms.is_empty() {
        return None;
    }
    let vars: Vec<SymbolId> = problem
        .free_symbols()
        .into_iter()
        .filter(|sym| !trig_syms.contains(sym))
        .collect();
    if vars.len() == 2 && trig_linear(problem, &vars) {
        Some(vars)
    } else {
        None
    }
}

fn collect_trig_arg_symbols(expr: &Expr, in_trig: bool, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) if in_trig => {
            out.insert(s.clone());
        }
        Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Tan, args) => {
            for arg in args {
                collect_trig_arg_symbols(arg, true, out);
            }
        }
        _ => {
            let _ = expr.any_child(|child| {
                collect_trig_arg_symbols(child, in_trig, out);
                false
            });
        }
    }
}

fn degree(e: &Expr, vars: &[SymbolId]) -> Option<usize> {
    match e {
        Expr::Int(_) | Expr::Rat(_) => Some(0),
        Expr::Symbol(s) => Some(usize::from(vars.contains(s))),
        Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Tan, args)
            if args.len() == 1 && degree(&args[0], vars)? == 0 =>
        {
            Some(0)
        }
        Expr::Add(items) => items
            .iter()
            .try_fold(0, |d, x| Some(d.max(degree(x, vars)?))),
        Expr::Mul(items) => items.iter().try_fold(0, |d, x| Some(d + degree(x, vars)?)),
        _ => None,
    }
}

/// True when `equation` is linear in `unknowns` after clearing parameter-only denominators.
pub(super) fn param_rational_linear(equation: &Expr, unknowns: &[SymbolId]) -> bool {
    let Some(residual) = super::poly_extract::equation_residual(equation) else {
        return false;
    };
    let Ok(Some((num, den))) = crate::poly::rational::extract_multivar_rational(&residual) else {
        return false;
    };
    let den_free_of_unknowns = den
        .terms()
        .keys()
        .all(|m| m.keys().all(|v| !unknowns.contains(v)));
    if !den_free_of_unknowns {
        return false;
    }
    num.terms().keys().all(|m| {
        let mut seen = 0_usize;
        for (v, e) in m {
            if unknowns.contains(v) {
                if *e != 1 {
                    return false;
                }
                seen += 1;
            }
        }
        seen <= 1
    })
}

/// Infers standard textbook unknowns `{x, y}` or `{x, y, z}` when a square system
/// has at least 2 literal parameters from `{a, b, c, d, k, m, n, p, q}`.
pub(super) fn multi_param_unknowns(
    problem: &Expr,
    symbols: &BTreeSet<SymbolId>,
) -> Option<Vec<SymbolId>> {
    let Expr::System(eqs) = problem else {
        return None;
    };
    if symbols.len() < eqs.len() + 2 {
        return None;
    }
    let candidates: &[&str] = match eqs.len() {
        2 => &["x", "y"],
        3 => &["x", "y", "z"],
        _ => return None,
    };
    let unknowns: Vec<SymbolId> = candidates.iter().map(|s| SymbolId::new(*s)).collect();
    if !unknowns.iter().all(|u| symbols.contains(u)) {
        return None;
    }
    let allowed_params = ["a", "b", "c", "d", "k", "m", "n", "p", "q"];
    let all_params_ok = symbols
        .iter()
        .filter(|s| !unknowns.contains(s))
        .all(|s| allowed_params.contains(&s.as_str()));
    if !all_params_ok {
        return None;
    }
    eqs.iter()
        .all(|eq| param_rational_linear(eq, &unknowns))
        .then_some(unknowns)
}

/// Evaluate an affine residual at zero and the coordinate unit vectors.
pub(super) fn row(e: &Expr, vars: &[SymbolId]) -> Result<(Vec<Expr>, Expr), Unsupported> {
    let raw_res = super::poly_extract::equation_residual(e).ok_or(UNSUPPORTED)?;
    let residual = match crate::poly::rational::extract_multivar_rational(&raw_res)? {
        Some((num, den))
            if den
                .terms()
                .keys()
                .all(|m| m.keys().all(|v| !vars.contains(v))) =>
        {
            num.to_expr()
        }
        _ => raw_res,
    };
    let mut point: BTreeMap<_, _> = vars.iter().cloned().map(|v| (v, Expr::int(0))).collect();
    let rhs = canon_expand(&Expr::mul(vec![
        Expr::int(-1),
        substitute_into(&residual, &point),
    ]))?;
    let mut coeffs = Vec::new();
    for var in vars {
        point.insert(var.clone(), Expr::int(1));
        coeffs.push(canon_expand(&Expr::add(vec![
            substitute_into(&residual, &point),
            rhs.clone(),
        ]))?);
        point.insert(var.clone(), Expr::int(0));
    }
    Ok((coeffs, rhs))
}

pub(super) fn det_line(matrix: &Matrix, value: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::Det,
        lhs: None,
        var: None,
        formula: Some(Expr::det(Expr::Matrix(matrix.clone()))),
        chain: vec![value.clone()],
        confidence: Confidence::Proved,
    }
}

fn polynomial_inverse(det: &Expr, guards: &mut BTreeSet<Constraint>) -> Result<Expr, Unsupported> {
    let poly = MultiPoly::from_expr(det)?.ok_or(UNSUPPORTED)?;
    if poly.is_zero() {
        return Err(Unsupported::OutOfScope("singular_parametric_system"));
    }
    if poly.terms().len() == 1 {
        for monomial in poly.terms().keys() {
            for name in monomial.keys() {
                guards.insert(Constraint::non_zero(Expr::Symbol(name.clone())));
            }
        }
    } else {
        guards.insert(Constraint::non_zero(det.clone()));
    }
    canon(&Expr::pow(det.clone(), Expr::int(-1)))
}

fn trig_inverse(det: &Expr, guards: &BTreeSet<Constraint>) -> Result<Expr, Unsupported> {
    if *det == Expr::int(1) || *det == Expr::int(-1) {
        return canon(&Expr::pow(det.clone(), Expr::int(-1)));
    }
    // A tangent row may give det = ±sec²(u) under the original cosine guard.
    for guard in guards {
        let Constraint::NonZero(cos @ Expr::Func(FuncKind::Cos, args)) = guard else {
            continue;
        };
        let tan = Expr::func(FuncKind::Tan, args.clone());
        let sec2 = Expr::add(vec![Expr::int(1), Expr::pow(tan, Expr::int(2))]);
        for sign in [1, -1] {
            if canon_expand(&Expr::mul(vec![Expr::int(sign), sec2.clone()]))? == canon_expand(det)?
            {
                return canon(&Expr::mul(vec![
                    Expr::int(sign),
                    Expr::pow(cos.clone(), Expr::int(2)),
                ]));
            }
        }
    }
    Err(UNSUPPORTED)
}

/// Cancel one cosine against each tangent before applying the angle-sum identities.
fn scaled_trig(numer: &Expr, inv: &Expr) -> Option<Expr> {
    let (sign, power) = match inv {
        Expr::Mul(items) if items.len() == 2 && items[0] == Expr::int(-1) => (-1, &items[1]),
        _ => (1, inv),
    };
    let Expr::Pow(cos, k) = power else {
        return None;
    };
    let Expr::Func(FuncKind::Cos, args) = cos.as_ref() else {
        return None;
    };
    if **k != Expr::int(2) {
        return None;
    }
    let tan = Expr::func(FuncKind::Tan, args.clone());
    let Expr::Add(terms) = numer else { return None };
    let mut products = Vec::new();
    for term in terms {
        let mut factors = match term {
            Expr::Mul(items) => items.clone(),
            _ => vec![term.clone()],
        };
        if let Some(index) = factors.iter().position(|v| v == &tan) {
            factors[index] = Expr::func(FuncKind::Sin, args.clone());
        } else {
            factors.push(cos.as_ref().clone());
        }
        factors.push(Expr::int(sign));
        products.push(canon(&Expr::mul(factors)).ok()?);
    }
    let angle = super::m3_trig_identities::symbolic_rewrite(&Expr::add(products))?;
    canon_expand(&Expr::mul(vec![cos.as_ref().clone(), angle])).ok()
}

fn quotient(numer: Expr, inv: &Expr) -> Result<Expr, Unsupported> {
    if let Some(simple) = scaled_trig(&numer, inv) {
        return Ok(simple);
    }
    let ratio = canon(&Expr::mul(vec![numer, inv.clone()]))?;
    if let Some((simple, _)) = super::multivar_rat::simplify(&ratio)? {
        return Ok(simple);
    }
    let reduced = super::m3_trig_identities::symbolic_rewrite(&ratio).unwrap_or(ratio);
    canon(&reduced)
}

pub(super) fn solve(
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::System(items) = problem else {
        return Ok(None);
    };
    if items.len() != vars.len() || !(2..=3).contains(&vars.len()) || problem.node_count() > 256 {
        return Err(UNSUPPORTED);
    }
    let (matrix, rhs): (Matrix, Vec<_>) = items
        .iter()
        .map(|e| row(e, vars))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip();
    let mut guards = BTreeSet::new();
    super::functions_domain::collect_domain(problem, &mut guards);
    let det = super::steps_m4_alg::determinant_value(&matrix)?;
    let inv = if trig_linear(problem, vars) {
        trig_inverse(&det, &guards)?
    } else {
        polynomial_inverse(&det, &mut guards)?
    };
    let mut lines = vec![det_line(&matrix, &det)];
    let mut assignments = BTreeMap::new();
    for (col, var) in vars.iter().enumerate() {
        let mut replaced = matrix.clone();
        for (r, value) in replaced.iter_mut().zip(&rhs) {
            r[col] = value.clone();
        }
        let numerator = super::steps_m4_alg::determinant_value(&replaced)?;
        lines.push(det_line(&replaced, &numerator));
        assignments.insert(var.clone(), quotient(numerator, &inv)?);
    }
    let mut augmented = matrix;
    for (row, value) in augmented.iter_mut().zip(rhs) {
        row.push(value);
    }
    let first = step(
        Expr::Matrix(augmented),
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentSystem,
        },
        StepKind::Transform,
        "system_augment",
    );
    let answer = Answer::SystemSolution {
        assignments,
        free_vars: Vec::new(),
        completeness: Completeness::Complete,
    };
    let after = super::systems_param::answer_system(&answer).ok_or(UNSUPPORTED)?;
    let mut last = step(
        after,
        Obligation::SystemSubstitution,
        StepKind::Conclusion,
        "system_cramer",
    );
    last.detail = Some(StepDetail::Calculations(lines));
    let mut outcome = assemble(vec![first, last], Some(answer)).ok_or(UNSUPPORTED)?;
    outcome.guards = guards.into_iter().collect();
    Ok(Some(outcome))
}
