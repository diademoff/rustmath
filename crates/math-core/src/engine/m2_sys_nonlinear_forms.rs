//! Algebraic reductions for square nonlinear systems.
//!
//! Every supported family is reduced to one univariate polynomial equation in
//! a single unknown. The solver never claims a tuple; the independent verifier
//! substitutes every tuple back into the untouched system.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::{self, real_roots};
use super::poly_extract::{num_error, rat_expr};

/// Supported reduction family, selecting the didactic rule id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Family {
    /// Linear equation substituted into a nonlinear one.
    Substitution,
    /// Vieta sum/product reduction for symmetric systems.
    Symmetric,
    /// Difference of identical quadratic parts yields a linear equation.
    Elimination,
    /// No real tuple exists.
    NoSolution,
}

impl Family {
    /// Rule id used by the reduction and conclusion steps.
    pub(crate) fn rule(self) -> &'static str {
        match self {
            Self::Substitution => "sys_nonlinear_subst",
            Self::Symmetric => "sys_nonlinear_symmetric",
            Self::Elimination => "sys_nonlinear_elim",
            Self::NoSolution => "sys_nonlinear_no_solution",
        }
    }
}

/// One complete algebraic reduction of a nonlinear system.
#[derive(Clone, Debug)]
pub(crate) struct Reduction {
    /// Reduced univariate equation in `var`.
    pub(crate) reduced: Expr,
    /// Variable of the reduced equation.
    pub(crate) var: SymbolId,
    /// Real roots of the reduced equation that survive the domain guards.
    pub(crate) roots: Vec<Expr>,
    /// Verified-candidate tuples in canonical variable order.
    pub(crate) tuples: Vec<BTreeMap<SymbolId, Expr>>,
    /// Non-vanishing guards collected while clearing denominators.
    pub(crate) guards: Vec<Constraint>,
    /// Degree of the reduced polynomial.
    pub(crate) degree: u8,
    /// Selected family.
    pub(crate) family: Family,
}

/// Reduces a supported 2x2 or 3x3 nonlinear system, or returns `None`.
pub(crate) fn reduce(problem: &Expr, vars: &[SymbolId]) -> Result<Option<Reduction>, Unsupported> {
    if !(2..=3).contains(&vars.len()) {
        return Ok(None);
    }
    let residuals = residuals(problem)?;
    let Some(residuals) = residuals else {
        return Ok(None);
    };
    if residuals.len() != vars.len() {
        return Ok(None);
    }
    if vars.len() == 2 {
        return finish(reduce_2x2(vars, &residuals)?, vars);
    }
    finish(super::m2_sys_nonlinear::reduce_3x3(vars, &residuals)?, vars)
}

fn finish(
    reduction: Option<Reduction>,
    vars: &[SymbolId],
) -> Result<Option<Reduction>, Unsupported> {
    let Some(mut reduction) = reduction else {
        return Ok(None);
    };
    reduction.tuples.sort_by(|left, right| {
        vars.iter()
            .map(|var| left.get(var))
            .cmp(vars.iter().map(|var| right.get(var)))
    });
    Ok(Some(reduction))
}

/// Splits a square equation system into `lhs - rhs` residuals.
fn residuals(problem: &Expr) -> Result<Option<Vec<Expr>>, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(None);
    };
    let mut out = Vec::with_capacity(equations.len());
    for equation in equations {
        let Expr::Rel(RelOp::Eq, left, right) = equation else {
            return Ok(None);
        };
        out.push(Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]));
    }
    Ok(Some(out))
}

fn reduce_2x2(vars: &[SymbolId], residuals: &[Expr]) -> Result<Option<Reduction>, Unsupported> {
    if let Some(reduction) = symmetric_2x2(vars, residuals)? {
        return Ok(Some(reduction));
    }
    for (index, residual) in residuals.iter().enumerate() {
        if let Some((pivot, value)) = isolate(residual, vars) {
            let other = &residuals[1 - index];
            return substitute_reduction(vars, other, &pivot, &value, Family::Substitution);
        }
    }
    for first in 0..2 {
        for second in (first + 1)..2 {
            let difference = Expr::add(vec![
                residuals[first].clone(),
                Expr::mul(vec![Expr::int(-1), residuals[second].clone()]),
            ]);
            if linear_in(difference.clone(), vars) != Some(true) {
                continue;
            }
            let Some((pivot, value)) = isolate(&difference, vars) else {
                continue;
            };
            return substitute_reduction(
                vars,
                &residuals[first],
                &pivot,
                &value,
                Family::Elimination,
            );
        }
    }
    Ok(None)
}

/// Substitutes `value` for `pivot` into `target` and solves the result.
fn substitute_reduction(
    vars: &[SymbolId],
    target: &Expr,
    pivot: &SymbolId,
    value: &Expr,
    family: Family,
) -> Result<Option<Reduction>, Unsupported> {
    let substituted = substitute(target, pivot, value);
    let Some(var) = vars.iter().find(|var| *var != pivot) else {
        return Ok(None);
    };
    if !substituted
        .free_symbols()
        .iter()
        .all(|symbol| symbol == var)
    {
        return Ok(None);
    }
    let solved = solve_univariate(&substituted, var, family)?;
    if solved.roots.is_empty() {
        return Ok(Some(solved));
    }
    let mut tuples = Vec::new();
    for root in &solved.roots {
        let bound = super::alg_eq::value_at(value, var, root)?
            .or_else(|| simpl(&substitute(value, var, root)));
        let Some(bound) = bound else {
            return Ok(None);
        };
        let mut tuple = BTreeMap::new();
        tuple.insert(pivot.clone(), bound);
        tuple.insert(var.clone(), root.clone());
        push_tuple(&mut tuples, vars, tuple);
    }
    Ok(Some(Reduction { tuples, ..solved }))
}

pub(crate) fn simpl(expr: &Expr) -> Option<Expr> {
    crate::canon::canon(expr).ok()
}

/// Solves one rational equation exactly and keeps roots that pass every guard.
pub(crate) fn solve_univariate(
    expr: &Expr,
    var: &SymbolId,
    family: Family,
) -> Result<Reduction, Unsupported> {
    let Some(form) = extract_rational(expr, var)? else {
        return Err(Unsupported::OutOfScope("nonlinear_systems: M4"));
    };
    let poly = form.numer;
    if poly.is_zero() {
        return Err(Unsupported::OutOfScope("nonlinear_systems: M4"));
    }
    let degree = u8::try_from(poly.degree().unwrap_or(0)).unwrap_or(u8::MAX);
    let reduced = Expr::rel(RelOp::Eq, poly.to_expr(var), Expr::int(0));
    let mut guard_exprs = form.guards.clone();
    if form.denom != UniPoly::one() {
        guard_exprs.push(form.denom.to_expr(var));
    }
    let extraction = real_roots(&poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("nonlinear_systems: M4"));
    }
    let mut roots = Vec::new();
    for (root, _) in extraction.roots {
        if alg_eq::guards_hold(&guard_exprs, var, &root)? {
            roots.push(root);
        }
    }
    let guards = guard_exprs.into_iter().map(Constraint::non_zero).collect();
    let no_solution = roots.is_empty() && family != Family::Symmetric;
    Ok(Reduction {
        reduced,
        var: var.clone(),
        tuples: Vec::new(),
        roots,
        guards,
        degree,
        family: if no_solution {
            Family::NoSolution
        } else {
            family
        },
    })
}

/// Isolates one unknown from an equation that is linear in it.
fn isolate(residual: &Expr, vars: &[SymbolId]) -> Option<(SymbolId, Expr)> {
    let poly = MultiPoly::from_expr(residual).ok().flatten()?;
    for var in vars {
        let coefficients = poly.coeffs_in(var);
        if coefficients.keys().any(|power| *power > 1) {
            continue;
        }
        let Some(linear) = coefficients.get(&1) else {
            continue;
        };
        if linear.is_zero() {
            continue;
        }
        let constant = coefficients
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let value = Expr::mul(vec![
            Expr::int(-1),
            constant.to_expr(),
            Expr::pow(linear.to_expr(), Expr::int(-1)),
        ]);
        if value.free_symbols().contains(var) {
            continue;
        }
        return Some((var.clone(), value));
    }
    None
}

/// True, false, or unknown for "linear in every listed unknown".
pub(crate) fn linear_in(residual: Expr, vars: &[SymbolId]) -> Option<bool> {
    let poly = MultiPoly::from_expr(&residual).ok().flatten()?;
    Some(poly.terms().keys().all(|monomial| {
        monomial
            .iter()
            .filter(|(var, _)| vars.contains(var))
            .map(|(_, power)| power)
            .sum::<u32>()
            <= 1
    }))
}

/// Recognizes `x + y = s, x*y = p` and `x^2 + y^2 = a, x*y = p`.
fn symmetric_2x2(vars: &[SymbolId], residuals: &[Expr]) -> Result<Option<Reduction>, Unsupported> {
    let first = symmetric_shape(&residuals[0], vars);
    let second = symmetric_shape(&residuals[1], vars);
    let (Some(first), Some(second)) = (first, second) else {
        return Ok(None);
    };
    let (sum, product) = match (first, second) {
        (Shape::Sum(s), Shape::Product(p)) | (Shape::Product(p), Shape::Sum(s)) => (s, p),
        (Shape::Circle(a), Shape::Product(p)) | (Shape::Product(p), Shape::Circle(a)) => {
            return circle_product(vars, &a, &p);
        }
        _ => return Ok(None),
    };
    let poly = vieta_poly(&sum, &product)?;
    let mut solved = solve_univariate(&poly.to_expr(&vars[0]), &vars[0], Family::Symmetric)?;
    let mut tuples = Vec::new();
    for root in &solved.roots {
        let partner = match super::alg_eq::value_at(&sum_expr(&sum, &vars[0]), &vars[0], root)? {
            Some(value) => value,
            None => simpl(&Expr::add(vec![rat_expr(&sum), neg(root)]))
                .ok_or(Unsupported::OutOfScope("nonlinear_systems: M4"))?,
        };
        let mut tuple = BTreeMap::new();
        tuple.insert(vars[0].clone(), root.clone());
        tuple.insert(vars[1].clone(), partner);
        push_tuple(&mut tuples, vars, tuple);
    }
    solved.tuples = tuples;
    Ok(Some(solved))
}

#[derive(Clone)]
enum Shape {
    Sum(Rat),
    Product(Rat),
    Circle(Rat),
}

fn symmetric_shape(residual: &Expr, vars: &[SymbolId]) -> Option<Shape> {
    let poly = MultiPoly::from_expr(residual).ok().flatten()?;
    let mut x = Rat::zero();
    let mut y = Rat::zero();
    let mut xy = Rat::zero();
    let mut x2 = Rat::zero();
    let mut y2 = Rat::zero();
    let mut constant = Rat::zero();
    for (monomial, coefficient) in poly.terms() {
        let power_of = |var: &SymbolId| monomial.get(var).copied().unwrap_or(0);
        let px = power_of(&vars[0]);
        let py = power_of(&vars[1]);
        if monomial
            .keys()
            .any(|var| var != &vars[0] && var != &vars[1])
        {
            return None;
        }
        match (px, py) {
            (1, 0) => x = coefficient.clone(),
            (0, 1) => y = coefficient.clone(),
            (1, 1) => xy = coefficient.clone(),
            (2, 0) => x2 = coefficient.clone(),
            (0, 2) => y2 = coefficient.clone(),
            (0, 0) => constant = coefficient.clone(),
            _ => return None,
        }
    }
    if !xy.is_zero() {
        if x.is_zero() && y.is_zero() && x2.is_zero() && y2.is_zero() {
            let p = constant.neg_val().checked_div(&xy).ok()?;
            return Some(Shape::Product(p));
        }
        return None;
    }
    if !x2.is_zero() || !y2.is_zero() {
        if !x.is_zero() || !y.is_zero() || x2 != y2 {
            return None;
        }
        let a = constant.neg_val().checked_div(&x2).ok()?;
        return Some(Shape::Circle(a));
    }
    if x.is_zero() || y.is_zero() || x != y {
        return None;
    }
    let s = constant.neg_val().checked_div(&x).ok()?;
    Some(Shape::Sum(s))
}

fn circle_product(
    vars: &[SymbolId],
    circle: &Rat,
    product: &Rat,
) -> Result<Option<Reduction>, Unsupported> {
    // x + y = +-sqrt(a + 2p) for x^2 + y^2 = a and x*y = p.
    let two_p = product.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let square = circle.checked_add(&two_p).map_err(num_error)?;
    let Some(mut sum) = square.checked_exact_sqrt().map_err(num_error)? else {
        return Err(Unsupported::OutOfScope("nonlinear_systems: M4"));
    };
    let mut sums = vec![sum.clone()];
    if !sum.is_zero() {
        sum = sum.neg_val();
        sums.push(sum);
    }
    let mut tuples = Vec::new();
    let mut roots = Vec::new();
    let mut degree = 2;
    let mut reduced = Expr::int(0);
    for (index, total) in sums.iter().enumerate() {
        let poly = vieta_poly(total, product)?;
        let solved = solve_univariate(&poly.to_expr(&vars[0]), &vars[0], Family::Symmetric)?;
        if index == 0 {
            reduced = solved.reduced.clone();
            roots = solved.roots.clone();
            degree = solved.degree;
        }
        for root in &solved.roots {
            let partner = simpl(&Expr::add(vec![rat_expr(total), neg(root)]))
                .ok_or(Unsupported::OutOfScope("nonlinear_systems: M4"))?;
            let mut tuple = BTreeMap::new();
            tuple.insert(vars[0].clone(), root.clone());
            tuple.insert(vars[1].clone(), partner);
            push_tuple(&mut tuples, vars, tuple);
        }
    }
    Ok(Some(Reduction {
        reduced,
        var: vars[0].clone(),
        roots,
        tuples,
        guards: Vec::new(),
        degree,
        family: Family::Symmetric,
    }))
}

fn vieta_poly(sum: &Rat, product: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![product.clone(), sum.neg_val(), Rat::one()])
}

fn sum_expr(sum: &Rat, var: &SymbolId) -> Expr {
    Expr::add(vec![rat_expr(sum), neg(&Expr::Symbol(var.clone()))])
}

fn neg(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

pub(crate) fn push_tuple(
    tuples: &mut Vec<BTreeMap<SymbolId, Expr>>,
    vars: &[SymbolId],
    tuple: BTreeMap<SymbolId, Expr>,
) {
    if vars.iter().all(|var| tuple.contains_key(var)) && !tuples.contains(&tuple) {
        tuples.push(tuple);
    }
}

/// Replaces one free variable, leaving every other symbol untouched.
pub(crate) fn substitute(expr: &Expr, var: &SymbolId, value: &Expr) -> Expr {
    substitute_at(expr, var, value, 0)
}

fn substitute_at(expr: &Expr, var: &SymbolId, value: &Expr, depth: usize) -> Expr {
    if depth > 128 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if name == var => value.clone(),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute_at(base, var, value, next),
            substitute_at(exponent, var, value, next),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute_at(item, var, value, next))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute_at(item, var, value, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute_at(arg, var, value, next))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute_at(left, var, value, next),
            substitute_at(right, var, value, next),
        ),
        _ => expr.clone(),
    }
}
