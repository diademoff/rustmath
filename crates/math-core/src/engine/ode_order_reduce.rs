//! Order-reduction solvers for 2nd- to 4th-order ODEs:
//! - Direct quadrature `y^{(n)} = f(x)` (`n in 2..=4`)
//! - Missing dependent variable `F(x, y^{(n-1)}, y^{(n)}) = 0` via `p = y^{(n-1)}`.
#![forbid(unsafe_code)]

use crate::ast::{
    Completeness, Expr, MethodId, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;

use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_first;

/// True when `problem` is a 2nd- to 4th-order ODE reducible by direct quadrature or missing `y`.
pub(super) fn is_reducible(problem: &OdeProblem) -> bool {
    if !(2..=4).contains(&problem.order) {
        return false;
    }
    direct_integrand(problem).is_some() || missing_lower_derivatives(problem)
}

/// Solves a reducible 2nd- to 4th-order ODE, returning an explicit general family.
pub(super) fn solve(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    if !(2..=4).contains(&problem.order) {
        return Ok(None);
    }
    if let Some(sol) = solve_direct_quadrature(problem)? {
        return Ok(Some(sol));
    }
    solve_missing_y(problem)
}

fn direct_integrand(problem: &OdeProblem) -> Option<Expr> {
    if has_lower_dep(&problem.equation, &problem.dependent, problem.order) {
        return None;
    }
    let (a, b) = ode::derivative_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        problem.order,
    )?;
    if ode::contains_symbol(&a, &problem.dependent) || ode::contains_symbol(&b, &problem.dependent)
    {
        return None;
    }
    canon(&Expr::mul(vec![
        Expr::int(-1),
        b,
        Expr::pow(a, Expr::int(-1)),
    ]))
    .ok()
}

fn solve_direct_quadrature(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let Some(mut cur) = direct_integrand(problem) else {
        return Ok(None);
    };
    let x = &problem.independent;
    for _ in 0..problem.order {
        let Some(next) = integrate_ode_step(&cur, x)? else {
            return Ok(None);
        };
        cur = canon(&next)?;
    }
    let mut terms = vec![cur];
    let mut constants = Vec::with_capacity(usize::from(problem.order));
    for k in 0..problem.order {
        let c = SymbolId::new(format!("C{}", k + 1));
        constants.push(c.clone());
        let monomial = if k == 0 {
            Expr::Symbol(c)
        } else {
            Expr::mul(vec![
                Expr::Symbol(c),
                Expr::pow(Expr::Symbol(x.clone()), Expr::int(i64::from(k))),
            ])
        };
        terms.push(monomial);
    }
    let value = canon(&Expr::add(terms))?;
    Ok(Some(OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value),
        constants,
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: Completeness::SoundOnly,
    }))
}

fn missing_lower_derivatives(problem: &OdeProblem) -> bool {
    let min_order = problem.order.saturating_sub(1);
    !has_lower_dep(&problem.equation, &problem.dependent, min_order)
}

fn explicit_rhs(sol: &OdeSolution, sym: &SymbolId) -> Option<Expr> {
    if sol.form != OdeForm::Explicit || sol.constants.len() != 1 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &sol.relation else {
        return None;
    };
    if matches!(lhs.as_ref(), Expr::Symbol(n) if n == sym) {
        Some(rhs.as_ref().clone())
    } else if matches!(rhs.as_ref(), Expr::Symbol(n) if n == sym) {
        Some(lhs.as_ref().clone())
    } else {
        None
    }
}

fn solve_missing_y(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    if !missing_lower_derivatives(problem) {
        return Ok(None);
    }
    let p_sym = SymbolId::new("p");
    if problem.equation.free_symbols().contains(&p_sym)
        || p_sym == problem.independent
        || p_sym == problem.dependent
    {
        return Ok(None);
    }
    let min_order = problem.order - 1;
    let lowered = replace_high_derivs(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        min_order,
        &p_sym,
    );
    let sub_prob = OdeProblem {
        equation: lowered,
        conditions: Vec::new(),
        dependent: p_sym.clone(),
        independent: problem.independent.clone(),
        order: 1,
        method: MethodId::OdeFirstOrder,
        separated_integrals: None,
    };
    let Some((_, sub_sol)) = ode_first::solve(&sub_prob)? else {
        return Ok(None);
    };
    let Some(mut cur) = explicit_rhs(&sub_sol, &p_sym) else {
        return Ok(None);
    };
    let x = &problem.independent;
    let mut constants = sub_sol.constants;
    let start_idx = constants.len() as u8 + 1;
    for next_idx in (start_idx..).take(usize::from(min_order)) {
        let Some(integrated) = integrate_ode_step(&cur, x)? else {
            return Ok(None);
        };
        let c = SymbolId::new(format!("C{next_idx}"));
        constants.push(c.clone());
        cur = canon(&Expr::add(vec![integrated, Expr::Symbol(c)]))?;
    }
    Ok(Some(OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), cur),
        constants,
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: Completeness::SoundOnly,
    }))
}

fn integrate_ode_step(expr: &Expr, x: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(val) = integrate::basic(expr, x, 0)? {
        return Ok(Some(strip_ln_abs(&val)));
    }
    if let Ok((val, _)) = integrate::find_antiderivative(expr, x) {
        return Ok(Some(strip_ln_abs(&val)));
    }
    Ok(None)
}

fn strip_ln_abs(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(crate::ast::FuncKind::Ln, args) if args.len() == 1 => {
            if let Expr::Func(crate::ast::FuncKind::Abs, inner) = &args[0]
                && inner.len() == 1
            {
                return Expr::ln(strip_ln_abs(&inner[0]));
            }
            Expr::ln(strip_ln_abs(&args[0]))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(strip_ln_abs).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(strip_ln_abs).collect()),
        Expr::Pow(b, e) => Expr::pow(strip_ln_abs(b), strip_ln_abs(e)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(strip_ln_abs).collect()),
        other => other.clone(),
    }
}

/// True if `expr` contains `dep` (order 0) or any derivative of `dep` of order `< min_order`.
fn has_lower_dep(expr: &Expr, dep: &SymbolId, min_order: u8) -> bool {
    match expr {
        Expr::Symbol(name) => name == dep,
        Expr::Deriv { body, order, .. } if matches!(body.as_ref(), Expr::Symbol(n) if n == dep) => {
            *order < min_order
        }
        Expr::FuncCall { name, order, .. } if name == dep => *order < min_order,
        other => other.any_child(|c| has_lower_dep(c, dep, min_order)),
    }
}

fn replace_high_derivs(
    expr: &Expr,
    dep: &SymbolId,
    indep: &SymbolId,
    min_order: u8,
    p_sym: &SymbolId,
) -> Expr {
    match expr {
        Expr::Deriv { body, var, order }
            if matches!(body.as_ref(), Expr::Symbol(n) if n == dep)
                && var.as_ref().is_none_or(|v| v == indep) =>
        {
            if *order == min_order {
                Expr::Symbol(p_sym.clone())
            } else if *order == min_order + 1 {
                Expr::deriv(Expr::Symbol(p_sym.clone()), Some(indep.clone()), 1)
            } else {
                expr.clone()
            }
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|e| replace_high_derivs(e, dep, indep, min_order, p_sym))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|e| replace_high_derivs(e, dep, indep, min_order, p_sym))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            replace_high_derivs(b, dep, indep, min_order, p_sym),
            replace_high_derivs(e, dep, indep, min_order, p_sym),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|e| replace_high_derivs(e, dep, indep, min_order, p_sym))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_high_derivs(l, dep, indep, min_order, p_sym),
            replace_high_derivs(r, dep, indep, min_order, p_sym),
        ),
        other => other.clone(),
    }
}
