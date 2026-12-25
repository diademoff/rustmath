//! Substitute into the original ordered matrix products, then prove completeness by rank.
use super::matrix_verify_core::{Matrix, eval_matrix_expr, matrix_equal_in, matrix_expr, multiply};
use super::obligations::VerificationContext;
use crate::ast::{Answer, BaseSet, Expr, RelOp, Step, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

pub(super) fn answer(answer: &Answer, after: &Expr, set: BaseSet) -> bool {
    match answer {
        Answer::Expr(Expr::Matrix(m)) => matches!(after,Expr::Matrix(a) if a==m),
        Answer::NoSolution { base_set } => *base_set == set && *after == contradiction(),
        _ => false,
    }
}

fn contradiction() -> Expr {
    Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1))
}

fn dimension(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Matrix(m) if (2..=4).contains(&m.len()) => Some(m.len()),
        Expr::Mul(items) => items.iter().find_map(dimension),
        _ => None,
    }
}

fn constant_cell(value: &Expr) -> Option<Expr> {
    if !value.free_symbols().is_empty() {
        return None;
    }
    super::domain_check::check_domain(&crate::ast::Domain::real(), value, &Expr::int(0)).ok()?;
    super::exact_eval::constant_rational(value).map(Expr::Rat)
}

/// Every permitted product is affine in X; reject repeated unknowns even when a factor vanishes.
fn product(expr: &Expr, x: &Matrix, seen: &mut bool) -> Option<Matrix> {
    match expr {
        Expr::Symbol(s) if s.as_str() == "X" && !*seen => {
            *seen = true;
            Some(x.clone())
        }
        Expr::Matrix(m) if m.len() == x.len() && m.iter().all(|row| row.len() == x.len()) => m
            .iter()
            .map(|row| row.iter().map(constant_cell).collect())
            .collect(),
        Expr::Mul(items) if !items.is_empty() && items.len() <= 3 => {
            let mut out = product(items.first()?, x, seen)?;
            for item in &items[1..] {
                out = multiply(&out, &product(item, x, seen)?)?;
                if out.iter().flatten().map(Expr::node_count).sum::<usize>() > 4096 {
                    return None;
                }
            }
            Some(out)
        }
        _ => None,
    }
}

struct Equation<'a> {
    left: &'a Expr,
    right: &'a Expr,
    vars: Vec<SymbolId>,
    n: usize,
}

impl Equation<'_> {
    fn sides(&self, m: &Matrix) -> Option<(Matrix, Matrix)> {
        if m.len() != self.n || m.iter().any(|row| row.len() != self.n) {
            return None;
        }
        let (mut l, mut r) = (false, false);
        let a = product(self.left, m, &mut l)?;
        let b = product(self.right, m, &mut r)?;
        (l || r).then_some((a, b))
    }
    fn residuals(&self) -> Option<Vec<MultiPoly>> {
        let symbolic = self
            .vars
            .chunks(self.n)
            .map(|row| row.iter().cloned().map(Expr::Symbol).collect())
            .collect();
        let (a, b) = self.sides(&symbolic)?;
        a.iter()
            .flatten()
            .zip(b.iter().flatten())
            .map(|(x, y)| residual(x, y))
            .collect()
    }
    fn reduced(&self, rows: &[MultiPoly]) -> Option<Vec<Vec<Rat>>> {
        let mut augmented = Vec::new();
        for row in rows {
            let mut values = vec![Rat::zero(); self.vars.len() + 1];
            for (monomial, c) in row.terms() {
                if monomial.is_empty() {
                    values[self.vars.len()] = c.neg_val();
                } else {
                    let (v, p) = monomial.first_key_value()?;
                    if monomial.len() != 1 || *p != 1 {
                        return None;
                    }
                    values[self.vars.iter().position(|s| s == v)?] = c.clone();
                }
            }
            augmented.push(values);
        }
        super::matrix_step::rref_rat(augmented)
    }
}

fn residual(x: &Expr, y: &Expr) -> Option<MultiPoly> {
    MultiPoly::from_expr(&super::solution::difference_expr(x, y))
        .ok()
        .flatten()
}

fn entrywise(rows: &[MultiPoly], expr: &Expr) -> bool {
    let Expr::System(items) = expr else {
        return false;
    };
    items.len() == rows.len()
        && items.iter().zip(rows).all(|(item, row)| {
            let Expr::Rel(RelOp::Eq, x, y) = item else {
                return false;
            };
            residual(x, y).is_some_and(|r| r == *row || r.checked_neg().as_ref() == Ok(row))
        })
}

/// The free coordinates must range independently, so a particular solution cannot stand in for the family.
fn family(eq: &Equation<'_>, m: &Matrix, pivots: &[usize], set: BaseSet) -> bool {
    let Some((a, b)) = eq.sides(m) else {
        return false;
    };
    let free: Vec<_> = eq
        .vars
        .iter()
        .enumerate()
        .filter(|(i, _)| !pivots.contains(i))
        .map(|(_, v)| v)
        .collect();
    for (i, value) in m.iter().flatten().enumerate() {
        if !pivots.contains(&i) && !matches!(value,Expr::Symbol(v) if *v==eq.vars[i]) {
            return false;
        }
        if value.free_symbols().iter().any(|v| !free.contains(&v))
            || !matches!(MultiPoly::from_expr(value), Ok(Some(_)))
        {
            return false;
        }
    }
    matrix_equal_in(&a, &b, set)
}

fn unique_product(eq: &Equation<'_>, expr: &Expr, set: BaseSet) -> bool {
    let Expr::Rel(RelOp::Eq, x, rhs) = expr else {
        return false;
    };
    if **x != Expr::sym("X")
        || !matches!(rhs.as_ref(),Expr::Mul(items) if (2..=3).contains(&items.len()) && items.iter().all(|m| matches!(m,Expr::Matrix(_))))
    {
        return false;
    }
    let Ok(Some(value)) = eval_matrix_expr(rhs) else {
        return false;
    };
    let Some((a, b)) = eq.sides(&value) else {
        return false;
    };
    matrix_equal_in(&a, &b, set)
}

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let set = ctx.active_domain.base_set;
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    if set != BaseSet::Real
        || !ctx.active_domain.constraints.is_empty()
        || ctx.original_problem.node_count() > 512
        || step.after.node_count() > 4096
    {
        return None;
    }
    let n = dimension(left).or_else(|| dimension(right))?;
    let vars = (1..=n)
        .flat_map(|i| (1..=n).map(move |j| SymbolId::new(format!("x{i}{j}"))))
        .collect();
    let eq = Equation {
        left,
        right,
        n,
        vars,
    };
    let rows = eq.residuals()?;
    let reduced = eq.reduced(&rows)?;
    let pivots: Vec<_> = reduced
        .iter()
        .filter_map(|row| row.iter().position(|c| !c.is_zero()))
        .collect();
    let inconsistent = pivots.contains(&(n * n));
    let intermediate = |e: &Expr| {
        entrywise(&rows, e)
            || (!inconsistent && pivots.len() == n * n && unique_product(&eq, e, set))
    };
    if step.before == *ctx.original_problem {
        return Some(intermediate(&step.after));
    }
    if !intermediate(&step.before) || !answer(ctx.answer?, &step.after, set) {
        return None;
    }
    if inconsistent {
        return Some(step.after == contradiction());
    }
    Some(family(&eq, &matrix_expr(&step.after).ok()?, &pivots, set))
}
