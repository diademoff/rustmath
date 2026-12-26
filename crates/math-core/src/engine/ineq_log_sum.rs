//! Generalized reducible-base logarithmic sum, quotient, product, and
//! squared/abs single-log inequality solver via exact sign rationalization.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::eval_const_rat;
use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_log_sum_parse::{
    FactorSign, MAX_DEG, has_var_log, push_unique, rationalize_factor, rationalize_log_sum,
};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::rat_expr;

pub(super) struct RationalizedIneq {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_polys: Vec<UniPoly>,
    pub(super) nonneg_polys: Vec<UniPoly>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) guards: Vec<Constraint>,
}

impl RationalizedIneq {
    pub(super) fn holds_at(&self, pt: &QuadSurd) -> Result<bool, Unsupported> {
        for p in &self.pos_polys {
            if p.eval_surd(pt)?.sign_real()? != Ordering::Greater {
                return Ok(false);
            }
        }
        for p in &self.nonneg_polys {
            if p.eval_surd(pt)?.sign_real()? == Ordering::Less {
                return Ok(false);
            }
        }
        for p in &self.neq_polys {
            if p.eval_surd(pt)?.sign_real()? == Ordering::Equal {
                return Ok(false);
            }
        }
        Ok(holds(self.op, product_sign(&self.equiv_factors, pt)?))
    }

    pub(super) fn collect_points(
        &self,
        critical: &mut Vec<QuadSurd>,
        chart_points: &mut Vec<ChartPoint>,
    ) -> Result<(), Unsupported> {
        for p in &self.equiv_factors {
            if !p.is_zero() {
                critical.extend(roots_of(p)?);
                chart_points.extend(m2_sign_chart::poly_points(p, false)?);
            }
        }
        for p in self
            .pos_polys
            .iter()
            .chain(&self.nonneg_polys)
            .chain(&self.neq_polys)
        {
            if !p.is_zero() {
                critical.extend(roots_of(p)?);
                chart_points.extend(m2_sign_chart::poly_points(p, true)?);
            }
        }
        Ok(())
    }

    pub(super) fn combined_equiv(&self) -> Result<Option<UniPoly>, Unsupported> {
        let mut acc = UniPoly::from_coeffs(vec![Rat::one()])?;
        for f in &self.equiv_factors {
            acc = acc.checked_mul(f)?;
            if acc.degree().unwrap_or(0) > MAX_DEG {
                return Ok(None);
            }
        }
        Ok(Some(acc))
    }
}

fn product_sign(polys: &[UniPoly], pt: &QuadSurd) -> Result<Ordering, Unsupported> {
    let mut sign = Ordering::Greater;
    for p in polys {
        match p.eval_surd(pt)?.sign_real()? {
            Ordering::Equal => return Ok(Ordering::Equal),
            Ordering::Less => sign = sign.reverse(),
            Ordering::Greater => {}
        }
    }
    Ok(sign)
}

/// Solves reducible-base log-sum, log-fraction, and squared/abs log inequalities.
pub(super) fn solve_log_rationalized(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq || !has_var_log(problem, var) {
        return Ok(None);
    }
    let Some(plan) = build_plan(op, left, right, var)? else {
        return Ok(None);
    };
    let (mut critical, mut chart_points) = (Vec::new(), Vec::new());
    plan.collect_points(&mut critical, &mut chart_points)?;
    let critical = sorted_roots(critical)?;
    let intervals = intervals_from_checks(&critical, |s| plan.holds_at(s), |r| plan.holds_at(r))?;
    let chart_guards = plan.guards.clone();
    let mut result = finish(current, var, intervals, plan.guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

pub(super) fn build_plan(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    if let Some(p) = try_squared_or_abs_log(op, left, right, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = try_squared_or_abs_log(flip_op(op), right, left, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = try_recip_diff(op, left, right, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = try_log_quot_const(op, left, right, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = try_log_quot_const(flip_op(op), right, left, var)? {
        return Ok(Some(p));
    }
    if matches!(right, Expr::Int(v) if v.is_zero())
        && let Some(p) = try_product_quotient(op, left, var)?
    {
        return Ok(Some(p));
    }
    if matches!(left, Expr::Int(v) if v.is_zero())
        && let Some(p) = try_product_quotient(flip_op(op), right, var)?
    {
        return Ok(Some(p));
    }
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some(sub) = rationalize_log_sum(&diff, var)? else {
        return Ok(None);
    };
    Ok(
        (sub.sign_poly.degree().unwrap_or(0) <= MAX_DEG).then_some(RationalizedIneq {
            op,
            equiv_factors: vec![sub.sign_poly],
            pos_polys: sub.pos_polys,
            nonneg_polys: sub.nonneg_polys,
            neq_polys: sub.neq_polys,
            guards: sub.guards,
        }),
    )
}

fn empty_plan(op: RelOp) -> RationalizedIneq {
    RationalizedIneq {
        op,
        equiv_factors: Vec::new(),
        pos_polys: Vec::new(),
        nonneg_polys: Vec::new(),
        neq_polys: Vec::new(),
        guards: Vec::new(),
    }
}

fn absorb_factor(plan: &mut RationalizedIneq, sub: FactorSign, is_den: bool) {
    if is_den {
        push_unique(&mut plan.neq_polys, sub.sign_poly.clone());
    }
    plan.equiv_factors.push(sub.sign_poly);
    for p in sub.pos_polys {
        push_unique(&mut plan.pos_polys, p);
    }
    for p in sub.nonneg_polys {
        push_unique(&mut plan.nonneg_polys, p);
    }
    for p in sub.neq_polys {
        push_unique(&mut plan.neq_polys, p);
    }
    for g in sub.guards {
        push_unique(&mut plan.guards, g);
    }
}

fn try_log_quot_const(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    let Some(c) = eval_const_rat(right) else {
        return Ok(None);
    };
    if c.is_zero() {
        return Ok(None);
    }
    let Some((num, den)) = split_frac(left) else {
        return Ok(None);
    };
    if !den.free_symbols().contains(var) {
        return Ok(None);
    }
    let Some(sub_den) = rationalize_log_sum(&den, var)? else {
        return Ok(None);
    };
    let diff = Expr::add(vec![
        num,
        Expr::mul(vec![rat_expr(&c.neg_val()), den.clone()]),
    ]);
    let Some(sub_num) = rationalize_log_sum(&diff, var)? else {
        return Ok(None);
    };
    let mut plan = empty_plan(op);
    absorb_factor(&mut plan, sub_num, false);
    absorb_factor(&mut plan, sub_den, true);
    push_unique(&mut plan.guards, Constraint::non_zero(den));
    Ok(Some(plan))
}

fn try_squared_or_abs_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    let Some(rhs_r) = eval_const_rat(right) else {
        return Ok(None);
    };
    if !rhs_r.is_positive() {
        return Ok(None);
    }
    let (inner, bound) = match left {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => (args[0].clone(), rhs_r),
        Expr::Pow(b, e) if eval_const_rat(e).is_some_and(|k| k == Rat::from_i64(2)) => {
            let Ok(sq) = QuadSurd::from_sqrt_rat(&rhs_r) else {
                return Ok(None);
            };
            if !sq.b().is_zero() {
                return Ok(None);
            }
            (b.as_ref().clone(), sq.a().clone())
        }
        _ => return Ok(None),
    };
    let b_expr = rat_expr(&bound);
    let f1 = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), b_expr.clone()]),
    ]);
    let f2 = Expr::add(vec![inner, b_expr]);
    let mut plan = empty_plan(op);
    for factor in [&f1, &f2] {
        let Some(sub) = rationalize_log_sum(factor, var)? else {
            return Ok(None);
        };
        absorb_factor(&mut plan, sub, false);
    }
    Ok(Some(plan))
}

fn try_recip_diff(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    let (Some((n1, d1)), Some((n2, d2))) = (split_frac(left), split_frac(right)) else {
        return Ok(None);
    };
    if !d1.free_symbols().contains(var) && !d2.free_symbols().contains(var) {
        return Ok(None);
    }
    let (Some(c1), Some(c2)) = (eval_const_rat(&n1), eval_const_rat(&n2)) else {
        return Ok(None);
    };
    let num_expr = Expr::add(vec![
        Expr::mul(vec![rat_expr(&c1), d2.clone()]),
        Expr::mul(vec![rat_expr(&c2.neg_val()), d1.clone()]),
    ]);
    let mut plan = empty_plan(op);
    for (expr, is_den) in [(&num_expr, false), (&d1, true), (&d2, true)] {
        let Some(sub) = rationalize_factor(expr, var)? else {
            return Ok(None);
        };
        absorb_factor(&mut plan, sub, is_den);
    }
    for d in [d1, d2] {
        if d.free_symbols().contains(var) {
            push_unique(&mut plan.guards, Constraint::non_zero(d));
        }
    }
    Ok(Some(plan))
}

fn split_frac(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else {
        if let Expr::Pow(b, e) = expr
            && eval_const_rat(e).is_some_and(|r| r == Rat::from_i64(-1))
        {
            return Some((Expr::int(1), b.as_ref().clone()));
        }
        return None;
    };
    let (mut nums, mut dens) = (Vec::new(), Vec::new());
    for x in xs {
        if let Expr::Pow(b, e) = x
            && eval_const_rat(e).is_some_and(|r| r == Rat::from_i64(-1))
        {
            dens.push(b.as_ref().clone());
        } else {
            nums.push(x.clone());
        }
    }
    if dens.len() != 1 {
        return None;
    }
    let num = match nums.len() {
        0 => Expr::int(1),
        1 => nums.remove(0),
        _ => Expr::mul(nums),
    };
    Some((num, dens.remove(0)))
}

fn try_product_quotient(
    op: RelOp,
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    let mut factors = Vec::new();
    collect_mul_factors(expr, false, &mut factors);
    if factors.len() < 2 {
        return Ok(None);
    }
    let mut plan = empty_plan(op);
    for (f, is_den) in factors {
        let Some(sub) = rationalize_factor(&f, var)? else {
            return Ok(None);
        };
        absorb_factor(&mut plan, sub, is_den);
        if is_den && f.free_symbols().contains(var) {
            push_unique(&mut plan.guards, Constraint::non_zero(f));
        }
    }
    Ok(Some(plan))
}

fn collect_mul_factors(expr: &Expr, in_den: bool, out: &mut Vec<(Expr, bool)>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| collect_mul_factors(x, in_den, out)),
        Expr::Pow(b, e) if eval_const_rat(e).is_some_and(|r| r == Rat::from_i64(-1)) => {
            collect_mul_factors(b, !in_den, out);
        }
        _ => out.push((expr.clone(), in_den)),
    }
}
