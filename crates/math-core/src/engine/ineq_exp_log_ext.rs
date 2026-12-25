//! Extended nested logarithmic/exponential inequality solver via iterative monotone peeling
//! (`log_b(u) op c`, `b^u op c`, constant-log denominator division) + `P(log_B(x))` dispatch.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_log_sum::{self, RationalizedIneq};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::rat_expr;

enum LeafCond {
    Rat {
        op: RelOp,
        num: UniPoly,
        den: UniPoly,
    },
    Log(RationalizedIneq),
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

fn push_unique(guards: &mut Vec<Constraint>, g: Constraint) {
    if !guards.contains(&g) {
        guards.push(g);
    }
}

fn split_const_log_denom(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut num, mut den) = (Vec::new(), None);
    for x in xs {
        if let Expr::Pow(b, e) = x
            && eval_const_rat(e) == Some(Rat::from_i64(-1))
            && !b.free_symbols().contains(var)
            && den.is_none()
        {
            den = Some(b.as_ref().clone());
        } else {
            num.push(x.clone());
        }
    }
    let d = den?;
    let n = match num.len() {
        0 => Expr::int(1),
        1 => num.remove(0),
        _ => Expr::mul(num),
    };
    Some((n, d))
}

fn peel_step(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<Option<Vec<(RelOp, Expr, Expr)>>> {
    peel_one_side(op, lhs, rhs, var, guards)
        .or_else(|| peel_one_side(flip_op(op), rhs, lhs, var, guards))
}

fn split_const_log_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut rest, mut fac) = (Vec::new(), None);
    for x in xs {
        if !x.free_symbols().contains(var)
            && !matches!(x, Expr::Int(_) | Expr::Rat(_))
            && !matches!(x, Expr::Pow(_, e) if eval_const_rat(e) == Some(Rat::from_i64(-1)))
            && fac.is_none()
        {
            fac = Some(x.clone());
        } else {
            rest.push(x.clone());
        }
    }
    let f = fac?;
    let r = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    Some((r, f))
}

fn peel_const_log(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Option<Vec<(RelOp, Expr, Expr)>> {
    if let Some((num, den)) = split_const_log_denom(lhs, var)
        && let Some(c) = eval_const_rat(rhs)
        && let Some(sign) = crate::verify::exact_log_sum_sign(&den)
        && sign != Ordering::Equal
    {
        let eff_op = if sign == Ordering::Greater {
            op
        } else {
            flip_op(op)
        };
        let new_rhs = if c.is_zero() {
            Expr::int(0)
        } else if c.is_one() {
            den
        } else {
            Expr::mul(vec![rat_expr(&c), den])
        };
        return Some(vec![(eff_op, num, new_rhs)]);
    }
    if let Some((rest, fac)) = split_const_log_factor(lhs, var)
        && eval_const_rat(rhs) == Some(Rat::zero())
        && let Some(sign) = crate::verify::exact_log_sum_sign(&fac)
        && sign != Ordering::Equal
    {
        let eff_op = if sign == Ordering::Greater {
            op
        } else {
            flip_op(op)
        };
        return Some(vec![(eff_op, rest, Expr::int(0))]);
    }
    None
}

fn peel_one_side(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<Option<Vec<(RelOp, Expr, Expr)>>> {
    if let Some(next) = peel_const_log(op, lhs, rhs, var) {
        return Some(Some(next));
    }
    if let Some((arg, base)) = log_parts(lhs)
        && let Some(c) = eval_const_rat(rhs)
        && let Some(b_rat) = eval_const_rat(&base)
        && b_rat.is_positive()
        && !b_rat.is_one()
        && let Some(bp) = const_base_primes(&base)
        && let Some(val) = scale_vec(&bp, &c).and_then(|s| vec_to_const_rat(&s))
    {
        let eff_op = if b_rat > Rat::one() { op } else { flip_op(op) };
        push_unique(guards, Constraint::positive(arg.clone()));
        let mut next = vec![(eff_op, arg.clone(), rat_expr(&val))];
        if !matches!(eff_op, RelOp::Gt | RelOp::Ge) {
            next.push((RelOp::Gt, arg.clone(), Expr::int(0)));
        }
        return Some(Some(next));
    }
    if let Expr::Pow(base, exp) = lhs
        && exp.free_symbols().contains(var)
        && let Some(b_rat) = eval_const_rat(base)
        && b_rat.is_positive()
        && !b_rat.is_one()
        && let Some(c) = eval_const_rat(rhs)
    {
        if !c.is_positive() {
            return Some(matches!(op, RelOp::Gt | RelOp::Ge).then(Vec::new));
        }
        let k = vec_ratio(&rat_prime_vec(&c)?, &const_base_primes(base)?)?;
        let eff_op = if b_rat > Rat::one() { op } else { flip_op(op) };
        return Some(Some(vec![(eff_op, exp.as_ref().clone(), rat_expr(&k))]));
    }
    if let Some((a, k, inner)) = split_affine_term(lhs, var)
        && let Some(c) = eval_const_rat(rhs)
        && let Ok(rhs_val) = c.checked_sub(&a).and_then(|d| d.checked_div(&k))
    {
        let eff_op = if k.is_positive() { op } else { flip_op(op) };
        return Some(Some(vec![(eff_op, inner, rat_expr(&rhs_val))]));
    }
    None
}

/// Splits `a + k * inner` when `inner` is a single `Pow` or `Log`/`Ln`/`Log10` term containing `var`.
fn split_affine_term(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Expr)> {
    let is_trans = |e: &Expr| {
        e.free_symbols().contains(var)
            && (matches!(e, Expr::Pow(_, exp) if exp.free_symbols().contains(var))
                || log_parts(e).is_some())
    };
    match expr {
        Expr::Add(terms) => {
            let mut offset = Rat::zero();
            let mut found: Option<(Rat, Expr)> = None;
            for t in terms {
                if !t.free_symbols().contains(var) {
                    offset = offset.checked_add(&eval_const_rat(t)?).ok()?;
                } else if found.is_none() {
                    let (k, inner) = split_scaled_trans(t, var, &is_trans)?;
                    found = Some((k, inner));
                } else {
                    return None;
                }
            }
            let (k, inner) = found?;
            Some((offset, k, inner))
        }
        Expr::Mul(_) => {
            let (k, inner) = split_scaled_trans(expr, var, &is_trans)?;
            (!k.is_one()).then_some((Rat::zero(), k, inner))
        }
        _ => None,
    }
}

fn split_scaled_trans(
    expr: &Expr,
    var: &SymbolId,
    is_trans: &impl Fn(&Expr) -> bool,
) -> Option<(Rat, Expr)> {
    if is_trans(expr) {
        return Some((Rat::one(), expr.clone()));
    }
    let Expr::Mul(factors) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut inner: Option<Expr> = None;
    for f in factors {
        if !f.free_symbols().contains(var) {
            coeff = coeff.checked_mul(&eval_const_rat(f)?).ok()?;
        } else if inner.is_none() && is_trans(f) {
            inner = Some(f.clone());
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then(|| inner.map(|i| (coeff, i)))?
}

fn collect_leaf_points(
    leaves: &[LeafCond],
    critical: &mut Vec<QuadSurd>,
    chart: &mut Vec<ChartPoint>,
) -> Result<(), Unsupported> {
    for leaf in leaves {
        match leaf {
            LeafCond::Rat { num, den, .. } => {
                if !num.is_zero() {
                    critical.extend(roots_of(num)?);
                    chart.extend(m2_sign_chart::poly_points(num, false)?);
                }
                if !den.is_zero() {
                    critical.extend(roots_of(den)?);
                    chart.extend(m2_sign_chart::poly_points(den, true)?);
                }
            }
            LeafCond::Log(plan) => {
                critical.extend(roots_of(&plan.equiv)?);
                chart.extend(m2_sign_chart::poly_points(&plan.equiv, false)?);
                for p in plan.pos_polys.iter().chain(&plan.neq_polys) {
                    critical.extend(roots_of(p)?);
                    chart.extend(m2_sign_chart::poly_points(p, true)?);
                }
            }
        }
    }
    Ok(())
}

fn leaf_holds(leaf: &LeafCond, pt: &QuadSurd) -> Result<bool, Unsupported> {
    match leaf {
        LeafCond::Rat { op, num, den } => {
            let ds = den.eval_surd(pt)?.sign_real()?;
            if ds == Ordering::Equal {
                return Ok(false);
            }
            let ns = num.eval_surd(pt)?.sign_real()?;
            Ok(holds(
                *op,
                if ds == Ordering::Less {
                    ns.reverse()
                } else {
                    ns
                },
            ))
        }
        LeafCond::Log(plan) => {
            for p in &plan.pos_polys {
                if p.eval_surd(pt)?.sign_real()? != Ordering::Greater {
                    return Ok(false);
                }
            }
            for p in &plan.neq_polys {
                if p.eval_surd(pt)?.sign_real()? == Ordering::Equal {
                    return Ok(false);
                }
            }
            Ok(holds(plan.op, plan.equiv.eval_surd(pt)?.sign_real()?))
        }
    }
}

fn peel_to_leaves(
    orig_op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Result<Option<Option<Vec<LeafCond>>>, Unsupported> {
    let Some(first) = peel_step(orig_op, left, right, var, guards) else {
        return Ok(None);
    };
    let Some(mut queue) = first else {
        return Ok(Some(None));
    };
    let mut leaves = Vec::new();
    let mut budget = 12usize;
    while let Some((op, l, r)) = queue.pop() {
        if budget == 0 {
            return Ok(None);
        }
        budget -= 1;
        if let Some(plan) = ineq_log_sum::build_plan(op, &l, &r, var)? {
            for g in &plan.guards {
                push_unique(guards, g.clone());
            }
            leaves.push(LeafCond::Log(plan));
            continue;
        }
        let diff = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
        if let Some(form) = extract_rational(&diff, var)? {
            if form.denom.degree().is_some_and(|d| d >= 1) {
                push_unique(guards, Constraint::non_zero(form.denom.to_expr(var)));
            }
            leaves.push(LeafCond::Rat {
                op,
                num: form.numer,
                den: form.denom,
            });
            continue;
        }
        match peel_step(op, &l, &r, var, guards) {
            Some(Some(more)) => queue.extend(more),
            Some(None) => return Ok(Some(None)),
            None => return Ok(None),
        }
    }
    Ok((!leaves.is_empty()).then_some(Some(leaves)))
}

fn solve_peeled_nested(
    current: &Expr,
    problem: &Expr,
    orig_op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut guards = Vec::new();
    let Some(peeled) = peel_to_leaves(orig_op, left, right, var, &mut guards)? else {
        return Ok(None);
    };
    let Some(leaves) = peeled else {
        return finish(current, var, Vec::new(), guards);
    };
    let (mut critical, mut chart_points) = (Vec::new(), Vec::new());
    collect_leaf_points(&leaves, &mut critical, &mut chart_points)?;
    let critical = sorted_roots(critical)?;
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        for leaf in &leaves {
            if !leaf_holds(leaf, pt)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, orig_op, chart_points, &chart_guards)
}

/// Solves extended nested monotone log/exp and `P(log_B(x)) op 0` inequalities.
pub(super) fn solve_exp_log_ext(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq {
        return Ok(None);
    }
    if let Some(out) =
        super::ineq_poly_log_x::solve_poly_log_x(current, problem, op, left, right, var)?
    {
        return Ok(Some(out));
    }
    if let Some(out) = solve_peeled_nested(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    super::ineq_diff_base::solve_diff_base(current, op, left, right, var)
}
