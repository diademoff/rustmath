//! Independent TCB verification for extended nested monotone log/exp inequalities
//! and `P(log_B(x)) op 0` exponential/power-log inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exact_log_sum_sign;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::ineq_log_sum_verify::{self, LogSignModel};
use super::ineq_poly_log_x_verify::expected_poly_log_x;
use super::ineq_varbase_verify::{assemble_intervals, intervals_match};
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, rational_eval, sturm};

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

fn holds_op(op: RelOp, s: Ordering) -> bool {
    match op {
        RelOp::Lt => s == Ordering::Less,
        RelOp::Le => s != Ordering::Greater,
        RelOp::Gt => s == Ordering::Greater,
        RelOp::Ge => s != Ordering::Less,
        RelOp::Neq => s != Ordering::Equal,
        RelOp::Eq => s == Ordering::Equal,
    }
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

fn certified_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let rs = roots_of(poly)?;
    (sturm::real_root_count(poly) == Ok(rs.len())).then_some(rs)
}

fn split_const_log_denom(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut num, mut den) = (Vec::new(), None);
    for x in xs {
        if let Expr::Pow(b, e) = x
            && eval_const_exp_rat(e, 0) == Some(Rat::from_i64(-1))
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

fn split_const_log_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut rest, mut fac) = (Vec::new(), None);
    for x in xs {
        if !x.free_symbols().contains(var)
            && !matches!(x, Expr::Int(_) | Expr::Rat(_))
            && !matches!(x, Expr::Pow(_, e) if eval_const_exp_rat(e, 0) == Some(Rat::from_i64(-1)))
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
        && let Some(c) = eval_const_exp_rat(rhs, 0)
        && let Some(sign) = exact_log_sum_sign(&den)
        && sign != Ordering::Equal
    {
        let eff = if sign == Ordering::Greater {
            op
        } else {
            flip_op(op)
        };
        let nr = if c.is_zero() {
            Expr::int(0)
        } else if c.is_one() {
            den
        } else {
            Expr::mul(vec![rat_expr(&c), den])
        };
        return Some(vec![(eff, num, nr)]);
    }
    if let Some((rest, fac)) = split_const_log_factor(lhs, var)
        && eval_const_exp_rat(rhs, 0) == Some(Rat::zero())
        && let Some(sign) = exact_log_sum_sign(&fac)
        && sign != Ordering::Equal
    {
        let eff = if sign == Ordering::Greater {
            op
        } else {
            flip_op(op)
        };
        return Some(vec![(eff, rest, Expr::int(0))]);
    }
    None
}

fn peel_one(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    req_pos: &mut Vec<Expr>,
) -> Option<Option<Vec<(RelOp, Expr, Expr)>>> {
    if let Some(next) = peel_const_log(op, lhs, rhs, var) {
        return Some(Some(next));
    }
    if let Some((arg, base)) = log_parts(lhs)
        && let Some(c) = eval_const_exp_rat(rhs, 0)
        && let Some(b_rat) = eval_const_exp_rat(&base, 0)
        && b_rat.is_positive()
        && !b_rat.is_one()
        && let Some(bp) = const_base_primes(&base)
        && let Some(val) = scale_vec(&bp, &c).and_then(|s| vec_to_const_rat(&s))
    {
        let eff = if b_rat > Rat::one() { op } else { flip_op(op) };
        req_pos.push(arg.clone());
        let mut next = vec![(eff, arg.clone(), rat_expr(&val))];
        if !matches!(eff, RelOp::Gt | RelOp::Ge) {
            next.push((RelOp::Gt, arg.clone(), Expr::int(0)));
        }
        return Some(Some(next));
    }
    if let Expr::Pow(base, exp) = lhs
        && exp.free_symbols().contains(var)
        && let Some(b_rat) = eval_const_exp_rat(base, 0)
        && b_rat.is_positive()
        && !b_rat.is_one()
        && let Some(c) = eval_const_exp_rat(rhs, 0)
    {
        if !c.is_positive() {
            return Some(matches!(op, RelOp::Gt | RelOp::Ge).then(Vec::new));
        }
        let k = vec_ratio(&rat_prime_vec(&c)?, &const_base_primes(base)?)?;
        let eff = if b_rat > Rat::one() { op } else { flip_op(op) };
        return Some(Some(vec![(eff, exp.as_ref().clone(), rat_expr(&k))]));
    }
    if let Some((a, k, inner)) = split_affine_term(lhs, var)
        && let Some(c) = eval_const_exp_rat(rhs, 0)
        && let Ok(rhs_val) = c.checked_sub(&a).and_then(|d| d.checked_div(&k))
    {
        let eff = if k.is_positive() { op } else { flip_op(op) };
        return Some(Some(vec![(eff, inner, rat_expr(&rhs_val))]));
    }
    None
}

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
                    offset = offset.checked_add(&eval_const_exp_rat(t, 0)?).ok()?;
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
            coeff = coeff.checked_mul(&eval_const_exp_rat(f, 0)?).ok()?;
        } else if inner.is_none() && is_trans(f) {
            inner = Some(f.clone());
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then(|| inner.map(|i| (coeff, i)))?
}

enum LeafModel {
    Rat {
        op: RelOp,
        num: UniPoly,
        den: UniPoly,
    },
    Log(LogSignModel),
}

fn leaf_model_holds(leaf: &LeafModel, pt: &QuadSurd) -> Option<bool> {
    match leaf {
        LeafModel::Rat { op, num, den } => {
            let ds = den.eval_surd(pt).ok()?.sign_real().ok()?;
            if ds == Ordering::Equal {
                return Some(false);
            }
            let ns = num.eval_surd(pt).ok()?.sign_real().ok()?;
            Some(holds_op(
                *op,
                if ds == Ordering::Less {
                    ns.reverse()
                } else {
                    ns
                },
            ))
        }
        LeafModel::Log(m) => {
            for p in &m.pos_polys {
                if p.eval_surd(pt).ok()?.sign_real().ok()? != Ordering::Greater {
                    return Some(false);
                }
            }
            for p in &m.neq_polys {
                if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
                    return Some(false);
                }
            }
            Some(holds_op(
                m.op,
                m.equiv.eval_surd(pt).ok()?.sign_real().ok()?,
            ))
        }
    }
}

fn peel_to_models(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    req_pos: &mut Vec<Expr>,
) -> Option<Option<Vec<LeafModel>>> {
    let first = peel_one(op, left, right, var, req_pos)
        .or_else(|| peel_one(flip_op(op), right, left, var, req_pos))?;
    let Some(mut queue) = first else {
        return Some(None);
    };
    let mut leaves = Vec::new();
    let mut budget = 12usize;
    while let Some((cop, l, r)) = queue.pop() {
        if budget == 0 {
            return None;
        }
        budget -= 1;
        if let Some(m) = ineq_log_sum_verify::build_model(cop, &l, &r, var) {
            req_pos.extend(m.req_pos.iter().cloned());
            leaves.push(LeafModel::Log(m));
            continue;
        }
        if let Some((num, den)) = rational_eval::univariate_fraction(&l, &r, var) {
            leaves.push(LeafModel::Rat { op: cop, num, den });
            continue;
        }
        match peel_one(cop, &l, &r, var, req_pos)
            .or_else(|| peel_one(flip_op(cop), &r, &l, var, req_pos))
        {
            Some(Some(more)) => queue.extend(more),
            Some(None) => return Some(None),
            None => return None,
        }
    }
    (!leaves.is_empty()).then_some(Some(leaves))
}

fn expected_peeled(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    req_pos: &mut Vec<Expr>,
) -> Option<Vec<Interval>> {
    let Some(leaves) = peel_to_models(op, left, right, var, req_pos)? else {
        return Some(Vec::new());
    };
    let mut crit = Vec::new();
    for leaf in &leaves {
        match leaf {
            LeafModel::Rat { num, den, .. } => {
                crit.extend(certified_roots(num)?);
                crit.extend(certified_roots(den)?);
            }
            LeafModel::Log(m) => {
                crit.extend(certified_roots(&m.equiv)?);
                for p in m.pos_polys.iter().chain(&m.neq_polys) {
                    crit.extend(certified_roots(p)?);
                }
            }
        }
    }
    let critical = sorted_critical(crit)?;
    let holds_at = |pt: &QuadSurd| -> Option<bool> {
        for leaf in &leaves {
            if !leaf_model_holds(leaf, pt)? {
                return Some(false);
            }
        }
        Some(true)
    };
    let samples = cell_samples(&critical)?;
    let cell_ok: Vec<bool> = samples.iter().map(holds_at).collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical.iter().map(holds_at).collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}

fn has_pos_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(e) => {
            eval::equivalent(e, target) || super::chain_equiv::chain_equiv(e, target)
        }
        _ => false,
    })
}

/// Independently verifies extended nested log/exp and `P(log_B(x))` inequalities.
pub(super) fn check_exp_log_ext_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some(expected) = expected_poly_log_x(op, left, right, var) {
        if !has_pos_guard(ctx, &Expr::Symbol(var.clone())) {
            return Some(Some(VerifyFailure::IntervalSignMismatch));
        }
        let ok = expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    let mut req_pos = Vec::new();
    if let Some(expected) = expected_peeled(op, left, right, var, &mut req_pos) {
        if req_pos.iter().any(|p| !has_pos_guard(ctx, p)) {
            return Some(Some(VerifyFailure::IntervalSignMismatch));
        }
        let ok = expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    super::ineq_diff_base_verify::check_diff_base(ctx, op, left, right, var, claimed)
}

/// Independently certifies that a nested log/exp or `P(log_B(x))` inequality has no solutions.
pub(crate) fn check_exp_log_ext_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    if let Some(iv) = expected_poly_log_x(op, left, right, var) {
        return iv.is_empty();
    }
    let mut req_pos = Vec::new();
    expected_peeled(op, left, right, var, &mut req_pos).is_some_and(|iv| iv.is_empty())
        || super::ineq_diff_base_verify::check_diff_base_no_solution(op, left, right, var)
}
