//! Independent TCB verification for different-base exponential inequalities,
//! two-base log linear inequalities, and nested log inequalities with root endpoints.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Bound, Constraint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exact_log_sum_sign;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, scale_vec, vec_to_const_rat,
};
use super::ineq_varbase_verify::intervals_match;
use super::obligations::VerificationContext;

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

pub(super) fn check_diff_base(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    if let Some(expected) = expected_exp_diff_base(op, left, right, var) {
        let ok = expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    if let Some((expected, req_pos)) = expected_nested_log_root(op, left, right, var) {
        let has_guards = req_pos.iter().all(|p| has_pos(ctx, p));
        let ok = has_guards
            && expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    if let Some(expected) = expected_two_base_log_x(op, left, right, var) {
        let ok = has_pos(ctx, &Expr::Symbol(var.clone()))
            && expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    None
}

pub(super) fn check_diff_base_no_solution(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    expected_exp_diff_base(op, left, right, var).is_some_and(|iv| iv.is_empty())
        || expected_nested_log_root(op, left, right, var).is_some_and(|(iv, _)| iv.is_empty())
}

fn has_pos(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(e) => {
            super::eval::equivalent(e, target) || super::chain_equiv::chain_equiv(e, target)
        }
        _ => false,
    })
}

fn split_base_exp(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    if !expr.free_symbols().contains(var) {
        let r = eval_const_exp_rat(expr, 0)?;
        return r
            .is_positive()
            .then(|| UniPoly::from_coeffs(vec![Rat::one()]).ok())
            .flatten()
            .map(|p| (r, p));
    }
    let Expr::Pow(b, e) = expr else { return None };
    let r = eval_const_exp_rat(b, 0)?;
    if !r.is_positive() {
        return None;
    }
    let p = UniPoly::from_expr(e, var).ok()??;
    (p.degree().unwrap_or(0) <= 2).then_some((r, p))
}

fn ln_combo(c1: &Rat, b1: &Rat, c2: &Rat, b2: &Rat) -> Expr {
    let mut terms = Vec::new();
    if !c1.is_zero() && !b1.is_one() {
        terms.push(Expr::mul(vec![
            rat_expr(c1),
            Expr::func(FuncKind::Ln, vec![rat_expr(b1)]),
        ]));
    }
    if !c2.is_zero() && !b2.is_one() {
        terms.push(Expr::mul(vec![
            rat_expr(&c2.neg_val()),
            Expr::func(FuncKind::Ln, vec![rat_expr(b2)]),
        ]));
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

fn expected_exp_diff_base(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (b1, p) = split_base_exp(left, var)?;
    let (b2, q) = split_base_exp(right, var)?;
    if p.degree().unwrap_or(0) == 0 && q.degree().unwrap_or(0) == 0 {
        return None;
    }
    let c2 = ln_combo(&p.coeff(2), &b1, &q.coeff(2), &b2);
    let c1 = ln_combo(&p.coeff(1), &b1, &q.coeff(1), &b2);
    let c0 = ln_combo(&p.coeff(0), &b1, &q.coeff(0), &b2);
    let (s2, s1, s0) = (
        exact_log_sum_sign(&c2)?,
        exact_log_sum_sign(&c1)?,
        exact_log_sum_sign(&c0)?,
    );
    let closed = matches!(op, RelOp::Le | RelOp::Ge);
    let want_gt = matches!(op, RelOp::Gt | RelOp::Ge);
    if s2 == Ordering::Equal && s1 != Ordering::Equal {
        let root = Expr::mul(vec![Expr::int(-1), c0, Expr::pow(c1, Expr::int(-1))]);
        let bnd = if closed {
            Bound::closed(root)
        } else {
            Bound::open(root)
        };
        let iv = if want_gt == (s1 == Ordering::Greater) {
            Interval::new(bnd, Bound::pos_inf()).ok()?
        } else {
            Interval::new(Bound::neg_inf(), bnd).ok()?
        };
        return Some(vec![iv]);
    }
    if s2 != Ordering::Equal && s1 == Ordering::Equal {
        return pure_quad_expected(s2, s0, c2, c0, want_gt, closed);
    }
    None
}

fn pure_quad_expected(
    s2: Ordering,
    s0: Ordering,
    c2: Expr,
    c0: Expr,
    want_gt: bool,
    closed: bool,
) -> Option<Vec<Interval>> {
    let outside = want_gt == (s2 == Ordering::Greater);
    if s2 == s0 {
        return Some(if outside {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        });
    }
    if s0 == Ordering::Equal {
        return Some(match (outside, closed) {
            (true, true) => vec![Interval::all_reals()],
            (true, false) => vec![
                Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).ok()?,
                Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?,
            ],
            (false, true) => {
                vec![Interval::new(Bound::closed(Expr::int(0)), Bound::closed(Expr::int(0))).ok()?]
            }
            (false, false) => Vec::new(),
        });
    }
    let ratio = Expr::mul(vec![Expr::int(-1), c0, Expr::pow(c2, Expr::int(-1))]);
    let r = Expr::func(FuncKind::Sqrt, vec![ratio]);
    let neg_r = Expr::mul(vec![Expr::int(-1), r.clone()]);
    let lo = if closed {
        Bound::closed(neg_r)
    } else {
        Bound::open(neg_r)
    };
    let hi = if closed {
        Bound::closed(r)
    } else {
        Bound::open(r)
    };
    Some(if outside {
        vec![
            Interval::new(Bound::neg_inf(), lo).ok()?,
            Interval::new(hi, Bound::pos_inf()).ok()?,
        ]
    } else {
        vec![Interval::new(lo, hi).ok()?]
    })
}

fn log_base_arg(e: &Expr) -> Option<(&Expr, Expr)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((&a[0], a[1].clone())),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((&a[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => Some((&a[0], Expr::Const(MathConst::E))),
        _ => None,
    }
}

fn expected_nested_log_root(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Vec<Interval>, Vec<Expr>)> {
    let (mut cur_op, mut lhs, mut rhs) = if !right.free_symbols().contains(var) {
        (op, left.clone(), right.clone())
    } else if !left.free_symbols().contains(var) {
        (flip_op(op), right.clone(), left.clone())
    } else {
        return None;
    };
    let mut req_pos = Vec::new();
    let mut lo = (false, Rat::zero());
    let mut hi: Option<(bool, Expr, f64)> = None;
    for _ in 0..6 {
        let Some((arg, base)) = log_base_arg(&lhs) else {
            break;
        };
        let b_rat = eval_const_exp_rat(&base, 0)?;
        if !b_rat.is_positive() || b_rat.is_one() {
            return None;
        }
        let c_rat = eval_const_exp_rat(&rhs, 0)?;
        req_pos.push(arg.clone());
        let eff = if b_rat > Rat::one() {
            cur_op
        } else {
            flip_op(cur_op)
        };
        if arg == &Expr::Symbol(var.clone()) {
            let (end_e, end_f) = rat_pow_root(&b_rat, &c_rat)?;
            if !matches!(eff, RelOp::Lt | RelOp::Le) {
                return None;
            }
            hi = Some((matches!(eff, RelOp::Le), end_e, end_f));
            break;
        }
        let bp = const_base_primes(&base)?;
        let val = scale_vec(&bp, &c_rat).and_then(|s| vec_to_const_rat(&s))?;
        if matches!(eff, RelOp::Lt | RelOp::Le)
            && let Some((a2, b2)) = log_base_arg(arg)
            && a2 == &Expr::Symbol(var.clone())
            && eval_const_exp_rat(&b2, 0).is_some_and(|r| r > Rat::one())
        {
            lo = (false, Rat::one());
        }
        cur_op = eff;
        lhs = arg.clone();
        rhs = rat_expr(&val);
    }
    let (hi_closed, hi_e, hi_f) = hi?;
    build_nested_interval(lo, hi_closed, hi_e, hi_f, req_pos)
}

fn build_nested_interval(
    lo: (bool, Rat),
    hi_closed: bool,
    hi_e: Expr,
    hi_f: f64,
    req_pos: Vec<Expr>,
) -> Option<(Vec<Interval>, Vec<Expr>)> {
    let lo_f = lo.1.numer().to_i64()? as f64 / lo.1.denom().to_i64()? as f64;
    if lo_f >= hi_f {
        return Some((Vec::new(), req_pos));
    }
    let lb = if lo.0 {
        Bound::closed(rat_expr(&lo.1))
    } else {
        Bound::open(rat_expr(&lo.1))
    };
    let ub = if hi_closed {
        Bound::closed(hi_e)
    } else {
        Bound::open(hi_e)
    };
    Some((vec![Interval::new(lb, ub).ok()?], req_pos))
}

fn rat_pow_root(base: &Rat, exp: &Rat) -> Option<(Expr, f64)> {
    let (p, q) = (exp.numer().to_i64()?, exp.denom().to_i64()?);
    if !(2..=6).contains(&q) || p.abs() > 6 {
        return None;
    }
    let bp = base.checked_pow(i32::try_from(p).ok()?).ok()?;
    let bf = base.numer().to_i64()? as f64 / base.denom().to_i64()? as f64;
    let e = if q == 2 {
        Expr::func(FuncKind::Sqrt, vec![rat_expr(&bp)])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(q), rat_expr(&bp)])
    };
    Some((e, bf.powf(p as f64 / q as f64)))
}

fn expected_two_base_log_x(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (eff_op, lhs, rhs_r) = match (eval_const_exp_rat(right, 0), eval_const_exp_rat(left, 0)) {
        (Some(r), None) => (op, left, r),
        (None, Some(r)) => (flip_op(op), right, r),
        _ => return None,
    };
    let Expr::Add(items) = lhs else { return None };
    let [t1, t2] = items.as_slice() else {
        return None;
    };
    let (c1, b1) = split_log_x(t1, var)?;
    let (c2, b2) = split_log_x(t2, var)?;
    let s_num = exact_log_sum_sign(&ln_combo(&c1, &b2, &c2.neg_val(), &b1))?;
    if s_num == Ordering::Equal {
        return None;
    }
    let s_den = if (b1 > Rat::one()) == (b2 > Rat::one()) {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    let target_op = if s_num == s_den {
        eff_op
    } else {
        flip_op(eff_op)
    };
    let coeff_expr = Expr::add(vec![
        Expr::mul(vec![
            rat_expr(&c1),
            Expr::pow(Expr::func(FuncKind::Ln, vec![rat_expr(&b1)]), Expr::int(-1)),
        ]),
        Expr::mul(vec![
            rat_expr(&c2),
            Expr::pow(Expr::func(FuncKind::Ln, vec![rat_expr(&b2)]), Expr::int(-1)),
        ]),
    ]);
    let bound_expr = Expr::pow(
        Expr::Const(MathConst::E),
        Expr::mul(vec![rat_expr(&rhs_r), Expr::pow(coeff_expr, Expr::int(-1))]),
    );
    let bnd = if matches!(target_op, RelOp::Le | RelOp::Ge) {
        Bound::closed(bound_expr)
    } else {
        Bound::open(bound_expr)
    };
    let iv = if matches!(target_op, RelOp::Gt | RelOp::Ge) {
        Interval::new(bnd, Bound::pos_inf()).ok()?
    } else {
        Interval::new(Bound::open(Expr::int(0)), bnd).ok()?
    };
    Some(vec![iv])
}

fn split_log_x(e: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(var.clone()) => {
            let b = eval_const_exp_rat(&a[1], 0)?;
            (b.is_positive() && !b.is_one()).then_some((Rat::one(), b))
        }
        Expr::Mul(xs) if xs.len() == 2 => {
            let (r, l) = match (eval_const_exp_rat(&xs[0], 0), eval_const_exp_rat(&xs[1], 0)) {
                (Some(r), None) => (r, &xs[1]),
                (None, Some(r)) => (r, &xs[0]),
                _ => return None,
            };
            let (c, b) = split_log_x(l, var)?;
            Some((r.checked_mul(&c).ok()?, b))
        }
        _ => None,
    }
}
