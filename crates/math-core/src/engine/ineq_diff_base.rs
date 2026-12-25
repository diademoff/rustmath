//! Different-base exponential inequalities (`a^{P(x)} op b^{Q(x)}`),
//! two-base log linear inequalities (`c1*log_{b1}(x) + c2*log_{b2}(x) op rhs`),
//! and nested log peeling with rational-root endpoints (`log_2(log_{1/3}(log_5(x))) > 0`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Bound, CalcKind, CalcLine, Confidence, Constraint, Expr, FuncKind, Interval, MathConst, RelOp,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{const_base_primes, eval_const_rat, scale_vec, vec_to_const_rat};
use super::ineq_extra::{finish, flip_op};
use super::kernels::KernelOutcome;
use super::poly_extract::rat_expr;

pub(super) fn solve_diff_base(
    current: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(out) = solve_exp_diff_base(current, op, left, right, var)? {
        return Ok(Some(with_calc(
            out,
            var,
            Expr::add(vec![
                Expr::func(FuncKind::Ln, vec![left.clone()]),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::func(FuncKind::Ln, vec![right.clone()]),
                ]),
            ]),
        )));
    }
    if let Some(out) = solve_nested_log_root_leaf(current, op, left, right, var)? {
        return Ok(Some(with_calc(out, var, left.clone())));
    }
    Ok(solve_two_base_log_x(current, op, left, right, var)?
        .map(|out| with_calc(out, var, left.clone())))
}

fn with_calc(mut out: KernelOutcome, var: &SymbolId, expr: Expr) -> KernelOutcome {
    if out.step.detail.is_none() {
        let label = if var.as_str() == "L" { "M" } else { "L" };
        out.step.detail = Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new(label))),
            formula: None,
            var: None,
            chain: vec![expr],
            confidence: Confidence::Proved,
        }]));
    }
    out
}

fn split_base_exp(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    if !expr.free_symbols().contains(var) {
        let r = eval_const_rat(expr)?;
        if !r.is_positive() {
            return None;
        }
        return Some((r, UniPoly::from_coeffs(vec![Rat::one()]).ok()?));
    }
    let Expr::Pow(b, e) = expr else { return None };
    let r = eval_const_rat(b)?;
    if !r.is_positive() {
        return None;
    }
    let p = UniPoly::from_expr(e, var).ok()??;
    (p.degree().unwrap_or(0) <= 2).then_some((r, p))
}

fn ln_term(coeff: &Rat, base: &Rat) -> Option<Expr> {
    if coeff.is_zero() || base.is_one() {
        return None;
    }
    let ln_b = Expr::func(FuncKind::Ln, vec![rat_expr(base)]);
    Some(if coeff.is_one() {
        ln_b
    } else {
        Expr::mul(vec![rat_expr(coeff), ln_b])
    })
}

fn ln_combo(c1: &Rat, b1: &Rat, c2: &Rat, b2: &Rat) -> Expr {
    let mut terms = Vec::new();
    if let Some(t) = ln_term(c1, b1) {
        terms.push(t);
    }
    if let Some(t) = ln_term(&c2.neg_val(), b2) {
        terms.push(t);
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

/// Solves `b1^{P(x)} op b2^{Q(x)}` when `P(x)*ln(b1) - Q(x)*ln(b2)` is linear or pure quadratic.
fn solve_exp_diff_base(
    current: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (Some((b1, p)), Some((b2, q))) = (split_base_exp(left, var), split_base_exp(right, var))
    else {
        return Ok(None);
    };
    if p.degree().unwrap_or(0) == 0 && q.degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let c2 = ln_combo(&p.coeff(2), &b1, &q.coeff(2), &b2);
    let c1 = ln_combo(&p.coeff(1), &b1, &q.coeff(1), &b2);
    let c0 = ln_combo(&p.coeff(0), &b1, &q.coeff(0), &b2);
    let Some(s2) = crate::verify::exact_log_sum_sign(&c2) else {
        return Ok(None);
    };
    let Some(s1) = crate::verify::exact_log_sum_sign(&c1) else {
        return Ok(None);
    };
    let Some(s0) = crate::verify::exact_log_sum_sign(&c0) else {
        return Ok(None);
    };
    let closed = matches!(op, RelOp::Le | RelOp::Ge);
    let want_gt = matches!(op, RelOp::Gt | RelOp::Ge);
    if s2 == Ordering::Equal && s1 != Ordering::Equal {
        let root = canon(&Expr::mul(vec![
            Expr::int(-1),
            c0,
            Expr::pow(c1, Expr::int(-1)),
        ]))?;
        let bnd = mk_bound(closed, root);
        let iv = if want_gt == (s1 == Ordering::Greater) {
            Interval::new(bnd, Bound::pos_inf())?
        } else {
            Interval::new(Bound::neg_inf(), bnd)?
        };
        return finish(current, var, vec![iv], Vec::new());
    }
    if s2 != Ordering::Equal && s1 == Ordering::Equal {
        let ivs = pure_quad_intervals(s2, s0, c2, c0, want_gt, closed)?;
        return finish(current, var, ivs, Vec::new());
    }
    Ok(None)
}

fn mk_bound(closed: bool, e: Expr) -> Bound {
    if closed {
        Bound::closed(e)
    } else {
        Bound::open(e)
    }
}

fn pure_quad_intervals(
    s2: Ordering,
    s0: Ordering,
    c2: Expr,
    c0: Expr,
    want_gt: bool,
    closed: bool,
) -> Result<Vec<Interval>, Unsupported> {
    let outside = want_gt == (s2 == Ordering::Greater);
    if s2 == s0 {
        return Ok(if outside {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        });
    }
    if s0 == Ordering::Equal {
        return Ok(match (outside, closed) {
            (true, true) => vec![Interval::all_reals()],
            (true, false) => vec![
                Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0)))?,
                Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf())?,
            ],
            (false, true) => vec![Interval::new(
                Bound::closed(Expr::int(0)),
                Bound::closed(Expr::int(0)),
            )?],
            (false, false) => Vec::new(),
        });
    }
    let ratio = canon(&Expr::mul(vec![
        Expr::int(-1),
        c0,
        Expr::pow(c2, Expr::int(-1)),
    ]))?;
    let r = Expr::func(FuncKind::Sqrt, vec![ratio]);
    let neg_r = Expr::mul(vec![Expr::int(-1), r.clone()]);
    let (lo, hi) = (mk_bound(closed, neg_r), mk_bound(closed, r));
    Ok(if outside {
        vec![
            Interval::new(Bound::neg_inf(), lo)?,
            Interval::new(hi, Bound::pos_inf())?,
        ]
    } else {
        vec![Interval::new(lo, hi)?]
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

/// Peels nested `log_{b1}(... log_{bk}(x) ...) op c` when the innermost bound is `b^{p/q}` (`q in 2..=6`).
fn solve_nested_log_root_leaf(
    current: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(((lo_closed, lo_r), (hi_closed, hi_e, hi_f), guards)) =
        peel_nested_log(op, left, right, var)
    else {
        return Ok(None);
    };
    let lo_f =
        lo_r.numer().to_i64().unwrap_or(0) as f64 / lo_r.denom().to_i64().unwrap_or(1) as f64;
    if lo_f >= hi_f {
        return finish(current, var, Vec::new(), guards);
    }
    let iv = Interval::new(
        mk_bound(lo_closed, rat_expr(&lo_r)),
        mk_bound(hi_closed, hi_e),
    )?;
    finish(current, var, vec![iv], guards)
}

#[allow(clippy::type_complexity)]
fn peel_nested_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<((bool, Rat), (bool, Expr, f64), Vec<Constraint>)> {
    let (mut cur_op, mut lhs, mut rhs) = if !right.free_symbols().contains(var) {
        (op, left.clone(), right.clone())
    } else if !left.free_symbols().contains(var) {
        (flip_op(op), right.clone(), left.clone())
    } else {
        return None;
    };
    let mut guards = Vec::new();
    let mut lo = (false, Rat::zero());
    for _ in 0..6 {
        let (arg, base) = log_base_arg(&lhs)?;
        let b_rat = eval_const_rat(&base)?;
        if !b_rat.is_positive() || b_rat.is_one() {
            return None;
        }
        let c_rat = eval_const_rat(&rhs)?;
        guards.push(Constraint::positive(arg.clone()));
        let eff = if b_rat > Rat::one() {
            cur_op
        } else {
            flip_op(cur_op)
        };
        if arg == &Expr::Symbol(var.clone()) {
            let (end_e, end_f) = rat_pow_root_expr(&b_rat, &c_rat)?;
            if !matches!(eff, RelOp::Lt | RelOp::Le) {
                return None;
            }
            return Some((lo, (matches!(eff, RelOp::Le), end_e, end_f), guards));
        }
        let val =
            scale_vec(&const_base_primes(&base)?, &c_rat).and_then(|s| vec_to_const_rat(&s))?;
        if matches!(eff, RelOp::Lt | RelOp::Le)
            && let Some((a2, b2)) = log_base_arg(arg)
            && a2 == &Expr::Symbol(var.clone())
            && eval_const_rat(&b2).is_some_and(|r| r > Rat::one())
        {
            lo = (false, Rat::one());
        }
        cur_op = eff;
        lhs = arg.clone();
        rhs = rat_expr(&val);
    }
    None
}

fn rat_pow_root_expr(base: &Rat, exp: &Rat) -> Option<(Expr, f64)> {
    let q = exp.denom().to_i64()?;
    let p = exp.numer().to_i64()?;
    if !(2..=6).contains(&q) || p.abs() > 6 {
        return None;
    }
    let bp = base.checked_pow(i32::try_from(p).ok()?).ok()?;
    let bf = base.numer().to_i64()? as f64 / base.denom().to_i64()? as f64;
    let val = bf.powf(p as f64 / q as f64);
    let expr = if q == 2 {
        Expr::func(FuncKind::Sqrt, vec![rat_expr(&bp)])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(q), rat_expr(&bp)])
    };
    Some((expr, val))
}

/// Solves `c1*log_{b1}(x) + c2*log_{b2}(x) op rhs` (`sk_8_165`).
fn solve_two_base_log_x(
    current: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (eff_op, lhs, rhs_r) = match (eval_const_rat(right), eval_const_rat(left)) {
        (Some(r), None) => (op, left, r),
        (None, Some(r)) => (flip_op(op), right, r),
        _ => return Ok(None),
    };
    let Expr::Add(items) = lhs else {
        return Ok(None);
    };
    let [t1, t2] = items.as_slice() else {
        return Ok(None);
    };
    let (Some((c1, b1)), Some((c2, b2))) = (split_log_x(t1, var), split_log_x(t2, var)) else {
        return Ok(None);
    };
    let num_expr = ln_combo(&c1, &b2, &c2.neg_val(), &b1);
    let Some(s_num) = crate::verify::exact_log_sum_sign(&num_expr) else {
        return Ok(None);
    };
    if s_num == Ordering::Equal {
        return Ok(None);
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
    let bound_expr = canon(&Expr::pow(
        Expr::Const(MathConst::E),
        Expr::mul(vec![rat_expr(&rhs_r), Expr::pow(coeff_expr, Expr::int(-1))]),
    ))?;
    let guards = vec![Constraint::positive(Expr::Symbol(var.clone()))];
    let bnd = mk_bound(matches!(target_op, RelOp::Le | RelOp::Ge), bound_expr);
    let iv = if matches!(target_op, RelOp::Gt | RelOp::Ge) {
        Interval::new(bnd, Bound::pos_inf())?
    } else {
        Interval::new(Bound::open(Expr::int(0)), bnd)?
    };
    finish(current, var, vec![iv], guards)
}

fn split_log_x(e: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(var.clone()) => {
            let b = eval_const_rat(&a[1])?;
            (b.is_positive() && !b.is_one()).then_some((Rat::one(), b))
        }
        Expr::Mul(xs) if xs.len() == 2 => {
            let (r, l) = match (eval_const_rat(&xs[0]), eval_const_rat(&xs[1])) {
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
