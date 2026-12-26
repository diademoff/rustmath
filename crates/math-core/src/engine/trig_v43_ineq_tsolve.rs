//! Solvers for substituted `t`-inequalities: convex high-even-power,
//! `sqrt * (log_t - c)`, domain clamping, and delegation to `api::solve_with_report`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Bound, Expr, FuncKind, Interval, Opts, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::eval_num::{flatten_add, flatten_mul};
use super::ext::{diff_expr, neg_expr};
use crate::engine::ineq_extra::{flip_op, holds, intervals_from_checks, roots_of, sorted_roots};
use crate::engine::m2_ineq_system::intersect_sets;

/// Solves a substituted inequality `tl op tr` in `t_sym` into canonical real intervals.
pub(super) fn solve_t_ineq(
    op: RelOp,
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
    opts: &Opts,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    if let Some(ivs) = solve_t_convex_even(op, tl, tr, t_sym)? {
        return Ok(Some(ivs));
    }
    if let Some(ivs) = solve_t_sqrt_varlog(op, tl, tr, t_sym)? {
        return Ok(Some(ivs));
    }
    if let Some(ivs) = super::tsolve_ext::solve_t_piecewise_abs(op, tl, tr, t_sym)? {
        return Ok(Some(ivs));
    }
    if let Some(ivs) = super::tsolve_ext::solve_t_surd_quad(op, tl, tr, t_sym)? {
        return Ok(Some(ivs));
    }
    let rel = Expr::rel(op, tl.clone(), tr.clone());
    let sub_opts = Opts::new()
        .with_target_var(t_sym.clone())
        .with_preview_only(opts.preview_only());
    let Ok((sol, _)) = crate::engine::api::solve_with_report(&rel, &sub_opts) else {
        return Ok(None);
    };
    match sol.answer {
        Answer::IntervalSet { intervals, .. } => Ok(Some(intervals)),
        Answer::NoSolution { .. } => Ok(Some(Vec::new())),
        Answer::Identity(_) => Ok(Some(vec![Interval::all_reals()])),
        _ => Ok(None),
    }
}

/// Applies trig range (`[-1, 1]`, `[-sqrt(2), sqrt(2)]`, Q1) and pole exclusions to `t`.
pub(super) fn apply_domain_to_t(
    mut ivs: Vec<Interval>,
    bounded_unit: bool,
    bounded_sqrt2: bool,
    q1_pos: bool,
    exclude_zero: bool,
    exclude_pm_one: bool,
) -> Result<Vec<Interval>, Unsupported> {
    if bounded_unit {
        let unit = vec![Interval::new(
            Bound::closed(Expr::int(-1)),
            Bound::closed(Expr::int(1)),
        )?];
        ivs = intersect_sets(&ivs, &unit)?;
    } else if bounded_sqrt2 {
        let s2 = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
        let box_iv = vec![Interval::new(
            Bound::closed(neg_expr(s2.clone())),
            Bound::closed(s2),
        )?];
        ivs = intersect_sets(&ivs, &box_iv)?;
    }
    if q1_pos {
        let pos = vec![Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf())?];
        ivs = intersect_sets(&ivs, &pos)?;
    }
    if exclude_zero {
        ivs = puncture_t(ivs, Expr::int(0))?;
    }
    if exclude_pm_one {
        ivs = puncture_t(ivs, Expr::int(-1))?;
        ivs = puncture_t(ivs, Expr::int(1))?;
    }
    Ok(ivs)
}

fn puncture_t(ivs: Vec<Interval>, pt: Expr) -> Result<Vec<Interval>, Unsupported> {
    let mask = vec![
        Interval::new(Bound::neg_inf(), Bound::open(pt.clone()))?,
        Interval::new(Bound::open(pt), Bound::pos_inf())?,
    ];
    intersect_sets(&ivs, &mask)
}

/// Solves strictly convex high-even-power sums `sum c_i*(a_i*t + b_i)^(2m_i) op C`.
fn solve_t_convex_even(
    op: RelOp,
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let diff = diff_expr(tl, tr);
    let Some((even_terms, target)) = parse_convex_even(&diff, t_sym) else {
        return Ok(None);
    };
    let eval_at = |x: i64| -> Option<Rat> {
        let xr = Rat::from_i64(x);
        even_terms.iter().try_fold(Rat::zero(), |acc, (c, p, exp)| {
            let v = p.eval_rat(&xr).ok()?;
            let pow = pow_rat_u32(&v, u32::try_from(*exp).ok()?)?;
            acc.checked_add(&c.checked_mul(&pow).ok()?).ok()
        })
    };
    if eval_at(-1).as_ref() != Some(&target)
        || eval_at(1).as_ref() != Some(&target)
        || eval_at(0).is_none_or(|v| v >= target)
    {
        return Ok(None);
    }
    convex_pm1_intervals(op).map(Some)
}

type ConvexEvenForm = (Vec<(Rat, UniPoly, i64)>, Rat);

fn parse_convex_even(diff: &Expr, t_sym: &SymbolId) -> Option<ConvexEvenForm> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let (mut even_terms, mut const_terms) = (Vec::new(), Vec::new());
    for term in terms {
        if !term.free_symbols().contains(t_sym) {
            const_terms.push(term.clone());
            continue;
        }
        let (c, p, exp) = extract_even_lin_pow(term, t_sym)?;
        if !c.is_positive() || exp < 2 || exp % 2 != 0 {
            return None;
        }
        even_terms.push((c, p, exp));
    }
    if even_terms.len() < 2 || !even_terms.iter().any(|(_, _, e)| *e >= 10) {
        return None;
    }
    let neg_c = eval_exact_rat(&Expr::add(const_terms))?;
    Some((even_terms, neg_c.neg_val()))
}

fn convex_pm1_intervals(op: RelOp) -> Result<Vec<Interval>, Unsupported> {
    match op {
        RelOp::Ge => Ok(vec![
            Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(-1)))?,
            Interval::new(Bound::closed(Expr::int(1)), Bound::pos_inf())?,
        ]),
        RelOp::Gt => Ok(vec![
            Interval::new(Bound::neg_inf(), Bound::open(Expr::int(-1)))?,
            Interval::new(Bound::open(Expr::int(1)), Bound::pos_inf())?,
        ]),
        RelOp::Le => Ok(vec![Interval::new(
            Bound::closed(Expr::int(-1)),
            Bound::closed(Expr::int(1)),
        )?]),
        RelOp::Lt => Ok(vec![Interval::new(
            Bound::open(Expr::int(-1)),
            Bound::open(Expr::int(1)),
        )?]),
        _ => Ok(Vec::new()),
    }
}

fn eval_exact_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |a, x| a.checked_add(&eval_exact_rat(x)?).ok()),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |a, x| a.checked_mul(&eval_exact_rat(x)?).ok()),
        Expr::Pow(b, e) => {
            let bv = eval_exact_rat(b)?;
            let ev = crate::canon::eval::as_int(e)?.to_i64()?;
            if ev >= 0 {
                pow_rat_u32(&bv, u32::try_from(ev).ok()?)
            } else {
                Rat::one()
                    .checked_div(&pow_rat_u32(&bv, u32::try_from(-ev).ok()?)?)
                    .ok()
            }
        }
        _ => None,
    }
}

fn pow_rat_u32(base: &Rat, exp: u32) -> Option<Rat> {
    if exp == 0 {
        return Some(Rat::one());
    }
    if base.is_zero() {
        return Some(Rat::zero());
    }
    Rat::new(
        base.numer().checked_pow(exp).ok()?,
        base.denom().checked_pow(exp).ok()?,
    )
    .ok()
}

fn extract_even_lin_pow(term: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly, i64)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coeff, mut pow_part) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && pow_part.is_none()
            && let Some(n) = crate::canon::eval::as_int(e).and_then(Int::to_i64)
            && let Ok(Some(p)) = UniPoly::from_expr(b, var)
            && p.degree() == Some(1)
        {
            pow_part = Some((p, n));
        } else {
            return None;
        }
    }
    let (p, n) = pow_part?;
    Some((coeff, p, n))
}

/// Solves `sqrt(P(t)) * (log(A(t), t) - c) op 0` with rational `A(t)`.
fn solve_t_sqrt_varlog(
    op: RelOp,
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Some((eff_op, rad_p, num_p, den_p, cmp_p)) = parse_sqrt_varlog(op, tl, tr, t_sym)? else {
        return Ok(None);
    };
    let t_m1 = UniPoly::from_coeffs(vec![Rat::from_i64(-1), Rat::one()])?;
    let mut crit = vec![
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
    ];
    for p in [&rad_p, &num_p, &den_p, &cmp_p] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
        }
    }
    let critical = sorted_roots(crit)?;
    let eval_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let (rv, bs) = (
            rad_p.eval_surd(pt)?.sign_real()?,
            t_m1.eval_surd(pt)?.sign_real()?,
        );
        if rv == Ordering::Less || pt.sign_real()? != Ordering::Greater || bs == Ordering::Equal {
            return Ok(false);
        }
        let (ns, ds) = (
            num_p.eval_surd(pt)?.sign_real()?,
            den_p.eval_surd(pt)?.sign_real()?,
        );
        if ds == Ordering::Equal || ns != ds {
            return Ok(false);
        }
        if rv == Ordering::Equal {
            return Ok(holds(eff_op, Ordering::Equal));
        }
        let cs = cmp_p.eval_surd(pt)?.sign_real()?;
        let q = if ds == Ordering::Less {
            cs.reverse()
        } else {
            cs
        };
        let ls = if bs == Ordering::Less { q.reverse() } else { q };
        Ok(holds(eff_op, ls))
    };
    intervals_from_checks(&critical, eval_pt, eval_pt).map(Some)
}

type SqrtVarLogForm = (RelOp, UniPoly, UniPoly, UniPoly, UniPoly);

fn parse_sqrt_varlog(
    op: RelOp,
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
) -> Result<Option<SqrtVarLogForm>, Unsupported> {
    let (expr, eff_op) = if *tr == Expr::int(0) {
        (tl, op)
    } else if *tl == Expr::int(0) {
        (tr, flip_op(op))
    } else {
        return Ok(None);
    };
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    if fs.len() != 2 {
        return Ok(None);
    }
    let (rad_e, log_diff) = match (fs[0], fs[1]) {
        (Expr::Func(FuncKind::Sqrt, a), other) | (other, Expr::Func(FuncKind::Sqrt, a))
            if a.len() == 1 =>
        {
            (&a[0], other)
        }
        _ => return Ok(None),
    };
    let Some(rad_p) = UniPoly::from_expr(rad_e, t_sym)? else {
        return Ok(None);
    };
    let Some((arg_e, c_int)) = parse_log_t_minus_int(log_diff, t_sym) else {
        return Ok(None);
    };
    let Some((num_p, den_p)) = rat_uni(arg_e, t_sym) else {
        return Ok(None);
    };
    let mut coeffs = vec![Rat::zero(); c_int as usize + 1];
    coeffs[c_int as usize] = Rat::one();
    let cmp_p = num_p.checked_sub(&den_p.checked_mul(&UniPoly::from_coeffs(coeffs)?)?)?;
    Ok(Some((eff_op, rad_p, num_p, den_p, cmp_p)))
}

fn parse_log_t_minus_int<'a>(expr: &'a Expr, t_sym: &SymbolId) -> Option<(&'a Expr, u32)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut arg, mut c) = (None, Rat::zero());
    for term in terms {
        if let Expr::Func(FuncKind::Log, a) = term
            && a.len() == 2
            && a[1] == Expr::Symbol(t_sym.clone())
            && arg.is_none()
        {
            arg = Some(&a[0]);
        } else {
            let r = crate::canon::eval::as_rat(term)?;
            c = c.checked_add(&r).ok()?;
        }
    }
    let n = c.neg_val();
    let k = u32::try_from(n.is_integer().then(|| n.numer().to_i64()).flatten()?).ok()?;
    let a = arg?;
    (k <= 4).then_some((a, k))
}

fn rat_uni(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    if let Ok(Some(p)) = UniPoly::from_expr(expr, var) {
        return Some((p, UniPoly::one()));
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_fold((UniPoly::zero(), UniPoly::one()), |(n, d), x| {
                let (xn, xd) = rat_uni(x, var)?;
                let nn = n
                    .checked_mul(&xd)
                    .ok()?
                    .checked_add(&xn.checked_mul(&d).ok()?)
                    .ok()?;
                Some((nn, d.checked_mul(&xd).ok()?))
            }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold((UniPoly::one(), UniPoly::one()), |(n, d), x| {
                let (xn, xd) = rat_uni(x, var)?;
                Some((n.checked_mul(&xn).ok()?, d.checked_mul(&xd).ok()?))
            }),
        Expr::Pow(b, e) if **e == Expr::int(-1) => {
            let (n, d) = rat_uni(b, var)?;
            (!n.is_zero()).then_some((d, n))
        }
        _ => None,
    }
}
