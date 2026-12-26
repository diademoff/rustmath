//! Layer A exact algebraic TCB verifier for periodic convex-even, log-square,
//! and single-atom rational trigonometric inequalities (`Confidence::Proved`, zero floats).

#![forbid(unsafe_code)]

use crate::ast::{
    Confidence, Expr, FuncKind, MathConst, PeriodicInterval, RelOp, SymbolId, VerifyFailure,
};
use crate::num::{Int, Rat};

use super::super::{eval, exact_eval, obligations::VerificationContext};
use super::eval_util::{
    AngleLin, PeriodKind, const_eq, flatten_add, flatten_mul, linear_angle, parse_period,
    period_expr, pi_expr, pow_rat_u32, rat_expr,
};
use super::rat_check;

/// Attempts an exact algebraic (`Confidence::Proved`) verification of a periodic inequality.
pub(super) fn verify_exact_periodic(
    _ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[PeriodicInterval],
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some(res) = verify_convex_even_tan(op, left, right, var, intervals) {
        return Some(res);
    }
    if let Some(res) = verify_log_square_domain(op, left, right, var, intervals) {
        return Some(res);
    }
    rat_check::verify_rational_single_atom(op, left, right, var, Some(intervals))
}

/// Certifies an empty periodic trig inequality via exact Sturm root completeness.
pub(super) fn verify_exact_periodic_empty(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    rat_check::verify_rational_single_atom(op, left, right, var, None)
        .map(|r| r.map_err(|_| VerifyFailure::NoSolutionUnproved))
}

/// Certifies `sum c_i*(a_i*tan(u) + b_i)^(2m_i) op C` (`c_i > 0`, `f(-1) == f(1) == C`, `f(0) < C`).
fn verify_convex_even_tan(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[PeriodicInterval],
) -> Option<Result<Confidence, VerifyFailure>> {
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let (tan_arg, even_terms, target) = collect_tan_even_terms(&diff, var)?;
    let lin = linear_angle(&tan_arg, var)?;
    let eval_at = |t: i64| -> Option<Rat> {
        let tr = Rat::from_i64(t);
        even_terms
            .iter()
            .try_fold(Rat::zero(), |acc, (c, a, b, exp)| {
                let v = a.checked_mul(&tr).ok()?.checked_add(b).ok()?;
                let pw = pow_rat_u32(&v, u32::try_from(*exp).ok()?)?;
                acc.checked_add(&c.checked_mul(&pw).ok()?).ok()
            })
    };
    if eval_at(-1).as_ref() != Some(&target)
        || eval_at(1).as_ref() != Some(&target)
        || eval_at(0).is_none_or(|v| v >= target)
    {
        return None;
    }
    let half = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let qtr = pi_expr(&Rat::new(Int::one(), Int::from_i64(4)).ok()?);
    let neg_half = Expr::mul(vec![Expr::int(-1), half.clone()]);
    let neg_qtr = Expr::mul(vec![Expr::int(-1), qtr.clone()]);
    let expected = match op {
        RelOp::Ge => vec![(neg_half, neg_qtr, false, true), (qtr, half, true, false)],
        RelOp::Gt => vec![(neg_half, neg_qtr, false, false), (qtr, half, false, false)],
        RelOp::Le => vec![(neg_qtr, qtr, true, true)],
        RelOp::Lt => vec![(neg_qtr, qtr, false, false)],
        _ => return None,
    };
    let ok = match_u_intervals(&expected, 1, &lin, intervals);
    Some(
        ok.then_some(Confidence::Proved)
            .ok_or(VerifyFailure::IntervalSignMismatch),
    )
}

type TanEvenTerm = (Rat, Rat, Rat, i64);

fn collect_tan_even_terms(diff: &Expr, var: &SymbolId) -> Option<(Expr, Vec<TanEvenTerm>, Rat)> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let (mut tan_arg, mut even_terms, mut const_terms) = (None, Vec::new(), Vec::new());
    for term in terms {
        if !term.free_symbols().contains(var) {
            const_terms.push(term.clone());
            continue;
        }
        let (c, a, b, arg, exp) = extract_tan_even_term(term, var)?;
        if !c.is_positive() || exp < 2 || exp % 2 != 0 {
            return None;
        }
        if tan_arg
            .as_ref()
            .is_some_and(|prev| !eval::equivalent(prev, &arg))
        {
            return None;
        }
        tan_arg.get_or_insert(arg);
        even_terms.push((c, a, b, exp));
    }
    if even_terms.len() < 2 {
        return None;
    }
    let neg_c = eval_exact_rat(&Expr::add(const_terms))?;
    Some((tan_arg?, even_terms, neg_c.neg_val()))
}

fn extract_tan_even_term(term: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat, Expr, i64)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coeff, mut pow_p) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && pow_p.is_none()
            && let Some(n) = exact_eval::as_int(e).and_then(Int::to_i64)
            && let Some((a, c0, arg)) = linear_in_tan(b, var)
        {
            pow_p = Some((a, c0, arg, n));
        } else {
            return None;
        }
    }
    let (a, c0, arg, n) = pow_p?;
    Some((coeff, a, c0, arg, n))
}

fn linear_in_tan(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Expr)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut a, mut b, mut arg) = (Rat::zero(), Rat::zero(), None);
    for t in terms {
        if !t.free_symbols().contains(var) {
            b = b.checked_add(&exact_eval::constant_rational(t)?).ok()?;
            continue;
        }
        let mut fs = Vec::new();
        flatten_mul(t, &mut fs);
        let (mut c, mut cur_arg) = (Rat::one(), None);
        for f in fs {
            if let Some(r) = exact_eval::constant_rational(f) {
                c = c.checked_mul(&r).ok()?;
            } else if let Expr::Func(FuncKind::Tan, xs) = f
                && xs.len() == 1
                && cur_arg.is_none()
            {
                cur_arg = Some(xs[0].clone());
            } else {
                return None;
            }
        }
        let u = cur_arg?;
        if arg.as_ref().is_some_and(|prev| !eval::equivalent(prev, &u)) {
            return None;
        }
        arg.get_or_insert(u);
        a = a.checked_add(&c).ok()?;
    }
    let a_expr = arg?;
    (!a.is_zero()).then_some((a, b, a_expr))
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
            let ev = exact_eval::as_int(e)?.to_i64()?;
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

/// Certifies `(log_b(sin u) - log_b(sin 2u))^2 >= 0` (holds on `u in (0, pi/2) mod 2pi`).
fn verify_log_square_domain(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[PeriodicInterval],
) -> Option<Result<Confidence, VerifyFailure>> {
    let diff = match op {
        RelOp::Ge => Expr::add(vec![
            left.clone(),
            Expr::mul(vec![Expr::int(-1), right.clone()]),
        ]),
        RelOp::Le => Expr::add(vec![
            right.clone(),
            Expr::mul(vec![Expr::int(-1), left.clone()]),
        ]),
        _ => return None,
    };
    let base_u = extract_log_sin_pair(&diff)?;
    let lin = linear_angle(&base_u, var)?;
    let half = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let ok = match_u_intervals(&[(Expr::int(0), half, false, false)], 2, &lin, intervals);
    Some(
        ok.then_some(Confidence::Proved)
            .ok_or(VerifyFailure::IntervalSignMismatch),
    )
}

fn extract_log_sin_pair(diff: &Expr) -> Option<Expr> {
    let mut logs = Vec::new();
    collect_logs(diff, &mut logs);
    let mut uniq: Vec<Expr> = Vec::new();
    for l in logs {
        if !uniq.contains(&l) {
            uniq.push(l);
        }
    }
    if uniq.len() != 2 {
        return None;
    }
    let sq = Expr::pow(
        Expr::add(vec![
            uniq[0].clone(),
            Expr::mul(vec![Expr::int(-1), uniq[1].clone()]),
        ]),
        Expr::int(2),
    );
    if !eval::eval_diff_is_zero(diff, &sq) {
        return None;
    }
    let (Expr::Func(FuncKind::Log, a1), Expr::Func(FuncKind::Log, a2)) = (&uniq[0], &uniq[1])
    else {
        return None;
    };
    if a1.len() != 2 || a2.len() != 2 || !const_eq(&a1[1], &a2[1]) {
        return None;
    }
    let (Expr::Func(FuncKind::Sin, s1), Expr::Func(FuncKind::Sin, s2)) = (&a1[0], &a2[0]) else {
        return None;
    };
    if s1.len() != 1 || s2.len() != 1 {
        return None;
    }
    if eval::equivalent(&Expr::mul(vec![Expr::int(2), s1[0].clone()]), &s2[0]) {
        Some(s1[0].clone())
    } else if eval::equivalent(&Expr::mul(vec![Expr::int(2), s2[0].clone()]), &s1[0]) {
        Some(s2[0].clone())
    } else {
        None
    }
}

fn collect_logs(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => out.push(e.clone()),
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_logs(x, out));
        }
        Expr::Pow(b, p) => {
            collect_logs(b, out);
            collect_logs(p, out);
        }
        _ => {}
    }
}

/// Pure exact modulo-period bijection check between expected `u`-intervals and `claimed`.
pub(super) fn match_u_intervals(
    expected_u: &[(Expr, Expr, bool, bool)],
    unit_pi: i64,
    lin: &AngleLin,
    claimed: &[PeriodicInterval],
) -> bool {
    let Some(per) = scale_period(unit_pi, lin) else {
        return false;
    };
    let Some(exp_claimed) = expand_claimed_to_period(claimed, &per) else {
        return false;
    };
    if exp_claimed.len() != expected_u.len() {
        return false;
    }
    let neg_s = matches!(&lin.slope, PeriodKind::Rat(s) | PeriodKind::Pi(s) if s.is_negative());
    let per_e = period_expr(&per);
    let mut used = vec![false; exp_claimed.len()];
    for (ul, uh, lc, hc) in expected_u {
        let (Some(xl), Some(xh)) = (shift_u_to_x(ul, lin), shift_u_to_x(uh, lin)) else {
            return false;
        };
        let target = if neg_s {
            (xh, xl, *hc, *lc)
        } else {
            (xl, xh, *lc, *hc)
        };
        let Some(idx) = exp_claimed
            .iter()
            .enumerate()
            .position(|(i, cand)| !used[i] && matches_shifted_interval(cand, &target, &per_e))
        else {
            return false;
        };
        used[idx] = true;
    }
    true
}

fn matches_shifted_interval(
    cand: &(Expr, Expr, bool, bool),
    target: &(Expr, Expr, bool, bool),
    per_e: &Expr,
) -> bool {
    if cand.2 != target.2 || cand.3 != target.3 {
        return false;
    }
    (-2..=2).any(|k| {
        let sh = |e: &Expr| {
            if k == 0 {
                e.clone()
            } else {
                Expr::add(vec![
                    e.clone(),
                    Expr::mul(vec![Expr::int(k), per_e.clone()]),
                ])
            }
        };
        const_eq(&cand.0, &sh(&target.0)) && const_eq(&cand.1, &sh(&target.1))
    })
}

fn expand_claimed_to_period(
    claimed: &[PeriodicInterval],
    target: &PeriodKind,
) -> Option<Vec<(Expr, Expr, bool, bool)>> {
    let mut out = Vec::new();
    for iv in claimed {
        let pc = parse_period(&iv.period)?;
        let mult = period_div_int(target, &pc)?;
        for j in 0..mult {
            let add_j = |e: &Expr| {
                if j == 0 {
                    e.clone()
                } else {
                    Expr::add(vec![
                        e.clone(),
                        Expr::mul(vec![Expr::int(j), iv.period.clone()]),
                    ])
                }
            };
            out.push((
                add_j(&iv.lower),
                add_j(&iv.upper),
                iv.lower_closed,
                iv.upper_closed,
            ));
        }
    }
    Some(out)
}

fn period_div_int(big: &PeriodKind, small: &PeriodKind) -> Option<i64> {
    let q = match (big, small) {
        (PeriodKind::Pi(a), PeriodKind::Pi(b)) | (PeriodKind::Rat(a), PeriodKind::Rat(b)) => {
            a.checked_div(b).ok()?
        }
        _ => return None,
    };
    let k = q.is_integer().then(|| q.numer().to_i64()).flatten()?;
    (1..=4).contains(&k).then_some(k)
}

fn scale_period(unit_pi: i64, lin: &AngleLin) -> Option<PeriodKind> {
    let unit = Rat::from_i64(unit_pi);
    Some(match &lin.slope {
        PeriodKind::Rat(s) => PeriodKind::Pi(unit.checked_div(&s.abs()).ok()?),
        PeriodKind::Pi(s) => PeriodKind::Rat(unit.checked_div(&s.abs()).ok()?),
    })
}

fn shift_u_to_x(u: &Expr, lin: &AngleLin) -> Option<Expr> {
    let diff = Expr::add(vec![
        u.clone(),
        Expr::mul(vec![Expr::int(-1), lin.shift.clone()]),
    ]);
    Some(match &lin.slope {
        PeriodKind::Rat(s) => Expr::mul(vec![diff, rat_expr(&Rat::one().checked_div(s).ok()?)]),
        PeriodKind::Pi(s) => Expr::mul(vec![
            diff,
            rat_expr(&Rat::one().checked_div(s).ok()?),
            Expr::pow(Expr::Const(MathConst::Pi), Expr::int(-1)),
        ]),
    })
}
