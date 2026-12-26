//! Pure exact TCB verifier for Route 5A boundedness contradictions (`NoSolution`)
//! and unique-vertex extrema locks (`Confidence::Proved`, zero floats).

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{domain_check, exact_eval, obligations::VerificationContext, rat_interval};
use super::eval_util::{const_eq, flatten_mul, pow_rat_u32, simplify_const};

/// Pure TCB certified rational-interval contradiction proof (`NoSolution`).
pub(super) fn verify_bounded_contradiction(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let (Some((l_lo, l_hi)), Some((r_lo, r_hi))) =
        (tcb_range(left, var, 0), tcb_range(right, var, 0))
    else {
        return false;
    };
    match op {
        RelOp::Le => l_lo.zip(r_hi).is_some_and(|(a, b)| a > b),
        RelOp::Lt => l_lo.zip(r_hi).is_some_and(|(a, b)| a >= b),
        RelOp::Ge => l_hi.zip(r_lo).is_some_and(|(a, b)| a < b),
        RelOp::Gt => l_hi.zip(r_lo).is_some_and(|(a, b)| a <= b),
        _ => false,
    }
}

/// Pure TCB certified unique-vertex extrema lock (`cos^2(u) * log_b(quad) >= c`).
pub(super) fn verify_bounded_lock(
    _ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<Result<Confidence, VerifyFailure>> {
    let (prod_e, rhs_e) = match op {
        RelOp::Ge => (left, right),
        RelOp::Le => (right, left),
        _ => return None,
    };
    let [iv] = intervals else {
        return None;
    };
    let (Endpoint::Finite(le), Endpoint::Finite(he)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        return None;
    };
    if !iv.lower().is_inclusive() || !iv.upper().is_inclusive() || !const_eq(le, he) {
        return None;
    }
    let (trig_sq, base_r, p, exp) = extract_lock_parts(prod_e, rhs_e, var)?;
    let x0 = p
        .coeff(1)
        .neg_val()
        .checked_div(&p.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let target = base_r.checked_pow(exp).ok()?;
    let peak = p.eval_rat(&x0).ok()?;
    let x0_e = Expr::Rat(x0);
    let t_at = simplify_const(&domain_check::substitute_expr(trig_sq, var, &x0_e), 0);
    let ok = peak == target && const_eq(le, &x0_e) && const_eq(&t_at, &Expr::int(1));
    Some(
        ok.then_some(Confidence::Proved)
            .ok_or(VerifyFailure::IntervalSignMismatch),
    )
}

fn extract_lock_parts<'a>(
    prod_e: &'a Expr,
    rhs_e: &Expr,
    var: &SymbolId,
) -> Option<(&'a Expr, Rat, UniPoly, i32)> {
    let rhs_r = exact_eval::constant_rational(rhs_e)?;
    let exp = i32::try_from(
        rhs_r
            .is_integer()
            .then(|| rhs_r.numer().to_i64())
            .flatten()?,
    )
    .ok()?;
    let mut fs = Vec::new();
    flatten_mul(prod_e, &mut fs);
    if fs.len() != 2 {
        return None;
    }
    let is_sq = |e: &Expr| {
        matches!(e, Expr::Pow(b, p) if **p == Expr::int(2)
            && matches!(b.as_ref(), Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1))
    };
    let (trig_sq, log_f) = if is_sq(fs[0]) {
        (fs[0], fs[1])
    } else if is_sq(fs[1]) {
        (fs[1], fs[0])
    } else {
        return None;
    };
    let (arg, base_r) = match log_f {
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => (&a[0], Rat::from_i64(10)),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            (&a[0], exact_eval::constant_rational(&a[1])?)
        }
        _ => return None,
    };
    if base_r <= Rat::one() || !rhs_r.is_positive() {
        return None;
    }
    let p = UniPoly::from_expr(arg, var).ok()??;
    (p.degree() == Some(2) && p.coeff(2).is_negative()).then_some((trig_sq, base_r, p, exp))
}

fn tcb_range(expr: &Expr, var: &SymbolId, d: usize) -> Option<(Option<Rat>, Option<Rat>)> {
    if d > 24 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        let (lo, hi) = rat_interval::rat_interval(expr, 0)?;
        return Some((Some(lo), Some(hi)));
    }
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 => {
            Some((Some(Rat::from_i64(-1)), Some(Rat::one())))
        }
        Expr::Add(xs) => {
            xs.iter()
                .try_fold((Some(Rat::zero()), Some(Rat::zero())), |(lo, hi), x| {
                    let (a, b) = tcb_range(x, var, d + 1)?;
                    Some((
                        lo.zip(a).and_then(|(u, v)| u.checked_add(&v).ok()),
                        hi.zip(b).and_then(|(u, v)| u.checked_add(&v).ok()),
                    ))
                })
        }
        Expr::Mul(xs) => tcb_range_mul(xs, var, d + 1),
        Expr::Pow(b, e) => tcb_range_pow(b, e, var, d + 1),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => tcb_range_sqrt(&a[0], var, d + 1),
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && exact_eval::as_int(&a[0]).and_then(Int::to_i64) == Some(3) =>
        {
            tcb_range_cbrt(&a[1], var, d + 1)
        }
        _ => None,
    }
}

fn tcb_range_sqrt(arg: &Expr, var: &SymbolId, d: usize) -> Option<(Option<Rat>, Option<Rat>)> {
    let (lo, hi) = tcb_range(arg, var, d)?;
    let nlo = lo
        .filter(|r| !r.is_negative())
        .and_then(|r| {
            rat_interval::rat_interval(&Expr::func(FuncKind::Sqrt, vec![Expr::Rat(r)]), 0)
        })
        .map(|(x, _)| x)
        .or(Some(Rat::zero()));
    let nhi = hi
        .filter(|r| !r.is_negative())
        .and_then(|r| {
            rat_interval::rat_interval(&Expr::func(FuncKind::Sqrt, vec![Expr::Rat(r)]), 0)
        })
        .map(|(_, y)| y);
    Some((nlo, nhi))
}

fn tcb_range_cbrt(arg: &Expr, var: &SymbolId, d: usize) -> Option<(Option<Rat>, Option<Rat>)> {
    let (lo, hi) = tcb_range(arg, var, d)?;
    let nlo = lo
        .and_then(|r| rat_interval::rat_interval(&Expr::root(Expr::int(3), Expr::Rat(r)), 0))
        .map(|(x, _)| x);
    let nhi = hi
        .and_then(|r| rat_interval::rat_interval(&Expr::root(Expr::int(3), Expr::Rat(r)), 0))
        .map(|(_, y)| y);
    Some((nlo, nhi))
}

fn tcb_range_mul(xs: &[Expr], var: &SymbolId, d: usize) -> Option<(Option<Rat>, Option<Rat>)> {
    let (mut lo, mut hi) = (Some(Rat::one()), Some(Rat::one()));
    for x in xs {
        let (a, b) = tcb_range(x, var, d)?;
        if let (Some(l1), Some(h1), Some(l2), Some(h2)) = (&lo, &hi, &a, &b) {
            let ps = [
                l1.checked_mul(l2).ok()?,
                l1.checked_mul(h2).ok()?,
                h1.checked_mul(l2).ok()?,
                h1.checked_mul(h2).ok()?,
            ];
            lo = ps.iter().min().cloned();
            hi = ps.iter().max().cloned();
        } else if let (Some(c), Some(l2), None) =
            (lo.as_ref().filter(|x| Some(*x) == hi.as_ref()), &a, &b)
        {
            if c.is_positive() {
                lo = Some(c.checked_mul(l2).ok()?);
                hi = None;
            } else if c.is_negative() {
                hi = Some(c.checked_mul(l2).ok()?);
                lo = None;
            } else {
                lo = Some(Rat::zero());
                hi = Some(Rat::zero());
            }
        } else {
            return None;
        }
    }
    Some((lo, hi))
}

fn tcb_range_pow(
    b: &Expr,
    e: &Expr,
    var: &SymbolId,
    d: usize,
) -> Option<(Option<Rat>, Option<Rat>)> {
    if exact_eval::as_int(e).and_then(Int::to_i64) == Some(2) {
        return Some((Some(Rat::zero()), None));
    }
    if !b.free_symbols().is_empty() {
        return None;
    }
    let (blo, bhi) = rat_interval::rat_interval(b, 0)?;
    if blo <= Rat::one() {
        return None;
    }
    let (elo, ehi) = tcb_range(e, var, d)?;
    Some((
        eval_pow_bound(&blo, elo).or(Some(Rat::zero())),
        eval_pow_bound(&bhi, ehi),
    ))
}

fn eval_pow_bound(base: &Rat, exp: Option<Rat>) -> Option<Rat> {
    let r = exp?;
    if r.is_zero() {
        return Some(Rat::one());
    }
    if r.is_integer() && r.is_positive() {
        let k = u32::try_from(r.numer().to_i64()?).ok()?;
        return (k <= 16).then(|| pow_rat_u32(base, k)).flatten();
    }
    None
}
