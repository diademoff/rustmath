//! Independent TCB verification for extended radical-pair inequalities:
//! 1. `c1*sqrt(A(x)) + c2*sqrt(B(x)) op c3` (rational or pure-surd `c3`).
//! 2. Factorable `c0*sqrt(A*B) + c1*sqrt(A) + c2*sqrt(B) + c3 op 0` (`c0*c3 == c1*c2`).
//! 3. `b*|k*sqrt(u(x)) + c| + m*sqrt(u(x)) + P(x) op 0` and `b*|L(x)| + m*sqrt(u(x)) + P(x) op 0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exact_eval;
use super::super::ineq_rad_val_verify::{RadVal, sign_rad};
use super::super::interval_scan::{cell_samples, sorted_critical};
use super::super::obligations::VerificationContext;
use super::{build_ivs, certified_roots, has_nonneg_guard, holds_op, nth_root_argument};

#[path = "ineq_rad_pair_verify_ext2.rs"]
mod ext2;

pub(super) fn expected_ext_intervals(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<Interval>> {
    let (rads, ivs) = two_sqrt_const_intervals(op, left, right, var, hints)
        .or_else(|| ext2::factorable_prod_intervals(op, left, right, var, hints))
        .or_else(|| ext2::two_branch_sqrt_intervals(op, left, right, var, hints))?;
    rads.iter().all(|r| has_nonneg_guard(ctx, r)).then_some(ivs)
}

pub(super) fn expected_ext_intervals_no_ctx(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    two_sqrt_const_intervals(op, left, right, var, &[])
        .or_else(|| ext2::factorable_prod_intervals(op, left, right, var, &[]))
        .or_else(|| ext2::two_branch_sqrt_intervals(op, left, right, var, &[]))
        .map(|(_, ivs)| ivs)
}

fn flatten_signed(e: &Expr, sc: &Rat, depth: usize, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    if depth > 32 {
        return None;
    }
    if let Expr::Add(xs) = e {
        return xs
            .iter()
            .try_for_each(|x| flatten_signed(x, sc, depth + 1, out));
    }
    if let Expr::Mul(xs) = e {
        let (mut k, mut ys_opt, mut ok) = (Rat::one(), None, true);
        for x in xs {
            if let Some(r) = exact_eval::constant_rational(x) {
                k = k.checked_mul(&r).ok()?;
            } else if let Expr::Add(ys) = x
                && ys_opt.is_none()
            {
                ys_opt = Some(ys.as_slice());
            } else {
                ok = false;
                break;
            }
        }
        if ok && let Some(ys) = ys_opt {
            let next = sc.checked_mul(&k).ok()?;
            return ys
                .iter()
                .try_for_each(|y| flatten_signed(y, &next, depth + 1, out));
        }
    }
    out.push((sc.clone(), e.clone()));
    Some(())
}

fn collect_diff_terms(left: &Expr, right: &Expr) -> Option<Vec<(Rat, Expr)>> {
    let mut out = Vec::new();
    flatten_signed(left, &Rat::one(), 0, &mut out)?;
    flatten_signed(right, &Rat::from_i64(-1), 0, &mut out)?;
    Some(out)
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

fn scaled_var_sqrts(expr: &Expr, var: &SymbolId) -> Option<(Rat, Vec<Expr>)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut sqrts) = (Rat::one(), Vec::new());
    for f in factors {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Some((2, rad)) = nth_root_argument(f)
            && rad.free_symbols().contains(var)
        {
            sqrts.push(rad.clone());
        } else {
            return None;
        }
    }
    (!coeff.is_zero() && !sqrts.is_empty()).then_some((coeff, sqrts))
}

fn rad_sign(a: QuadSurd, b: &Rat, g: &QuadSurd) -> Option<Ordering> {
    sign_rad(
        &RadVal {
            a,
            b: QuadSurd::from_rat(b),
        },
        g,
    )
}

struct TwoSqrtConst {
    c1: Rat,
    c2: Rat,
    a_expr: Expr,
    b_expr: Expr,
    pa: UniPoly,
    pb: UniPoly,
    c3: QuadSurd,
    c3_sq: Rat,
}

fn parse_two_sqrt_const(left: &Expr, right: &Expr, var: &SymbolId) -> Option<TwoSqrtConst> {
    let (mut sqrts, mut consts) = (Vec::new(), Vec::new());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((c, mut rs)) = scaled_var_sqrts(&term, var)
            && rs.len() == 1
        {
            sqrts.push((sc.checked_mul(&c).ok()?, rs.remove(0)));
        } else if term.free_symbols().is_empty() {
            let c = sc.neg_val();
            consts.push(if c.is_one() {
                term
            } else {
                Expr::mul(vec![Expr::Rat(c), term])
            });
        } else {
            return None;
        }
    }
    if sqrts.len() != 2 {
        return None;
    }
    let ((c2, b_expr), (c1, a_expr)) = (sqrts.pop()?, sqrts.pop()?);
    let rhs = if consts.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(consts)
    };
    let c3 = exact_eval::constant_expr_value(&rhs)?;
    if !c3.a().is_zero() && !c3.b().is_zero() {
        return None;
    }
    let c3_sq = c3.checked_pow(2).ok()?.a().clone();
    let (pa, pb) = (
        UniPoly::from_expr(&a_expr, var).ok()??,
        UniPoly::from_expr(&b_expr, var).ok()??,
    );
    let max_d = if c3.is_zero() { 4 } else { 2 };
    if pa.degree().is_some_and(|d| d > max_d) || pb.degree().is_some_and(|d| d > max_d) {
        return None;
    }
    Some(TwoSqrtConst {
        c1,
        c2,
        a_expr,
        b_expr,
        pa,
        pb,
        c3,
        c3_sq,
    })
}

fn eval_two_sqrt_cmp(m: &TwoSqrtConst, va: &QuadSurd, vb: &QuadSurd) -> Option<Ordering> {
    let s1 = if va.is_zero() {
        Ordering::Equal
    } else {
        m.c1.cmp(&Rat::zero())
    };
    let s2 = if vb.is_zero() {
        Ordering::Equal
    } else {
        m.c2.cmp(&Rat::zero())
    };
    let t1 = QuadSurd::from_rat(&m.c1.checked_mul(&m.c1).ok()?)
        .checked_mul(va)
        .ok()?;
    let t2 = QuadSurd::from_rat(&m.c2.checked_mul(&m.c2).ok()?)
        .checked_mul(vb)
        .ok()?;
    let sl = if s1 == Ordering::Equal {
        s2
    } else if s2 == Ordering::Equal || s1 == s2 {
        s1
    } else {
        match t1.cmp_real(&t2).ok()? {
            Ordering::Equal => Ordering::Equal,
            Ordering::Greater => s1,
            Ordering::Less => s2,
        }
    };
    match (sl, m.c3.sign_real().ok()?) {
        (Ordering::Equal, Ordering::Equal) => Some(Ordering::Equal),
        (Ordering::Greater, Ordering::Less | Ordering::Equal)
        | (Ordering::Equal, Ordering::Less) => Some(Ordering::Greater),
        (Ordering::Less, Ordering::Greater | Ordering::Equal)
        | (Ordering::Equal, Ordering::Greater) => Some(Ordering::Less),
        _ => {
            let a_p = t1
                .checked_add(&t2)
                .ok()?
                .checked_sub(&QuadSurd::from_rat(&m.c3_sq))
                .ok()?;
            let two_c = Rat::from_i64(2)
                .checked_mul(&m.c1)
                .ok()?
                .checked_mul(&m.c2)
                .ok()?;
            let sq = rad_sign(a_p, &two_c, &va.checked_mul(vb).ok()?)?;
            Some(if sl == Ordering::Less {
                sq.reverse()
            } else {
                sq
            })
        }
    }
}

fn two_sqrt_conseq(m: &TwoSqrtConst) -> Option<Option<UniPoly>> {
    let (c1s, c2s) = (m.c1.checked_mul(&m.c1).ok()?, m.c2.checked_mul(&m.c2).ok()?);
    let (sa, sb) = (
        m.pa.checked_scale(&c1s).ok()?,
        m.pb.checked_scale(&c2s).ok()?,
    );
    if m.c3.is_zero() {
        if m.c1.is_negative() == m.c2.is_negative() {
            return Some(None);
        }
        let diff = sa.checked_sub(&sb).ok()?;
        return (!diff.is_zero()).then_some(Some(diff));
    }
    let sum = sa
        .checked_add(&sb)
        .ok()?
        .checked_sub(&UniPoly::constant(m.c3_sq.clone()))
        .ok()?;
    let k4 = Rat::from_i64(4)
        .checked_mul(&c1s)
        .ok()?
        .checked_mul(&c2s)
        .ok()?;
    let ab = m.pa.checked_mul(&m.pb).ok()?.checked_scale(&k4).ok()?;
    let conseq = sum.checked_mul(&sum).ok()?.checked_sub(&ab).ok()?;
    (!conseq.is_zero()).then_some(Some(conseq))
}

fn two_sqrt_const_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<(Vec<Expr>, Vec<Interval>)> {
    let m = parse_two_sqrt_const(left, right, var)?;
    let conseq_opt = two_sqrt_conseq(&m)?;
    let mut crit = certified_roots(&m.pa, hints)?;
    crit.extend(certified_roots(&m.pb, hints)?);
    if let Some(ref c) = conseq_opt {
        crit.extend(certified_roots(c, hints)?);
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let check = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb) = (m.pa.eval_surd(pt).ok()?, m.pb.eval_surd(pt).ok()?);
        if va.sign_real().ok()? == Ordering::Less || vb.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        Some(holds_op(op, eval_two_sqrt_cmp(&m, &va, &vb)?))
    };
    Some((
        vec![m.a_expr.clone(), m.b_expr.clone()],
        build_ivs(&critical, &samples, check)?,
    ))
}
