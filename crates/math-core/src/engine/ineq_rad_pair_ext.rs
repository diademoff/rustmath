//! Extended radical-pair inequality solvers:
//! 1. `c1*sqrt(A(x)) + c2*sqrt(B(x)) op c3` (rational or pure-surd `c3`).
//! 2. Factorable `c0*sqrt(A*B) + c1*sqrt(A) + c2*sqrt(B) + c3 op 0` (`c0*c3 == c1*c2`).
//! 3. `b*|k*sqrt(u(x)) + c| + m*sqrt(u(x)) + P(x) op 0` and `b*|L(x)| + m*sqrt(u(x)) + P(x) op 0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::ineq_extra::{holds, intervals_from_checks, roots_of, sorted_roots};
use super::super::ineq_steps::parse_radical_term;
use super::super::kernels::KernelOutcome;
use super::super::poly_extract::rat_expr;
use super::super::radical_eq_ext::flatten_mul;
use super::{collect_diff_terms, finalize_rad_pair, rad_sign};

#[path = "ineq_rad_pair_ext2.rs"]
mod ext2;

pub(super) fn solve_rad_pair_ext(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(out) = solve_two_sqrt_const(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = ext2::solve_factorable_prod(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    ext2::solve_two_branch_sqrt(current, problem, op, left, right, var)
}

fn scaled_var_sqrts(expr: &Expr, var: &SymbolId) -> Option<(Rat, Vec<Expr>)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut sqrts) = (Rat::one(), Vec::new());
    for f in factors {
        if let Some(r) = as_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Some((2, rad)) = parse_radical_term(f)
            && rad.free_symbols().contains(var)
        {
            sqrts.push(rad);
        } else {
            return None;
        }
    }
    (!coeff.is_zero() && !sqrts.is_empty()).then_some((coeff, sqrts))
}

fn push_poly_roots(polys: &[&UniPoly], out: &mut Vec<QuadSurd>) -> Option<()> {
    for p in polys {
        if !p.is_zero() {
            out.extend(roots_of(p).ok()?);
        }
    }
    Some(())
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
                Expr::mul(vec![rat_expr(&c), term])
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
    let c3 = QuadSurd::try_from_expr(&canon(&rhs).ok()?).ok()??;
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

fn solve_two_sqrt_const(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(m) = parse_two_sqrt_const(left, right, var) else {
        return Ok(None);
    };
    let Some(conseq_opt) = two_sqrt_conseq(&m) else {
        return Ok(None);
    };
    let mut crit = Vec::new();
    if push_poly_roots(&[&m.pa, &m.pb], &mut crit).is_none()
        || conseq_opt
            .as_ref()
            .is_some_and(|c| push_poly_roots(&[c], &mut crit).is_none())
    {
        return Ok(None);
    }
    let critical = sorted_roots(crit)?;
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let (va, vb) = (m.pa.eval_surd(pt)?, m.pb.eval_surd(pt)?);
        if va.sign_real()? == Ordering::Less || vb.sign_real()? == Ordering::Less {
            return Ok(false);
        }
        Ok(eval_two_sqrt_cmp(&m, &va, &vb).is_some_and(|s| holds(op, s)))
    };
    let guards = vec![
        Constraint::non_negative(m.a_expr.clone()),
        Constraint::non_negative(m.b_expr.clone()),
    ];
    let ivs = intervals_from_checks(&critical, check_pt, check_pt)?;
    finalize_rad_pair(current, problem, var, op, critical, ivs, guards)
}
