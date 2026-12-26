//! Independent TCB verification for radical-pair (`root_n(A) op root_n(B)`),
//! signed three-sqrt (`sqrt(A)+sqrt(B)-sqrt(C) op 0`), two-sqrt constant,
//! factorable sqrt-product, and single-sqrt plus absolute-value inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_rad_val_verify::{RadVal, claimed_surd_hints, sign_rad};
use super::ineq_varbase_verify::{assemble_intervals, intervals_match};
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, exact_eval, sturm};

#[path = "ineq_rad_pair_verify_ext.rs"]
mod ext;

pub(super) fn nth_root_argument(expr: &Expr) -> Option<(u32, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, &args[0])),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = exact_eval::as_int(&args[0])?
                .to_i64()
                .filter(|n| (2..=8).contains(n))?;
            Some((n as u32, &args[1]))
        }
        Expr::Pow(base, exp) => {
            let Expr::Rat(q) = exp.as_ref() else {
                return None;
            };
            let n = q.denom().to_i64().filter(|n| (2..=8).contains(n))?;
            q.numer().is_one().then_some((n as u32, base.as_ref()))
        }
        _ => None,
    }
}

pub(super) fn build_ivs<F: Fn(&QuadSurd) -> Option<bool>>(
    critical: &[QuadSurd],
    samples: &[QuadSurd],
    check: F,
) -> Option<Vec<Interval>> {
    let cell_ok = samples.iter().map(&check).collect::<Option<Vec<_>>>()?;
    let root_ok = critical.iter().map(&check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(critical, &cell_ok, &root_ok)
}

fn hint_min_poly(h: &QuadSurd) -> Option<UniPoly> {
    if h.b().is_zero() {
        return UniPoly::from_coeffs(vec![h.a().neg_val(), Rat::one()]).ok();
    }
    let a2 = h.a().checked_mul(h.a()).ok()?;
    let b2d = h
        .b()
        .checked_mul(h.b())
        .ok()?
        .checked_mul(&Rat::from_int(h.d().clone()))
        .ok()?;
    let c0 = a2.checked_sub(&b2d).ok()?;
    let c1 = h.a().checked_mul(&Rat::from_i64(-2)).ok()?;
    UniPoly::from_coeffs(vec![c0, c1, Rat::one()]).ok()
}

pub(super) fn certified_roots(poly: &UniPoly, hints: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let count = sturm::real_root_count(poly).ok()?;
    if count == 0 {
        return Some(Vec::new());
    }
    if let Some(rs) = roots_of(poly)
        && rs.len() == count
    {
        return Some(rs);
    }
    let (mut rem, mut found) = (poly.clone(), Vec::new());
    for h in hints {
        if !rem.eval_surd(h).is_ok_and(|v| v.is_zero()) {
            continue;
        }
        found.push(h.clone());
        if !h.b().is_zero()
            && let Ok(conj) = QuadSurd::new(h.a().clone(), h.b().neg_val(), h.d().clone())
        {
            found.push(conj);
        }
        if let Some(mp) = hint_min_poly(h) {
            while rem.degree() >= mp.degree() {
                let Ok((q, r)) = rem.checked_div_rem(&mp) else {
                    break;
                };
                if !r.is_zero() {
                    break;
                }
                rem = q;
            }
        }
    }
    if let Some(rs) = roots_of(&rem) {
        found.extend(rs);
    }
    let unique = sorted_critical(found)?;
    (unique.len() == count).then_some(unique)
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

pub(super) fn holds_op(op: RelOp, s: Ordering) -> bool {
    match op {
        RelOp::Lt => s == Ordering::Less,
        RelOp::Le => s != Ordering::Greater,
        RelOp::Gt => s == Ordering::Greater,
        RelOp::Ge => s != Ordering::Less,
        RelOp::Neq => s != Ordering::Equal,
        RelOp::Eq => s == Ordering::Equal,
    }
}

pub(super) fn has_nonneg_guard(ctx: &VerificationContext<'_>, rad: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| {
        matches!(
            c,
            Constraint::NonNegative(g) | Constraint::Positive(g)
                if g == rad || eval::eval_diff_is_zero(g, rad)
        )
    })
}

/// Independently verifies radical-pair, two-sqrt constant, factorable sqrt-product,
/// and single-sqrt plus abs inequalities.
pub(super) fn check_rad_pair_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let hints = claimed_surd_hints(claimed);
    let expected = expected_intervals(ctx, var, &hints)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies emptiness for the same radical-pair / sqrt-of-abs classes.
pub(super) fn check_rad_pair_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    expected_intervals_no_ctx(problem, var).is_some_and(|ivs| ivs.is_empty())
}

fn expected_intervals(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<Interval>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some((even, al, ar, ivs)) = same_root_pair_intervals(op, left, right, var) {
        return (!even || (has_nonneg_guard(ctx, &al) && has_nonneg_guard(ctx, &ar)))
            .then_some(ivs);
    }
    if let Some((a, b, c, ivs)) = three_sqrt_zero_intervals(op, left, right, var) {
        return (has_nonneg_guard(ctx, &a)
            && has_nonneg_guard(ctx, &b)
            && has_nonneg_guard(ctx, &c))
        .then_some(ivs);
    }
    if let Some((rad, ivs)) = sqrt_linear_abs_intervals(op, left, right, var, hints) {
        return has_nonneg_guard(ctx, &rad).then_some(ivs);
    }
    ext::expected_ext_intervals(ctx, op, left, right, var, hints)
}

fn expected_intervals_no_ctx(problem: &Expr, var: &SymbolId) -> Option<Vec<Interval>> {
    let (op, left, right) = rel_parts(problem)?;
    if op == RelOp::Eq {
        return None;
    }
    same_root_pair_intervals(op, left, right, var)
        .map(|t| t.3)
        .or_else(|| three_sqrt_zero_intervals(op, left, right, var).map(|t| t.3))
        .or_else(|| sqrt_linear_abs_intervals(op, left, right, var, &[]).map(|t| t.1))
        .or_else(|| ext::expected_ext_intervals_no_ctx(op, left, right, var))
}

fn same_root_pair_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(bool, Expr, Expr, Vec<Interval>)> {
    let ((dl, al), (dr, ar)) = (nth_root_argument(left)?, nth_root_argument(right)?);
    if dl != dr || (dl != 2 && dl.is_multiple_of(2)) {
        return None;
    }
    let (pa, pb) = (
        UniPoly::from_expr(al, var).ok()??,
        UniPoly::from_expr(ar, var).ok()??,
    );
    let diff = pa.checked_sub(&pb).ok()?;
    let mut crit = Vec::new();
    for p in [&pa, &pb, &diff] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
        }
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let even = dl.is_multiple_of(2);
    let check = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb) = (pa.eval_surd(pt).ok()?, pb.eval_surd(pt).ok()?);
        if even
            && (va.sign_real().ok()? == Ordering::Less || vb.sign_real().ok()? == Ordering::Less)
        {
            return Some(false);
        }
        Some(holds_op(op, va.checked_sub(&vb).ok()?.sign_real().ok()?))
    };
    let ivs = build_ivs(&critical, &samples, check)?;
    Some((even, al.clone(), ar.clone(), ivs))
}

fn signed_sqrt(term: &Expr) -> Option<(bool, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, args) = term
        && args.len() == 1
    {
        return Some((true, args[0].clone()));
    }
    if let Expr::Mul(xs) = term
        && xs.len() == 2
        && exact_eval::constant_rational(&xs[0]) == Some(Rat::from_i64(-1))
        && let Expr::Func(FuncKind::Sqrt, args) = &xs[1]
        && args.len() == 1
    {
        return Some((false, args[0].clone()));
    }
    None
}

fn parse_three_sqrt_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(Expr, Expr, Expr, RelOp)> {
    let (sum_side, eff_op) = if exact_eval::constant_rational(right).is_some_and(|r| r.is_zero()) {
        (left, op)
    } else if exact_eval::constant_rational(left).is_some_and(|r| r.is_zero()) {
        (right, flip_op(op))
    } else {
        return None;
    };
    let Expr::Add(terms) = sum_side else {
        return None;
    };
    if terms.len() != 3 {
        return None;
    }
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for t in terms {
        let (is_pos, arg) = signed_sqrt(t)?;
        if is_pos {
            pos.push(arg);
        } else {
            neg.push(arg);
        }
    }
    match (pos.len(), neg.len()) {
        (2, 1) => Some((
            neg.swap_remove(0),
            pos.swap_remove(0),
            pos.swap_remove(0),
            flip_op(eff_op),
        )),
        (1, 2) => Some((
            pos.swap_remove(0),
            neg.swap_remove(0),
            neg.swap_remove(0),
            eff_op,
        )),
        _ => None,
    }
}

fn three_sqrt_zero_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Expr, Expr, Vec<Interval>)> {
    let (a, b, c, op_a) = parse_three_sqrt_zero(op, left, right)?;
    let pa = UniPoly::from_expr(&a, var).ok()??;
    let pb = UniPoly::from_expr(&b, var).ok()??;
    let pc = UniPoly::from_expr(&c, var).ok()??;
    let diff = pa.checked_sub(&pb).ok()?.checked_sub(&pc).ok()?;
    let four_bc = pb
        .checked_mul(&pc)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let conseq = diff.checked_mul(&diff).ok()?.checked_sub(&four_bc).ok()?;
    let mut crit = Vec::new();
    for p in [&pa, &pb, &pc, &conseq] {
        crit.extend(certified_roots(p, &[])?);
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let check = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb, vc) = (
            pa.eval_surd(pt).ok()?,
            pb.eval_surd(pt).ok()?,
            pc.eval_surd(pt).ok()?,
        );
        if va.sign_real().ok()? == Ordering::Less
            || vb.sign_real().ok()? == Ordering::Less
            || vc.sign_real().ok()? == Ordering::Less
        {
            return Some(false);
        }
        let v = RadVal {
            a: va.checked_sub(&vb).ok()?.checked_sub(&vc).ok()?,
            b: QuadSurd::from_rat(&Rat::from_i64(-2)),
        };
        Some(sign_rad(&v, &vb.checked_mul(&vc).ok()?).is_some_and(|s| holds_op(op_a, s)))
    };
    Some((a, b, c, build_ivs(&critical, &samples, check)?))
}

fn parse_affine_abs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, UniPoly)> {
    let terms: &[Expr] = match expr {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut c = Rat::zero();
    let mut abs_part: Option<(Rat, UniPoly)> = None;
    for t in terms {
        if let Some(r) = exact_eval::constant_rational(t) {
            c = c.checked_add(&r).ok()?;
            continue;
        }
        let (coeff, inner) = scaled_abs(t)?;
        if abs_part.is_some() {
            return None;
        }
        let poly = UniPoly::from_expr(&inner, var).ok()??;
        if poly.degree() != Some(1) {
            return None;
        }
        abs_part = Some((coeff, poly));
    }
    let (d, poly) = abs_part?;
    (!d.is_zero()).then_some((c, d, poly))
}

pub(super) fn scaled_abs(expr: &Expr) -> Option<(Rat, Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && args.len() == 1
    {
        return Some((Rat::one(), args[0].clone()));
    }
    let Expr::Mul(xs) = expr else { return None };
    let mut coeff = Rat::one();
    let mut inner = None;
    for x in xs {
        if let Some(r) = exact_eval::constant_rational(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Abs, args) = x
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(args[0].clone());
        } else {
            return None;
        }
    }
    Some((coeff, inner?))
}

fn sqrt_linear_abs_critical(
    c: &Rat,
    d: &Rat,
    lin: &UniPoly,
    rhs: &UniPoly,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let rhs_sq = rhs.checked_mul(rhs).ok()?;
    let mut crit = certified_roots(lin, hints)?;
    if !rhs.is_zero() {
        crit.extend(certified_roots(rhs, hints)?);
    }
    let neg_const = rhs.degree() == Some(0) && rhs.coeff(0).is_negative();
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let ds = d.checked_mul(&sign).ok()?;
        let bz = lin
            .checked_scale(&ds)
            .ok()?
            .checked_add(&UniPoly::constant(c.clone()))
            .ok()?;
        crit.extend(certified_roots(&bz, hints)?);
        if !neg_const {
            let beq = bz.checked_sub(&rhs_sq).ok()?;
            if beq.is_zero() {
                return None;
            }
            crit.extend(certified_roots(&beq, hints)?);
        }
    }
    sorted_critical(crit)
}

fn sqrt_linear_abs_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<(Expr, Vec<Interval>)> {
    let (eff_op, rad, rhs_expr) = match (nth_root_argument(left), nth_root_argument(right)) {
        (Some((2, r)), None) => (op, r, right),
        (None, Some((2, r))) => (flip_op(op), r, left),
        _ => return None,
    };
    let (c, d, lin) = parse_affine_abs(rad, var)?;
    let rhs = if rhs_expr.free_symbols().is_empty() {
        UniPoly::constant(exact_eval::constant_rational(rhs_expr)?)
    } else {
        UniPoly::from_expr(rhs_expr, var).ok()??
    };
    if rhs.degree().is_some_and(|deg| deg > 2) {
        return None;
    }
    let critical = sqrt_linear_abs_critical(&c, &d, &lin, &rhs, hints)?;
    let samples = cell_samples(&critical)?;
    let check = |pt: &QuadSurd| -> Option<bool> {
        let lv = lin.eval_surd(pt).ok()?;
        let abs_l = if lv.sign_real().ok()? == Ordering::Less {
            QuadSurd::from_rat(&Rat::zero()).checked_sub(&lv).ok()?
        } else {
            lv
        };
        let u = QuadSurd::from_rat(&c)
            .checked_add(&QuadSurd::from_rat(&d).checked_mul(&abs_l).ok()?)
            .ok()?;
        if u.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        let rv = rhs.eval_surd(pt).ok()?;
        let cmp = if rv.sign_real().ok()? == Ordering::Less {
            Ordering::Greater
        } else {
            u.checked_sub(&rv.checked_pow(2).ok()?)
                .ok()?
                .sign_real()
                .ok()?
        };
        Some(holds_op(eff_op, cmp))
    };
    Some((rad.clone(), build_ivs(&critical, &samples, check)?))
}
