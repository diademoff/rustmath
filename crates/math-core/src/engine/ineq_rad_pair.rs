//! Radical-pair (`root_n(A) op root_n(B)`), signed three-sqrt (`sqrt(A)+sqrt(B)-sqrt(C) op 0`),
//! two-sqrt constant (`c1*sqrt(A)+c2*sqrt(B) op c3`), factorable sqrt-product, and single-sqrt
//! plus absolute-value inequality solvers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_rad_val::{RadVal, sign_rad};
use super::ineq_steps::parse_radical_term;
use super::kernels::KernelOutcome;
use super::m2_sign_chart;

#[path = "ineq_rad_pair_ext.rs"]
mod ext;

/// Entry point for extended radical-pair and sqrt-of-abs inequalities.
pub(super) fn solve_rad_pair(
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
    if let Some(out) = solve_same_root_pair(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_three_sqrt_zero(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_sqrt_linear_abs(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    ext::solve_rad_pair_ext(current, problem, op, left, right, var)
}

pub(super) fn finalize_rad_pair(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    op: RelOp,
    critical: Vec<QuadSurd>,
    intervals: Vec<Interval>,
    guards: Vec<Constraint>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let chart_points = m2_sign_chart::points_of(critical.iter().cloned());
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    if op == RelOp::Neq {
        return Ok(result);
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

/// Solves `root_n(A(x)) op root_n(B(x))` for `n == 2` or odd `n in 3..=7`.
fn solve_same_root_pair(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (Some((dl, al)), Some((dr, ar))) = (parse_radical_term(left), parse_radical_term(right))
    else {
        return Ok(None);
    };
    if dl != dr || (dl != 2 && dl.is_multiple_of(2)) {
        return Ok(None);
    }
    let (Some(pa), Some(pb)) = (UniPoly::from_expr(&al, var)?, UniPoly::from_expr(&ar, var)?)
    else {
        return Ok(None);
    };
    let diff = pa.checked_sub(&pb)?;
    let mut crit = Vec::new();
    let mut chart_points = Vec::new();
    for p in [&pa, &pb, &diff] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
            chart_points.extend(m2_sign_chart::poly_points(p, false)?);
        }
    }
    let critical = sorted_roots(crit)?;
    let even = dl.is_multiple_of(2);
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let va = pa.eval_surd(pt)?;
        let vb = pb.eval_surd(pt)?;
        if even && (va.sign_real()? == Ordering::Less || vb.sign_real()? == Ordering::Less) {
            return Ok(false);
        }
        Ok(holds(op, va.checked_sub(&vb)?.sign_real()?))
    };
    let guards = if even {
        vec![Constraint::non_negative(al), Constraint::non_negative(ar)]
    } else {
        Vec::new()
    };
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

fn signed_sqrt(term: &Expr) -> Option<(bool, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, args) = term
        && args.len() == 1
    {
        return Some((true, args[0].clone()));
    }
    if let Expr::Mul(xs) = term
        && xs.len() == 2
        && as_rat(&xs[0]) == Some(Rat::from_i64(-1))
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
    let (sum_side, eff_op) = if as_rat(right).is_some_and(|r| r.is_zero()) {
        (left, op)
    } else if as_rat(left).is_some_and(|r| r.is_zero()) {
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

/// Solves `sqrt(A) + sqrt(B) - sqrt(C) op 0` (and opposite sign) by isolating the lone sqrt.
fn solve_three_sqrt_zero(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((a, b, c, op_a)) = parse_three_sqrt_zero(op, left, right) else {
        return Ok(None);
    };
    let (Some(pa), Some(pb), Some(pc)) = (
        UniPoly::from_expr(&a, var)?,
        UniPoly::from_expr(&b, var)?,
        UniPoly::from_expr(&c, var)?,
    ) else {
        return Ok(None);
    };
    let diff = pa.checked_sub(&pb)?.checked_sub(&pc)?;
    let conseq = diff
        .checked_mul(&diff)?
        .checked_sub(&pb.checked_mul(&pc)?.checked_scale(&Rat::from_i64(4))?)?;
    let mut crit = Vec::new();
    for p in [&pa, &pb, &pc, &conseq] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
        }
    }
    let critical = sorted_roots(crit)?;
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let (va, vb, vc) = (pa.eval_surd(pt)?, pb.eval_surd(pt)?, pc.eval_surd(pt)?);
        if va.sign_real()? == Ordering::Less
            || vb.sign_real()? == Ordering::Less
            || vc.sign_real()? == Ordering::Less
        {
            return Ok(false);
        }
        let v = RadVal {
            a: va.checked_sub(&vb)?.checked_sub(&vc)?,
            b: QuadSurd::from_rat(&Rat::from_i64(-2)),
        };
        Ok(sign_rad(&v, &vb.checked_mul(&vc)?).is_some_and(|s| holds(op_a, s)))
    };
    let guards = vec![
        Constraint::non_negative(a),
        Constraint::non_negative(b),
        Constraint::non_negative(c),
    ];
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    finalize_rad_pair(current, problem, var, op, critical, intervals, guards)
}

/// Parses `c + d * |p*x + q|` with rational `c, d, p, q` (`d != 0, p != 0`).
pub(crate) fn parse_affine_abs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, UniPoly)> {
    let terms: &[Expr] = match expr {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut c = Rat::zero();
    let mut abs_part: Option<(Rat, UniPoly)> = None;
    for t in terms {
        if let Some(r) = as_rat(t) {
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
        if let Some(r) = as_rat(x) {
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

/// Solves `sqrt(c + d * |p*x + q|) op P(x)` for rational `c, d, p, q` and `deg(P) <= 2`.
fn solve_sqrt_linear_abs(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (eff_op, rad, rhs_expr) = match (parse_radical_term(left), parse_radical_term(right)) {
        (Some((2, r)), None) => (op, r, right),
        (None, Some((2, r))) => (flip_op(op), r, left),
        _ => return Ok(None),
    };
    let Some((c, d, lin)) = parse_affine_abs(&rad, var) else {
        return Ok(None);
    };
    let norm_rhs = if rhs_expr.free_symbols().is_empty() {
        canon(rhs_expr)?
    } else {
        rhs_expr.clone()
    };
    let Some(rhs) = UniPoly::from_expr(&norm_rhs, var)? else {
        return Ok(None);
    };
    if rhs.degree().is_some_and(|deg| deg > 2) {
        return Ok(None);
    }
    let Some(critical) = sqrt_linear_abs_critical(&c, &d, &lin, &rhs)? else {
        return Ok(None);
    };
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let lval = lin.eval_surd(pt)?;
        let abs_l = if lval.sign_real()? == Ordering::Less {
            QuadSurd::from_rat(&Rat::zero()).checked_sub(&lval)?
        } else {
            lval
        };
        let u = QuadSurd::from_rat(&c).checked_add(&QuadSurd::from_rat(&d).checked_mul(&abs_l)?)?;
        if u.sign_real()? == Ordering::Less {
            return Ok(false);
        }
        let rv = rhs.eval_surd(pt)?;
        let cmp = if rv.sign_real()? == Ordering::Less {
            Ordering::Greater
        } else {
            u.checked_sub(&rv.checked_pow(2)?)?.sign_real()?
        };
        Ok(holds(eff_op, cmp))
    };
    let guards = vec![Constraint::non_negative(rad)];
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    finalize_rad_pair(current, problem, var, op, critical, intervals, guards)
}

fn sqrt_linear_abs_critical(
    c: &Rat,
    d: &Rat,
    lin: &UniPoly,
    rhs: &UniPoly,
) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    let rhs_sq = rhs.checked_mul(rhs)?;
    let mut crit = roots_of(lin)?;
    if !rhs.is_zero() {
        crit.extend(roots_of(rhs)?);
    }
    let neg_const = rhs.degree() == Some(0) && rhs.coeff(0).is_negative();
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let d_signed = d
            .checked_mul(&sign)
            .map_err(super::poly_extract::num_error)?;
        let branch_zero = lin
            .checked_scale(&d_signed)?
            .checked_add(&UniPoly::constant(c.clone()))?;
        if !branch_zero.is_zero() {
            crit.extend(roots_of(&branch_zero)?);
        }
        if !neg_const {
            let branch_eq = branch_zero.checked_sub(&rhs_sq)?;
            if branch_eq.is_zero() {
                return Ok(None);
            }
            let Ok(rs) = roots_of(&branch_eq) else {
                return Ok(None);
            };
            crit.extend(rs);
        }
    }
    Ok(Some(sorted_roots(crit)?))
}

pub(super) fn flatten_signed(
    e: &Expr,
    sc: &Rat,
    depth: usize,
    out: &mut Vec<(Rat, Expr)>,
) -> Option<()> {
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
            if let Some(r) = as_rat(x) {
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

pub(super) fn collect_diff_terms(left: &Expr, right: &Expr) -> Option<Vec<(Rat, Expr)>> {
    let mut out = Vec::new();
    flatten_signed(left, &Rat::one(), 0, &mut out)?;
    flatten_signed(right, &Rat::from_i64(-1), 0, &mut out)?;
    Some(out)
}

pub(super) fn rad_sign(a: QuadSurd, b: &Rat, g: &QuadSurd) -> Option<Ordering> {
    sign_rad(
        &RadVal {
            a,
            b: QuadSurd::from_rat(b),
        },
        g,
    )
}

pub(super) fn mul_ord(a: Ordering, b: Ordering) -> Ordering {
    match (a, b) {
        (Ordering::Equal, _) | (_, Ordering::Equal) => Ordering::Equal,
        (x, y) if x == y => Ordering::Greater,
        _ => Ordering::Less,
    }
}
