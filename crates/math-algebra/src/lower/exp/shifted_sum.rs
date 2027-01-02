//! Rational-pivot shift discovery and cut emission for heterogeneous `LinCombo`
//! sums in `math-algebra`.
//!
//! At a rational pivot `x_0` where every term `T_i` evaluates to an exact
//! rational `a_i`, emitting `x - x_0`, each nonzero level `a_i`, and the
//! shifted comparison cuts for `T_i - a_i` lets `math-cert` certify
//! `sum_i T_i(x) = sum_i a_i + sum_i (T_i(x) - a_i)` cell-by-cell.
use super::super::logarithm::{Log, LogBase, LogRat};
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Poly, Q, Result};
use super::alg::{alg_constant_value, const_alg, copy_alg, zero_alg};
use super::lin_combo::{LinCombo, LinTerm};
use super::shifted_sum_eval::eval_lc_shifts;
use super::{Exp, VarExp};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;
use std::collections::BTreeSet;

const MAX_PIVOTS: usize = 128;
const MAX_ZERO_PIVOTS: usize = 8;

fn push_small_poly_roots(p: &Poly, out: &mut BTreeSet<Q>, b: &mut Budget) -> Result<()> {
    match p.degree() {
        Some(1) => {
            let root = p.coefficient(0).neg().div(&p.coefficient(1), b)?;
            out.insert(root);
        }
        Some(2) => {
            let (c, lin, a) = (p.coefficient(0), p.coefficient(1), p.coefficient(2));
            let disc = lin
                .mul(&lin, b)?
                .sub(&Q::from(4).mul(&a, b)?.mul(&c, b)?, b)?;
            if !disc.sign().is_lt()
                && let Some(s) = disc.exact_sqrt(b)?
            {
                let two_a = Q::from(2).mul(&a, b)?;
                out.insert(lin.neg().sub(&s, b)?.div(&two_a, b)?);
                out.insert(lin.neg().add(&s, b)?.div(&two_a, b)?);
            }
        }
        _ => {}
    }
    Ok(())
}

fn push_fraction_levels(
    f: &Fraction,
    levels: &[Q],
    out: &mut BTreeSet<Q>,
    b: &mut Budget,
) -> Result<()> {
    for lv in levels {
        let poly = f.numerator().sub(&f.denominator().scale(lv, b)?, b)?;
        push_small_poly_roots(&poly, out, b)?;
    }
    Ok(())
}

fn collect_term_pivots(item: &Item, out: &mut BTreeSet<Q>, b: &mut Budget) -> Result<()> {
    let unit = [Q::zero(), Q::one(), Q::from(-1)];
    match item {
        Item::Value(_, f) => push_fraction_levels(f, &unit, out, b)?,
        Item::SameBase(sb) => push_fraction_levels(&sb.base, &unit, out, b)?,
        Item::Exp(e) => {
            if let Item::Value(Form::PLAIN, f) = e.scale_exp.as_ref() {
                let small = [Q::zero(), Q::one(), Q::from(-1), Q::from(2), Q::from(-2)];
                push_fraction_levels(f, &small, out, b)?;
            }
        }
        Item::VarExp(ve) => {
            if let Item::Value(Form::PLAIN, f) = ve.exp.as_ref() {
                push_fraction_levels(f, &unit, out, b)?;
            }
        }
        Item::Log(l) => {
            if let Log::Rat(lr) = l.as_ref()
                && let Item::Value(Form::PLAIN, an) = lr.arg_num.as_ref()
                && lr
                    .arg_den
                    .plain()
                    .ok()
                    .and_then(|f| f.as_scalar(b).ok().flatten())
                    .is_some_and(|c| c.is_one())
            {
                let mut targets = vec![Q::one()];
                if let LogBase::Prim(r) = &lr.base {
                    targets.push(r.clone());
                    targets.push(Q::one().div(r, b)?);
                }
                push_fraction_levels(an, &targets, out, b)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn candidate_pivots(lc: &LinCombo, cover: &Cover, b: &mut Budget) -> Result<(Vec<Q>, BTreeSet<Q>)> {
    let mut boundary = BTreeSet::new();
    for p in &cover.polys {
        push_small_poly_roots(p, &mut boundary, b)?;
    }
    let mut all = boundary.clone();
    for term in &lc.terms {
        collect_term_pivots(&term.alg, &mut all, b)?;
        if let Some(tr) = &term.trans {
            collect_term_pivots(tr, &mut all, b)?;
        }
    }
    for n in -12..=12_i64 {
        all.insert(Q::from(n));
    }
    for q in 2..=4_i64 {
        for p in -9..=9_i64 {
            if p != 0 && p.unsigned_abs().gcd(q as u64) == 1 {
                all.insert(Q::ratio(p, q)?);
            }
        }
    }
    Ok((all.into_iter().take(MAX_PIVOTS).collect(), boundary))
}

fn ignore_unsupported(res: Result<()>) -> Result<()> {
    match res {
        Ok(()) | Err(Error::Unsupported(_)) => Ok(()),
        Err(e) => Err(e),
    }
}

fn emit_atomic_shift_cuts(cover: &mut Cover, tr: &Item, target: &Q, b: &mut Budget) -> Result<()> {
    match tr {
        Item::Value(form, f) => {
            let rhs = Fraction::constant(target.clone());
            ignore_unsupported(cover.magnitudes((*form, f), (Form::PLAIN, &rhs), b))
        }
        Item::SameBase(_) => {
            let rhs = const_alg(target.clone());
            if let Some(sb) = cover.try_same_base(op::SUB, tr, &rhs, b)? {
                sb.cuts(cover, b)?;
            }
            Ok(())
        }
        Item::Exp(e) if e.is_monomial() && !e.den.is_zero() => {
            if e.scale_base.is_one() {
                return Ok(());
            }
            let c_e = e.num.coefficient(0).div(&e.den.coefficient(0), b)?;
            let diff = Exp {
                scale_base: Q::one(),
                scale_exp: Box::new(zero_alg()),
                ratio_base: e.scale_base.clone(),
                ratio_exp: Box::new(copy_alg(&e.scale_exp, b)?),
                num: Poly::from_coefficients(vec![target.neg(), c_e]),
                den: Poly::one(),
                guards: Vec::new(),
                invalid: e.invalid,
            };
            ignore_unsupported(diff.cuts(cover, b))
        }
        Item::SurdExp(s) => {
            let mut diff = s.duplicate(b)?;
            diff.num = diff.num.sub(&diff.den.scale(target, b)?, b)?;
            ignore_unsupported(diff.cuts(cover, b))
        }
        Item::Log(l) if matches!(l.as_ref(), Log::Rat(_)) => {
            let rhs = const_alg(target.clone());
            if let Some(diff) = LogRat::combine_item(cover, op::SUB, tr, &rhs, b)? {
                ignore_unsupported(diff.cuts(cover, b))?;
            }
            Ok(())
        }
        Item::VarExp(_) => {
            let rhs = const_alg(target.clone());
            let _ = VarExp::try_compare(cover, tr, &rhs, b)?;
            Ok(())
        }
        _ => Ok(()),
    }
}

fn emit_term_shift_cuts(
    cover: &mut Cover,
    term: &LinTerm,
    shift: &Q,
    b: &mut Budget,
) -> Result<()> {
    if shift.is_zero() {
        return Ok(());
    }
    cover.level(shift.clone(), b)?;
    let Some(tr) = &term.trans else {
        let rhs = const_alg(shift.clone());
        return ignore_unsupported(cover.compare(&term.alg, &rhs, b));
    };
    let Some(c) = alg_constant_value(&term.alg, b)? else {
        return Ok(());
    };
    if c.is_zero() {
        return Ok(());
    }
    let target = shift.div(&c, b)?;
    emit_atomic_shift_cuts(cover, tr, &target, b)
}

pub(super) fn emit_cuts(lc: &LinCombo, cover: &mut Cover, b: &mut Budget) -> Result<()> {
    if lc.terms.len() < 2 {
        return Ok(());
    }
    let (pivots, boundary) = candidate_pivots(lc, cover, b)?;
    let mut zero_pivots = Vec::new();
    let mut fallback_pivots = Vec::new();
    for x in pivots {
        let Some((shifts, residual)) = eval_lc_shifts(lc, &x, b)? else {
            continue;
        };
        if residual.is_zero() {
            if zero_pivots.len() < MAX_ZERO_PIVOTS {
                zero_pivots.push((x, shifts));
            }
        } else if boundary.contains(&x) && fallback_pivots.len() < 2 {
            fallback_pivots.push((x, shifts));
        }
    }
    let chosen = if !zero_pivots.is_empty() {
        zero_pivots
    } else {
        fallback_pivots
    };
    for (x, shifts) in chosen {
        cover.add(&Poly::from_coefficients(vec![x.neg(), Q::one()]), b)?;
        for (term, shift) in lc.terms.iter().zip(&shifts) {
            emit_term_shift_cuts(cover, term, shift, b)?;
        }
    }
    Ok(())
}
