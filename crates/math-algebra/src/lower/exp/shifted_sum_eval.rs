//! Exact rational point evaluation for heterogeneous `LinCombo` pivot
//! discovery in `math-algebra`.
use super::super::logarithm::{Log, LogBase, LogRat};
use super::super::tower::{Quotient, Sum};
use super::super::{Budget, Form, Fraction, Item, Poly, Q, Result};
use super::Exp;
use super::alg::alg_constant_value;
use super::lin_combo::LinCombo;
use super::poly::{exact_log_int, rat_pow_checked};

const MAX_EVAL_POWER: u32 = 64;

fn eval_poly(p: &Poly, x: &Q, b: &mut Budget) -> Result<Q> {
    b.work(p.coefficients().len() as u64 + 1)?;
    let mut acc = Q::zero();
    for coeff in p.coefficients().iter().rev() {
        acc = acc.mul(x, b)?.add(coeff, b)?;
    }
    Ok(acc)
}

fn eval_fraction(f: &Fraction, x: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if f.nowhere() {
        return Ok(None);
    }
    let den = eval_poly(f.denominator(), x, b)?;
    if den.is_zero() {
        return Ok(None);
    }
    Ok(Some(eval_poly(f.numerator(), x, b)?.div(&den, b)?))
}

fn eval_form(form: Form, val: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if val.is_zero() {
        return Ok(Some(Q::zero()));
    }
    let sign = if val.sign().is_lt() {
        form.signs[0]
    } else {
        form.signs[1]
    };
    if sign == 0 {
        return Ok(None);
    }
    let mag = val.abs();
    let pow = if mag.is_one() {
        Q::one()
    } else {
        if form.a > MAX_EVAL_POWER {
            return Ok(None);
        }
        let Some(root) = mag.exact_root(u64::from(form.b), b)? else {
            return Ok(None);
        };
        let Some(p) = rat_pow_checked(&root, i64::from(form.a), b)? else {
            return Ok(None);
        };
        p
    };
    Ok(Some(if sign < 0 { pow.neg() } else { pow }))
}

fn eval_sum(sum: &Sum, gens: &[Q], x: &Q, b: &mut Budget) -> Result<Q> {
    let mut acc = Q::zero();
    for (&mask, poly) in &sum.0 {
        let mut term = eval_poly(poly, x, b)?;
        let mut bits = mask;
        while bits != 0 {
            let idx = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            term = term.mul(&gens[idx], b)?;
        }
        acc = acc.add(&term, b)?;
    }
    Ok(acc)
}

fn eval_quadratic(q: &Quotient, x: &Q, b: &mut Budget) -> Result<Option<Q>> {
    let mut gens = Vec::with_capacity(q.squares.len());
    for g in &q.squares {
        let sq = eval_sum(&g.square, &gens, x, b)?;
        let den = eval_sum(&g.denominator, &gens, x, b)?;
        if den.is_zero() || sq.sign().is_lt() {
            return Ok(None);
        }
        let Some(r) = sq.exact_sqrt(b)? else {
            return Ok(None);
        };
        gens.push(if den.sign().is_lt() { r.neg() } else { r });
    }
    let den = eval_sum(&q.den, &gens, x, b)?;
    if den.is_zero() {
        return Ok(None);
    }
    Ok(Some(eval_sum(&q.num, &gens, x, b)?.div(&den, b)?))
}

fn eval_same_base(
    sb: &super::super::same_base::SameBase,
    x: &Q,
    b: &mut Budget,
) -> Result<Option<Q>> {
    let Some(h) = eval_fraction(&sb.base, x, b)? else {
        return Ok(None);
    };
    if h.is_zero() {
        return Ok(sb.zero.clone());
    }
    let br = if h.sign().is_gt() {
        sb.pos.as_ref()
    } else {
        sb.neg.as_ref()
    };
    let Some(br) = br else {
        return Ok(None);
    };
    let Some(u) = h.abs().exact_root(u64::from(sb.index), b)? else {
        return Ok(None);
    };
    let den = eval_poly(&br.den, &u, b)?;
    if den.is_zero() {
        return Ok(None);
    }
    Ok(Some(eval_poly(&br.num, &u, b)?.div(&den, b)?))
}

fn eval_rat_base_pow(base: &Q, exp: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if !base.sign().is_gt() {
        return Ok(None);
    }
    if base.is_one() || exp.is_zero() {
        return Ok(Some(Q::one()));
    }
    let Some((p, q)) = exp.exponent() else {
        return Ok(None);
    };
    if q > 16 || p.unsigned_abs() > u64::from(MAX_EVAL_POWER) {
        return Ok(None);
    }
    let Some(root) = base.exact_root(u64::from(q), b)? else {
        return Ok(None);
    };
    rat_pow_checked(&root, p, b)
}

fn eval_exp(e: &Exp, x: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if e.invalid {
        return Ok(None);
    }
    let Some(se) = eval_item(&e.scale_exp, x, b)? else {
        return Ok(None);
    };
    let Some(s_pow) = eval_rat_base_pow(&e.scale_base, &se, b)? else {
        return Ok(None);
    };
    let Some(re) = eval_item(&e.ratio_exp, x, b)? else {
        return Ok(None);
    };
    let Some(r_pow) = eval_rat_base_pow(&e.ratio_base, &re, b)? else {
        return Ok(None);
    };
    let den = eval_poly(&e.den, &r_pow, b)?;
    if den.is_zero() {
        return Ok(None);
    }
    Ok(Some(
        s_pow.mul(&eval_poly(&e.num, &r_pow, b)?, b)?.div(&den, b)?,
    ))
}

fn exact_log_rat(arg: &Q, base: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if arg.is_one() {
        return Ok(Some(Q::zero()));
    }
    for q in 1..=4_i64 {
        let Some(ap) = rat_pow_checked(arg, q, b)? else {
            return Ok(None);
        };
        if let Some(p) = exact_log_int(&ap, base, b)? {
            return Ok(Some(Q::ratio(p, q)?));
        }
    }
    Ok(None)
}

fn eval_log_rat(lr: &LogRat, x: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if lr.invalid {
        return Ok(None);
    }
    let (Some(an), Some(ad)) = (eval_item(&lr.arg_num, x, b)?, eval_item(&lr.arg_den, x, b)?)
    else {
        return Ok(None);
    };
    if ad.is_zero() {
        return Ok(None);
    }
    let arg = an.div(&ad, b)?;
    if !arg.sign().is_gt() {
        return Ok(None);
    }
    let log_val = match &lr.base {
        LogBase::Natural | LogBase::Surd(_) => {
            if !arg.is_one() {
                return Ok(None);
            }
            Q::zero()
        }
        LogBase::Prim(r) => {
            let Some(v) = exact_log_rat(&arg, r, b)? else {
                return Ok(None);
            };
            v
        }
        LogBase::Alg(bi) => {
            let Some(bv) = eval_item(bi, x, b)? else {
                return Ok(None);
            };
            if !bv.sign().is_gt() || bv.is_one() {
                return Ok(None);
            }
            let Some(v) = exact_log_rat(&arg, &bv, b)? else {
                return Ok(None);
            };
            v
        }
    };
    let den = eval_poly(&lr.den, &log_val, b)?;
    if den.is_zero() {
        return Ok(None);
    }
    Ok(Some(eval_poly(&lr.num, &log_val, b)?.div(&den, b)?))
}

fn eval_item(item: &Item, x: &Q, b: &mut Budget) -> Result<Option<Q>> {
    b.work(1)?;
    match item {
        Item::Value(form, f) => {
            let Some(v) = eval_fraction(f, x, b)? else {
                return Ok(None);
            };
            eval_form(*form, &v, b)
        }
        Item::Quadratic(q) => eval_quadratic(q, x, b),
        Item::SameBase(sb) => eval_same_base(sb, x, b),
        Item::Exp(e) => eval_exp(e, x, b),
        Item::Log(l) => match l.as_ref() {
            Log::Rat(lr) => eval_log_rat(lr, x, b),
            Log::Prod(_) => Ok(None),
        },
        Item::VarExp(ve) => {
            let (Some(bv), Some(ev)) = (eval_item(&ve.base, x, b)?, eval_item(&ve.exp, x, b)?)
            else {
                return Ok(None);
            };
            eval_rat_base_pow(&bv, &ev, b)
        }
        Item::SurdExp(s) if !s.invalid => {
            let Some(ev) = eval_item(&s.exp, x, b)? else {
                return Ok(None);
            };
            if !ev.is_zero() {
                return Ok(None);
            }
            let one = Q::one();
            let den = eval_poly(&s.den, &one, b)?;
            if den.is_zero() {
                return Ok(None);
            }
            Ok(Some(eval_poly(&s.num, &one, b)?.div(&den, b)?))
        }
        _ => Ok(None),
    }
}

pub(super) fn eval_lc_shifts(lc: &LinCombo, x: &Q, b: &mut Budget) -> Result<Option<(Vec<Q>, Q)>> {
    let mut shifts = Vec::with_capacity(lc.terms.len());
    let mut residual = Q::zero();
    for term in &lc.terms {
        let Some(av) = eval_item(&term.alg, x, b)? else {
            return Ok(None);
        };
        let val = match &term.trans {
            None => av,
            Some(tr) => {
                let Some(tv) = eval_item(tr, x, b)? else {
                    return Ok(None);
                };
                let prod = av.mul(&tv, b)?;
                if !prod.is_zero() && alg_constant_value(&term.alg, b)?.is_none() {
                    return Ok(None);
                }
                prod
            }
        };
        residual = residual.add(&val, b)?;
        shifts.push(val);
    }
    Ok(Some((shifts, residual)))
}
