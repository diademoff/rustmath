//! Conjugate-surd base route and monotone no-solution check for `exp_eq_v43`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, Opts, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::exp_eq_v43_helpers::{
    ExpSlot, PrimeVec, PvPoly, affine_expr, align_exponent, base_primes, entries_to_unipoly,
    flatten_add_signed, flatten_mul, lcm_i64, solve_u_exact_rat,
};
use super::super::exp_subst_common::{eval_const_rat, rat_prime_vec, scale_vec, vec_to_const_rat};

pub(super) fn monotone_pv_empty(poly: &PvPoly) -> bool {
    let Some(ts): Option<Vec<(Rat, Rat)>> = (poly.len() == 3)
        .then(|| {
            poly.iter()
                .map(|(k, c)| Some((vec_to_const_rat(k)?, c.clone())))
                .collect()
        })
        .flatten()
    else {
        return false;
    };
    (0..3).any(|i| {
        let ((b0, c0), rest) = (
            &ts[i],
            ts.iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x)
                .collect::<Vec<_>>(),
        );
        let [(b1, c1), (b2, c2)] = rest.as_slice() else {
            return false;
        };
        let (Ok(k1), Ok(k2), Ok(r1), Ok(r2)) = (
            c1.neg_val().checked_div(c0),
            c2.neg_val().checked_div(c0),
            b1.checked_div(b0),
            b2.checked_div(b0),
        ) else {
            return false;
        };
        ((r1 >= Rat::one() && r2 <= Rat::one()) || (r1 <= Rat::one() && r2 >= Rat::one()))
            && (-6..=6i32).any(|d| {
                r1.checked_pow(d)
                    .ok()
                    .and_then(|p| k1.checked_mul(&p).ok())
                    .is_some_and(|v| v >= Rat::one())
                    && r2
                        .checked_pow(d)
                        .ok()
                        .and_then(|p| k2.checked_mul(&p).ok())
                        .is_some_and(|v| v >= Rat::one())
            })
    })
}

pub(super) fn extract_scaled_pow<'a>(
    term: &'a Expr,
    scale: Rat,
    var: &SymbolId,
) -> Option<(Rat, Option<(&'a Expr, &'a Expr)>)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coeff, mut pow) = (scale, None);
    for f in fs {
        if let Some(r) = eval_const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return None;
        }
    }
    Some((coeff, pow))
}

fn min_surd_alpha(parsed: &[(Rat, QuadSurd, PrimeVec, Rat)], one: &QuadSurd) -> Option<QuadSurd> {
    parsed.iter().filter(|(_, us, _, _)| *us != *one).try_fold(
        None::<QuadSurd>,
        |best, (_, us, _, _)| {
            let cand = if us.cmp_real(one).ok()? == Ordering::Greater {
                us.clone()
            } else {
                one.checked_div(us).ok()?
            };
            Some(
                if best
                    .as_ref()
                    .is_none_or(|b| cand.cmp_real(b).ok() == Some(Ordering::Less))
                {
                    Some(cand)
                } else {
                    best
                },
            )
        },
    )?
}

pub(super) fn try_surd_base(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    opts: &Opts,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let mut raw = Vec::new();
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    let (mut shared, mut parsed, one) = (None, Vec::new(), QuadSurd::from_rat(&Rat::one()));
    for (s, t) in raw {
        parsed.push(parse_surd_term(&t, s, var, &mut shared, guards, &one)?);
    }
    let slot = shared?;
    let alpha = min_surd_alpha(&parsed, &one)?;
    let (ref_k, mut exps, mut lcm) = (&parsed.first()?.2, Vec::with_capacity(parsed.len()), 1i64);
    for (_, us, kp, ef) in &parsed {
        if kp != ref_k {
            return None;
        }
        let r = ef
            .checked_mul(&Rat::from_i64(if *us == one {
                0
            } else {
                surd_int_log(us, &alpha)?
            }))
            .ok()?;
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 6 {
            return None;
        }
        exps.push(r);
    }
    let entries: Vec<(i64, Rat)> = parsed
        .iter()
        .zip(exps)
        .map(|((c, _, _, _), r)| {
            Some((
                r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?,
                c.clone(),
            ))
        })
        .collect::<Option<_>>()?;
    let out = eval_surd_roots(&slot, &alpha, lcm, &entries, var, opts)?;
    Some((out, vec![Expr::int(2), alpha.to_expr()]))
}

fn eval_surd_roots(
    slot: &ExpSlot,
    alpha: &QuadSurd,
    lcm: i64,
    entries: &[(i64, Rat)],
    var: &SymbolId,
    opts: &Opts,
) -> Option<Vec<Expr>> {
    let step = Rat::new(Int::one(), Int::from_i64(lcm)).ok()?;
    let mut out = Vec::new();
    for t in super::super::ineq_roots::roots_of(&entries_to_unipoly(entries)?).ok()? {
        if t.sign_real().ok() != Some(Ordering::Greater) {
            continue;
        }
        if let Some(m) = surd_int_log(&t, alpha).map(Rat::from_i64).or_else(|| {
            Rat::new(
                Int::from_i64(surd_int_log(&t.checked_pow(2).ok()?, alpha)?),
                Int::from_i64(2),
            )
            .ok()
        }) {
            out.extend(solve_u_exact_rat(
                slot,
                &m.checked_div(&step).ok()?,
                var,
                opts,
            )?);
        } else if let ExpSlot::Poly(p) = slot
            && p.degree() == Some(1)
        {
            let scale = p.coeff(1).checked_mul(&step).ok()?.checked_recip().ok()?;
            out.push(affine_expr(
                &p.coeff(0).neg_val().checked_div(&p.coeff(1)).ok()?,
                &scale,
                Expr::log(t.to_expr(), alpha.to_expr()),
            ));
        } else {
            return None;
        }
    }
    Some(out)
}

fn parse_surd_term(
    term: &Expr,
    scale: Rat,
    var: &SymbolId,
    shared: &mut Option<ExpSlot>,
    guards: &mut Vec<Constraint>,
    one: &QuadSurd,
) -> Option<(Rat, QuadSurd, PrimeVec, Rat)> {
    let (coeff, pow) = extract_scaled_pow(term, scale, var)?;
    let Some((base, exp)) = pow else {
        return Some((coeff, one.clone(), BTreeMap::new(), Rat::zero()));
    };
    let (slope, shift) = align_exponent(exp, var, shared, guards)?;
    if !shift.is_zero() {
        return None;
    }
    if let Some(bp) = base_primes(base) {
        return Some((coeff, one.clone(), scale_vec(&bp, &slope)?, Rat::zero()));
    }
    let (s, bpow) = match base {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (
            QuadSurd::try_from_expr(&a[0]).ok()??,
            Rat::new(Int::one(), Int::from_i64(2)).ok()?,
        ),
        _ => (QuadSurd::try_from_expr(base).ok()??, Rat::one()),
    };
    if s.b().is_zero() || s.sign_real().ok() != Some(Ordering::Greater) {
        return None;
    }
    let norm = s
        .a()
        .checked_mul(s.a())
        .ok()?
        .checked_sub(
            &s.b()
                .checked_mul(s.b())
                .ok()?
                .checked_mul(&Rat::from_int(s.d().clone()))
                .ok()?,
        )
        .ok()?;
    let k = norm
        .is_positive()
        .then(|| norm.checked_exact_sqrt().ok().flatten())
        .flatten()?;
    let eff = slope.checked_mul(&bpow).ok()?;
    let kp = if k.is_one() {
        BTreeMap::new()
    } else {
        scale_vec(&rat_prime_vec(&k)?, &eff)?
    };
    Some((coeff, s.checked_div(&QuadSurd::from_rat(&k)).ok()?, kp, eff))
}

fn surd_int_log(val: &QuadSurd, alpha: &QuadSurd) -> Option<i64> {
    let (one, mut pw) = (
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::one()),
    );
    for m in 0..=8i64 {
        if *val == pw {
            return Some(m);
        }
        if m > 0 && val.checked_mul(&pw).ok().as_ref() == Some(&one) {
            return Some(-m);
        }
        pw = pw.checked_mul(alpha).ok()?;
    }
    None
}
