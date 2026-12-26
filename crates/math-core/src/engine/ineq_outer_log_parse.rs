//! Parsing and base-normalization helpers for single outer-logarithm inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::exp_subst_common::{
    add_scaled_vec, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::ineq_exp_subst_parse::flatten_signed;
use super::super::ineq_extra::flip_op;
use super::super::poly_extract::num_error;
use super::scaled_log;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;
type VarLog = (Rat, Expr, BaseKind, bool);

#[derive(Clone, PartialEq, Eq)]
pub(super) enum BaseKind {
    Prime(PrimeVec),
    Surd(QuadSurd),
    TwoRad(QuadSurd),
    Trans(MathConst),
}

pub(super) struct OuterLogPlan {
    pub(super) arg: Expr,
    pub(super) eff_op: RelOp,
    pub(super) target: QuadSurd,
    pub(super) has_const_logs: bool,
}

pub(super) fn parse_outer_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<OuterLogPlan>, Unsupported> {
    let mut raw = Vec::new();
    flatten_signed(left, &Rat::one(), &mut raw)?;
    flatten_signed(right, &Rat::from_i64(-1), &mut raw)?;
    let (mut const_sum, mut const_logs, mut var_log) = (Rat::zero(), Vec::new(), None);
    for (scale, term) in raw {
        let ok = if !term.free_symbols().contains(var) {
            absorb_const_term(&scale, &term, &mut const_sum, &mut const_logs)?
        } else {
            absorb_var_term(&scale, &term, var, &mut var_log)?
        };
        if !ok {
            return Ok(None);
        }
    }
    let Some((coeff, arg, base, inc)) = var_log else {
        return Ok(None);
    };
    if coeff.is_zero() {
        return Ok(None);
    }
    let rhs_exp = const_sum.neg_val().checked_div(&coeff).map_err(num_error)?;
    let Some(target) = eval_target(&base, &rhs_exp, &coeff, &const_logs)? else {
        return Ok(None);
    };
    let op1 = if coeff.is_negative() { flip_op(op) } else { op };
    Ok(Some(OuterLogPlan {
        arg,
        eff_op: if inc { op1 } else { flip_op(op1) },
        target,
        has_const_logs: !const_logs.is_empty(),
    }))
}

fn absorb_const_term(
    scale: &Rat,
    term: &Expr,
    const_sum: &mut Rat,
    const_logs: &mut Vec<(Rat, Expr, BaseKind)>,
) -> Result<bool, Unsupported> {
    if let Some(r) = eval_const_rat(term) {
        *const_sum = const_sum
            .checked_add(&scale.checked_mul(&r).map_err(num_error)?)
            .map_err(num_error)?;
        return Ok(true);
    }
    let Some((k, arg_c, base_c)) = scaled_log(term) else {
        return Ok(false);
    };
    let eff_k = scale.checked_mul(&k).map_err(num_error)?;
    if let (Some(ap), Some(bp)) = (base_primes(&arg_c), base_primes(&base_c))
        && let Some(v) = vec_ratio(&ap, &bp)
    {
        *const_sum = const_sum
            .checked_add(&eff_k.checked_mul(&v).map_err(num_error)?)
            .map_err(num_error)?;
        return Ok(true);
    }
    let Some((bk, _)) = parse_base(&base_c)? else {
        return Ok(false);
    };
    const_logs.push((eff_k, arg_c, bk));
    Ok(true)
}

fn absorb_var_term(
    scale: &Rat,
    term: &Expr,
    var: &SymbolId,
    var_log: &mut Option<VarLog>,
) -> Result<bool, Unsupported> {
    let Some((k, arg_v, base_v)) = scaled_log(term) else {
        return Ok(false);
    };
    if base_v.free_symbols().contains(var) {
        return Ok(false);
    }
    let Some((bk, inc)) = parse_base(&base_v)? else {
        return Ok(false);
    };
    let eff_k = scale.checked_mul(&k).map_err(num_error)?;
    match var_log {
        None => *var_log = Some((eff_k, arg_v, bk, inc)),
        Some((ec, ea, eb, _)) if *ea == arg_v => {
            let Some(ratio) = base_ratio(eb, &bk) else {
                return Ok(false);
            };
            *ec = ec
                .checked_add(&eff_k.checked_mul(&ratio).map_err(num_error)?)
                .map_err(num_error)?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn eval_target(
    base: &BaseKind,
    rhs_exp: &Rat,
    coeff: &Rat,
    const_logs: &[(Rat, Expr, BaseKind)],
) -> Result<Option<QuadSurd>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let init = match base {
        BaseKind::Prime(bp) => scale_vec(bp, rhs_exp).map(|v| (v, one)),
        BaseKind::Surd(s) => rat_to_i32(rhs_exp)
            .and_then(|k| surd_pow_int(s, k))
            .map(|p| (BTreeMap::new(), p)),
        BaseKind::TwoRad(sq) => rat_to_i32(rhs_exp)
            .filter(|k| k % 2 == 0)
            .and_then(|k| surd_pow_int(sq, k / 2))
            .map(|p| (BTreeMap::new(), p)),
        BaseKind::Trans(_) => rhs_exp.is_zero().then_some((BTreeMap::new(), one)),
    };
    let Some((mut pv_acc, mut surd_acc)) = init else {
        return Ok(None);
    };
    for (k_i, arg_i, bk_i) in const_logs {
        let Some(ratio) = base_ratio(base, bk_i) else {
            return Ok(None);
        };
        let exp = k_i
            .neg_val()
            .checked_div(coeff)
            .map_err(num_error)?
            .checked_mul(&ratio)
            .map_err(num_error)?;
        if let Some(vp) = base_primes(arg_i) {
            if add_scaled_vec(&mut pv_acc, &vp, &exp).is_none() {
                return Ok(None);
            }
        } else if let Some(s) = QuadSurd::try_from_expr(&canon(arg_i)?)?
            && s.sign_real()? == Ordering::Greater
            && let Some(p) = rat_to_i32(&exp).and_then(|ei| surd_pow_int(&s, ei))
            && let Ok(next) = surd_acc.checked_mul(&p)
        {
            surd_acc = next;
        } else {
            return Ok(None);
        }
    }
    let Some(pv_surd) = prime_vec_to_surd(&pv_acc) else {
        return Ok(None);
    };
    let Ok(total) = pv_surd.checked_mul(&surd_acc) else {
        return Ok(None);
    };
    Ok((total.sign_real()? == Ordering::Greater).then_some(total))
}

fn base_ratio(a: &BaseKind, b: &BaseKind) -> Option<Rat> {
    match (a, b) {
        (BaseKind::Prime(pa), BaseKind::Prime(pb)) => vec_ratio(pa, pb),
        (x, y) if x == y => Some(Rat::one()),
        _ => None,
    }
}

fn parse_base(expr: &Expr) -> Result<Option<(BaseKind, bool)>, Unsupported> {
    if let Expr::Const(c @ (MathConst::E | MathConst::Pi)) = expr {
        return Ok(Some((BaseKind::Trans(*c), true)));
    }
    if let Some(pv) = base_primes(expr) {
        let ord = (!pv.is_empty()).then(|| prime_vec_cmp_one(&pv)).flatten();
        return Ok(ord
            .filter(|&o| o != Ordering::Equal)
            .map(|o| (BaseKind::Prime(pv), o == Ordering::Greater)));
    }
    let (c, one) = (canon_expand(expr)?, QuadSurd::from_rat(&Rat::one()));
    let (kind, cmp) = if let Some(s) = QuadSurd::try_from_expr(&c)? {
        if s.sign_real()? != Ordering::Greater {
            return Ok(None);
        }
        (BaseKind::Surd(s.clone()), s.checked_sub(&one)?.sign_real()?)
    } else if let Some(sq) = parse_two_rad_sq(&c)? {
        (
            BaseKind::TwoRad(sq.clone()),
            sq.checked_sub(&one)?.sign_real()?,
        )
    } else {
        return Ok(None);
    };
    Ok((cmp != Ordering::Equal).then_some((kind, cmp == Ordering::Greater)))
}

fn accumulate_two_rad_term(
    scale: Rat,
    term: &Expr,
    map: &mut BTreeMap<Int, Rat>,
) -> Result<bool, Unsupported> {
    let fs = match term {
        Expr::Mul(v) => v.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut coeff, mut rad) = (scale, Rat::one());
    for f in fs {
        if let Some(r) = eval_const_rat(f) {
            coeff = coeff.checked_mul(&r).map_err(num_error)?;
        } else if let Expr::Func(FuncKind::Sqrt, a) = f
            && a.len() == 1
            && let Some(d) = eval_const_rat(&a[0])
            && d.is_positive()
        {
            rad = rad.checked_mul(&d).map_err(num_error)?;
        } else {
            return Ok(false);
        }
    }
    let s = QuadSurd::from_sqrt_rat(&rad)?;
    let eff = coeff
        .checked_mul(if s.b().is_zero() { s.a() } else { s.b() })
        .map_err(num_error)?;
    let key = if s.b().is_zero() {
        Int::one()
    } else {
        s.d().clone()
    };
    let e = map.entry(key).or_insert_with(Rat::zero);
    *e = e.checked_add(&eff).map_err(num_error)?;
    Ok(true)
}

fn parse_two_rad_sq(expr: &Expr) -> Result<Option<QuadSurd>, Unsupported> {
    let mut raw = Vec::new();
    flatten_signed(expr, &Rat::one(), &mut raw)?;
    let mut map: BTreeMap<Int, Rat> = BTreeMap::new();
    for (scale, term) in raw {
        if !accumulate_two_rad_term(scale, &term, &mut map)? {
            return Ok(None);
        }
    }
    map.retain(|_, v| !v.is_zero());
    let items: Vec<(Int, Rat)> = map.into_iter().collect();
    let [(d1, c1), (d2, c2)] = items.as_slice() else {
        return Ok(None);
    };
    if d1.is_one() || d2.is_one() {
        return Ok(None);
    }
    let s1 = c1
        .checked_mul(c1)
        .map_err(num_error)?
        .checked_mul(&Rat::from_int(d1.clone()))
        .map_err(num_error)?;
    let s2 = c2
        .checked_mul(c2)
        .map_err(num_error)?
        .checked_mul(&Rat::from_int(d2.clone()))
        .map_err(num_error)?;
    let pos = (c1.is_positive() && (c2.is_positive() || s1 > s2)) || (c2.is_positive() && s2 > s1);
    Ok(pos
        .then(|| {
            QuadSurd::new(
                s1.checked_add(&s2).ok()?,
                Rat::from_i64(2)
                    .checked_mul(c1)
                    .ok()?
                    .checked_mul(c2)
                    .ok()?,
                d1.checked_mul(d2).ok()?,
            )
            .ok()
        })
        .flatten())
}

fn base_primes(expr: &Expr) -> Option<PrimeVec> {
    if let Some(r) = eval_const_rat(expr) {
        return rat_prime_vec(&r);
    }
    match expr {
        Expr::Mul(xs) => {
            let mut acc = BTreeMap::new();
            for x in xs {
                add_scaled_vec(&mut acc, &base_primes(x)?, &Rat::one())?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => scale_vec(&base_primes(b)?, &eval_const_rat(e)?),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => scale_vec(
            &base_primes(&a[0])?,
            &Rat::new(Int::one(), Int::from_i64(2)).ok()?,
        ),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let n = rat_to_i32(&eval_const_rat(&a[0])?).filter(|&k| (2..=12).contains(&k))?;
            scale_vec(
                &base_primes(&a[1])?,
                &Rat::new(Int::one(), Int::from_i64(i64::from(n))).ok()?,
            )
        }
        _ => None,
    }
}

fn prime_vec_cmp_one(pv: &PrimeVec) -> Option<Ordering> {
    let mut lcm = 1i64;
    for r in pv.values() {
        let (mut a, mut b) = (lcm, r.denom().to_i64()?);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        lcm = (lcm / a).checked_mul(r.denom().to_i64()?)?;
    }
    let (mut num, mut den) = (Int::one(), Int::one());
    for (&p, r) in pv {
        let e = r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?;
        let pow = Int::from_i64(p)
            .checked_pow(u32::try_from(e.unsigned_abs()).ok().filter(|&m| m <= 64)?)
            .ok()?;
        if e > 0 {
            num = num.checked_mul(&pow).ok()?;
        } else if e < 0 {
            den = den.checked_mul(&pow).ok()?;
        }
    }
    Some(num.cmp(&den))
}

fn prime_vec_to_surd(pv: &PrimeVec) -> Option<QuadSurd> {
    if let Some(r) = vec_to_const_rat(pv) {
        return Some(QuadSurd::from_rat(&r));
    }
    let (mut rat_p, mut rad) = (Rat::one(), 1i64);
    for (&p, e) in pv {
        let den = e.denom().to_i64()?;
        if den != 1 && den != 2 {
            return None;
        }
        let fi = i32::try_from(e.numer().checked_div_euclid(&e.denom()).ok()?.to_i64()?)
            .ok()
            .filter(|k| (-10..=10).contains(k))?;
        if fi != 0 {
            rat_p = rat_p
                .checked_mul(&Rat::from_i64(p).checked_pow(fi).ok()?)
                .ok()?;
        }
        if den == 2 {
            rad = rad.checked_mul(p)?;
        }
    }
    if rad == 1 {
        Some(QuadSurd::from_rat(&rat_p))
    } else {
        QuadSurd::from_rat(&rat_p)
            .checked_mul(&QuadSurd::from_sqrt_rat(&Rat::from_i64(rad)).ok()?)
            .ok()
    }
}

pub(super) fn rat_to_i32(r: &Rat) -> Option<i32> {
    r.is_integer()
        .then(|| r.numer().to_i64())
        .flatten()
        .and_then(|n| i32::try_from(n).ok())
}

fn surd_pow_int(s: &QuadSurd, exp: i32) -> Option<QuadSurd> {
    let p = (-8..=8)
        .contains(&exp)
        .then(|| s.checked_pow(exp.unsigned_abs()).ok())??;
    if exp >= 0 {
        Some(p)
    } else {
        QuadSurd::from_rat(&Rat::one()).checked_div(&p).ok()
    }
}
