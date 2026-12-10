//! Special `pi/12` trig table, rational-`pi` folding, and symbolic angle-sum/phase shifts.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::num::{Int, Rat};

use super::poly_extract::rat_expr;

/// Applies symbolic phase-shift and 2-term angle-sum/difference identities.
pub(crate) fn symbolic_rewrite(expr: &Expr) -> Option<Expr> {
    phase_shift(expr).or_else(|| symbolic_angle_sum(expr))
}

pub(super) fn fold_pi(kind: FuncKind, r: &Rat) -> Option<(FuncKind, Rat, i8)> {
    let period = r.denom().checked_mul(&Int::from_u64(2)).ok()?;
    let rem = r.numer().checked_rem_euclid(&period).ok()?;
    let reduced = Rat::new(rem, r.denom()).ok()?;
    let one = Rat::one();
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let quarter = Rat::new(Int::from_i64(1), Int::from_i64(4)).ok()?;
    let (in_pi, s1) = if reduced >= one {
        (reduced.checked_sub(&one).ok()?, -1i8)
    } else {
        (reduced, 1i8)
    };
    let (quad, s2) = if in_pi <= half {
        (in_pi, 1i8)
    } else {
        (
            one.checked_sub(&in_pi).ok()?,
            if kind == FuncKind::Cos { -1 } else { 1 },
        )
    };
    let (fk, fa) = if quad > quarter {
        let co = if kind == FuncKind::Sin {
            FuncKind::Cos
        } else {
            FuncKind::Sin
        };
        (co, half.checked_sub(&quad).ok()?)
    } else {
        (kind, quad)
    };
    Some((fk, fa, s1 * s2))
}

pub(super) fn special_sin_cos_val(kind: FuncKind, r: &Rat) -> Option<Expr> {
    let (fk, angle, sign) = fold_pi(kind, r)?;
    let eq = |n, d| Rat::new(Int::from_i64(n), Int::from_i64(d)).ok().as_ref() == Some(&angle);
    let sine = fk == FuncKind::Sin;
    let raw = if angle.is_zero() {
        Expr::int(if sine { 0 } else { 1 })
    } else if eq(1, 12) {
        let s6 = Expr::func(FuncKind::Sqrt, vec![Expr::int(6)]);
        let s2 = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
        let numer = if sine {
            Expr::add(vec![s6, neg(s2)])
        } else {
            Expr::add(vec![s6, s2])
        };
        Expr::mul(vec![Expr::rat(1, 4), numer])
    } else if eq(1, 6) {
        if sine {
            Expr::rat(1, 2)
        } else {
            Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]),
            ])
        }
    } else if eq(1, 4) {
        Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
        ])
    } else {
        return None;
    };
    Some(if sign < 0 { neg(raw) } else { raw })
}

pub(super) fn special_tan_val(r: &Rat) -> Option<Expr> {
    let period = r.denom();
    let rem = r.numer().checked_rem_euclid(&period).ok()?;
    let reduced = Rat::new(rem, r.denom()).ok()?;
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let one = Rat::one();
    let (quad, sign) = if reduced < half {
        (reduced, 1i8)
    } else if reduced > half {
        (one.checked_sub(&reduced).ok()?, -1i8)
    } else {
        return None;
    };
    let eq = |n, d| Rat::new(Int::from_i64(n), Int::from_i64(d)).ok().as_ref() == Some(&quad);
    let s3 = Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]);
    let raw = if quad.is_zero() {
        Expr::int(0)
    } else if eq(1, 12) {
        Expr::add(vec![Expr::int(2), neg(s3)])
    } else if eq(1, 6) {
        Expr::mul(vec![Expr::rat(1, 3), s3])
    } else if eq(1, 4) {
        Expr::int(1)
    } else if eq(1, 3) {
        s3
    } else if eq(5, 12) {
        Expr::add(vec![Expr::int(2), s3])
    } else {
        return None;
    };
    Some(if sign < 0 { neg(raw) } else { raw })
}

fn phase_shift(expr: &Expr) -> Option<Expr> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) || args.len() != 1 {
        return None;
    }
    let Expr::Add(items) = &args[0] else {
        return None;
    };
    let pos_half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?;
    let half_pi_idx = items
        .iter()
        .position(|item| pi_rat(item).is_some_and(|r| r == pos_half || r == neg_half))?;
    let shift = pi_rat(&items[half_pi_idx])?;
    let mut rest: Vec<Expr> = items
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != half_pi_idx)
        .map(|(_, e)| e.clone())
        .collect();
    let u = match rest.len() {
        0 => return None,
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let plus_half = shift.is_positive();
    Some(match (kind, plus_half) {
        (FuncKind::Sin, true) => Expr::func(FuncKind::Cos, vec![u]),
        (FuncKind::Sin, false) => neg(Expr::func(FuncKind::Cos, vec![u])),
        (FuncKind::Cos, true) => neg(Expr::func(FuncKind::Sin, vec![u])),
        (FuncKind::Cos, false) => Expr::func(FuncKind::Sin, vec![u]),
        _ => return None,
    })
}

fn symbolic_angle_sum(expr: &Expr) -> Option<Expr> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [t1, t2] = items.as_slice() else {
        return None;
    };
    let (s1, k1a, a1, k1b, b1) = trig_prod_pair(t1)?;
    let (s2, k2a, a2, k2b, b2) = trig_prod_pair(t2)?;
    let same_args = (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2);
    if !same_args {
        return None;
    }
    let (a, b) = (a1, b1);
    let diff = Expr::add(vec![a.clone(), neg(b.clone())]);
    let sum = Expr::add(vec![a.clone(), b.clone()]);
    if k1a == k1b && k2a == k2b && k1a != k2a {
        let (scos, ssin) = if k1a == FuncKind::Cos {
            (s1, s2)
        } else {
            (s2, s1)
        };
        let target = if scos == ssin {
            Expr::func(FuncKind::Cos, vec![diff])
        } else {
            Expr::func(FuncKind::Cos, vec![sum])
        };
        return Some(if scos < 0 { neg(target) } else { target });
    }
    if k1a != k1b && k2a != k2b {
        let (sa1, cb1) = if k1a == FuncKind::Sin { (a, b) } else { (b, a) };
        let (sa2, cb2) = if k2a == FuncKind::Sin {
            (a2, b2)
        } else {
            (b2, a2)
        };
        if sa1 == cb2 && cb1 == sa2 {
            let target = if s1 == s2 {
                Expr::func(FuncKind::Sin, vec![Expr::add(vec![sa1, cb1])])
            } else {
                Expr::func(FuncKind::Sin, vec![Expr::add(vec![sa1, neg(cb1)])])
            };
            return Some(if s1 < 0 { neg(target) } else { target });
        }
    }
    None
}

fn trig_prod_pair(expr: &Expr) -> Option<(i8, FuncKind, Expr, FuncKind, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut sign = 1i8;
    let mut trigs = Vec::new();
    for item in items {
        if let Some(r) = const_rat(item) {
            if r == Rat::one() {
                continue;
            }
            if r == Rat::from_i64(-1) {
                sign = -sign;
                continue;
            }
            return None;
        }
        if let Expr::Func(kind, args) = item
            && matches!(kind, FuncKind::Sin | FuncKind::Cos)
            && args.len() == 1
        {
            trigs.push((*kind, args[0].clone()));
        } else {
            return None;
        }
    }
    if trigs.len() != 2 {
        return None;
    }
    let (k1, a1) = trigs.remove(0);
    let (k2, a2) = trigs.remove(0);
    Some((sign, k1, a1, k2, a2))
}

pub(super) fn pi_rat(expr: &Expr) -> Option<Rat> {
    if matches!(expr, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut seen_pi = false;
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) {
            if seen_pi {
                return None;
            }
            seen_pi = true;
        } else {
            coeff = coeff.checked_mul(&const_rat(item)?).ok()?;
        }
    }
    seen_pi.then_some(coeff)
}

pub(super) fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::constant(MathConst::Pi)])
    }
}

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |acc, item| {
            acc.checked_mul(&const_rat(item)?).ok()
        }),
        Expr::Pow(base, exp) => {
            let b = const_rat(base)?;
            let e = const_rat(exp)?;
            let n = i32::try_from(e.is_integer().then(|| e.numer().to_i64()).flatten()?).ok()?;
            if b.is_zero() && n <= 0 {
                return None;
            }
            b.checked_pow(n).ok()
        }
        _ => None,
    }
}

pub(super) fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}
