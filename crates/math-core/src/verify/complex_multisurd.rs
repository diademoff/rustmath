//! Independent TCB checker for multi-surd complex identities over `Q[sqrt(p_1), ...][i]`.
//!
//! Zero solver imports: evaluates both expressions independently in the exact
//! squarefree-radicand complex ring with principal branch `sqrt(-r) = i*sqrt(r)`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst};
use crate::num::{Int, Rat};

const MAX_DEPTH: usize = 64;
const MAX_TERMS: usize = 64;
const MAX_GALOIS_STEPS: usize = 6;
const MAX_POWER: i64 = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Rms(BTreeMap<i64, Rat>);

#[derive(Clone, Debug, PartialEq, Eq)]
struct Cms {
    re: Rms,
    im: Rms,
}

impl Rms {
    fn zero() -> Self {
        Self(BTreeMap::new())
    }

    fn from_rat(r: Rat) -> Self {
        let mut m = BTreeMap::new();
        if !r.is_zero() {
            m.insert(1, r);
        }
        Self(m)
    }

    fn single(d: i64, c: Rat) -> Self {
        let mut m = BTreeMap::new();
        if !c.is_zero() {
            m.insert(d, c);
        }
        Self(m)
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn as_rat(&self) -> Option<Rat> {
        if self.0.is_empty() {
            Some(Rat::zero())
        } else if self.0.len() == 1 {
            self.0.get(&1).cloned()
        } else {
            None
        }
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let mut out = self.0.clone();
        for (&d, c) in &other.0 {
            let next = match out.get(&d) {
                Some(prev) => prev.checked_add(c).ok()?,
                None => c.clone(),
            };
            if next.is_zero() {
                out.remove(&d);
            } else {
                out.insert(d, next);
            }
        }
        (out.len() <= MAX_TERMS).then_some(Self(out))
    }

    fn neg(&self) -> Self {
        Self(self.0.iter().map(|(&d, c)| (d, c.neg_val())).collect())
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg())
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        let mut out: BTreeMap<i64, Rat> = BTreeMap::new();
        for (&d1, c1) in &self.0 {
            for (&d2, c2) in &other.0 {
                let g = gcd_i64(d1, d2);
                let d_new = (d1 / g).checked_mul(d2 / g)?;
                let prod = c1
                    .checked_mul(c2)
                    .ok()?
                    .checked_mul(&Rat::from_i64(g))
                    .ok()?;
                let next = match out.get(&d_new) {
                    Some(prev) => prev.checked_add(&prod).ok()?,
                    None => prod,
                };
                if next.is_zero() {
                    out.remove(&d_new);
                } else {
                    out.insert(d_new, next);
                }
                if out.len() > MAX_TERMS {
                    return None;
                }
            }
        }
        Some(Self(out))
    }

    fn scale(&self, factor: &Rat) -> Option<Self> {
        if factor.is_zero() {
            return Some(Self::zero());
        }
        let mut out = BTreeMap::new();
        for (&d, c) in &self.0 {
            let v = c.checked_mul(factor).ok()?;
            if !v.is_zero() {
                out.insert(d, v);
            }
        }
        Some(Self(out))
    }

    fn inverse(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let mut num = Self::from_rat(Rat::one());
        let mut den = self.clone();
        for _ in 0..MAX_GALOIS_STEPS {
            if let Some(q) = den.as_rat() {
                if q.is_zero() {
                    return None;
                }
                let inv = Rat::one().checked_div(&q).ok()?;
                return num.scale(&inv);
            }
            let d = *den.0.keys().find(|&&k| k > 1)?;
            let p = smallest_prime(d)?;
            let mut even = BTreeMap::new();
            let mut odd = BTreeMap::new();
            for (&k, c) in &den.0 {
                if k % p == 0 {
                    odd.insert(k, c.clone());
                } else {
                    even.insert(k, c.clone());
                }
            }
            let conj = Self(even).sub(&Self(odd))?;
            num = num.mul(&conj)?;
            den = den.mul(&conj)?;
        }
        None
    }
}

impl Cms {
    fn real(re: Rms) -> Self {
        Self {
            re,
            im: Rms::zero(),
        }
    }

    fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    fn add(&self, other: &Self) -> Option<Self> {
        Some(Self {
            re: self.re.add(&other.re)?,
            im: self.im.add(&other.im)?,
        })
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        Some(Self {
            re: self.re.mul(&other.re)?.sub(&self.im.mul(&other.im)?)?,
            im: self.re.mul(&other.im)?.add(&self.im.mul(&other.re)?)?,
        })
    }

    fn inverse(&self) -> Option<Self> {
        let norm = self.re.mul(&self.re)?.add(&self.im.mul(&self.im)?)?;
        let inv = norm.inverse()?;
        Some(Self {
            re: self.re.mul(&inv)?,
            im: self.im.neg().mul(&inv)?,
        })
    }

    fn pow_int(&self, exp: i64) -> Option<Self> {
        if exp.unsigned_abs() > MAX_POWER as u64 {
            return None;
        }
        let mut res = Self::real(Rms::from_rat(Rat::one()));
        let mut base = self.clone();
        let mut p = exp.unsigned_abs();
        while p > 0 {
            if p & 1 == 1 {
                res = res.mul(&base)?;
            }
            p >>= 1;
            if p > 0 {
                base = base.mul(&base)?;
            }
        }
        if exp < 0 { res.inverse() } else { Some(res) }
    }
}

/// Independent check that two closed complex multi-surd expressions are equal.
pub(super) fn equivalent(left: &Expr, right: &Expr) -> bool {
    let (Some(a), Some(b)) = (eval(left, 0), eval(right, 0)) else {
        return false;
    };
    a == b
}

/// Independent check that a closed complex multi-surd expression is nonzero.
pub(super) fn is_provably_nonzero(expr: &Expr) -> bool {
    eval(expr, 0).is_some_and(|v| !v.is_zero()) || extract_even_neg_root(expr).is_some()
}

fn eval(expr: &Expr, depth: usize) -> Option<Cms> {
    if depth > MAX_DEPTH || !expr.free_symbols().is_empty() {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some(Cms::real(Rms::from_rat(Rat::from_int(v.clone())))),
        Expr::Rat(v) => Some(Cms::real(Rms::from_rat(v.clone()))),
        Expr::Const(MathConst::I) => Some(Cms {
            re: Rms::zero(),
            im: Rms::from_rat(Rat::one()),
        }),
        Expr::Add(xs) => {
            let mut acc = Cms::real(Rms::zero());
            for x in xs {
                acc = acc.add(&eval(x, next)?)?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => eval_mul(xs, next),
        Expr::Pow(b, e) => {
            if let Some(p) = as_i64(e) {
                return eval(b, next)?.pow_int(p);
            }
            if matches!(e.as_ref(), Expr::Rat(v) if v.numer().is_one() && v.denom() == Int::from_i64(2))
            {
                return sqrt_cms(&eval(b, next)?);
            }
            None
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => sqrt_cms(&eval(&args[0], next)?),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && as_i64(&args[0]) == Some(2) => {
            sqrt_cms(&eval(&args[1], next)?)
        }
        Expr::Func(FuncKind::Conj, args) if args.len() == 1 => {
            let v = eval(&args[0], next)?;
            Some(Cms {
                re: v.re,
                im: v.im.neg(),
            })
        }
        Expr::Func(FuncKind::Re, args) if args.len() == 1 => {
            Some(Cms::real(eval(&args[0], next)?.re))
        }
        Expr::Func(FuncKind::Im, args) if args.len() == 1 => {
            Some(Cms::real(eval(&args[0], next)?.im))
        }
        _ => None,
    }
}

fn eval_mul(items: &[Expr], depth: usize) -> Option<Cms> {
    let mut num_even: Vec<(i64, Rat)> = Vec::new();
    let mut den_even: Vec<(i64, Rat)> = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if let Some((n, pos)) = extract_even_neg_root(item)
            && n > 2
        {
            num_even.push((n, pos));
        } else if let Expr::Pow(b, e) = item
            && as_i64(e) == Some(-1)
            && let Some((n, pos)) = extract_even_neg_root(b)
            && n > 2
        {
            den_even.push((n, pos));
        } else {
            rest.push(item);
        }
    }
    let mut acc = Cms::real(Rms::from_rat(Rat::one()));
    for item in rest {
        acc = acc.mul(&eval(item, depth)?)?;
    }
    if num_even.len() != den_even.len() {
        return None;
    }
    for (n, a) in num_even {
        let idx = den_even.iter().position(|(m, _)| *m == n)?;
        let (_, b) = den_even.remove(idx);
        let ratio = a.checked_div(&b).ok()?;
        let val = if n == 4 {
            let r1 = sqrt_pos_rat(&ratio)?;
            sqrt_pos_rat(&r1.as_rat()?)?
        } else {
            return None;
        };
        acc = acc.mul(&Cms::real(val))?;
    }
    Some(acc)
}

fn extract_even_neg_root(expr: &Expr) -> Option<(i64, Rat)> {
    let Expr::Func(FuncKind::Root, args) = expr else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let n = as_i64(&args[0])?;
    if n < 2 || n % 2 != 0 {
        return None;
    }
    let v = eval(&args[1], 0)?;
    if !v.im.is_zero() {
        return None;
    }
    let r = v.re.as_rat()?;
    r.is_negative().then(|| (n, r.neg_val()))
}

fn sqrt_cms(v: &Cms) -> Option<Cms> {
    if !v.im.is_zero() {
        return None;
    }
    let r = v.re.as_rat()?;
    if r.is_negative() {
        Some(Cms {
            re: Rms::zero(),
            im: sqrt_pos_rat(&r.neg_val())?,
        })
    } else {
        Some(Cms::real(sqrt_pos_rat(&r)?))
    }
}

fn sqrt_pos_rat(r: &Rat) -> Option<Rms> {
    if r.is_zero() {
        return Some(Rms::zero());
    }
    let p = r.numer().to_i64()?;
    let q = r.denom().to_i64()?;
    let prod = p.checked_mul(q)?;
    let (sq, sqfree) = split_squarefree(prod);
    let coeff = Rat::from_i64(sq).checked_div(&Rat::from_i64(q)).ok()?;
    Some(Rms::single(sqfree, coeff))
}

fn split_squarefree(mut n: i64) -> (i64, i64) {
    let mut sq = 1i64;
    let mut f = 2i64;
    while f.saturating_mul(f) <= n {
        while n % (f * f) == 0 {
            sq *= f;
            n /= f * f;
        }
        f += if f == 2 { 1 } else { 2 };
    }
    (sq, n)
}

fn smallest_prime(n: i64) -> Option<i64> {
    if n < 2 {
        return None;
    }
    if n % 2 == 0 {
        return Some(2);
    }
    let mut f = 3i64;
    while f.saturating_mul(f) <= n {
        if n % f == 0 {
            return Some(f);
        }
        f += 2;
    }
    Some(n)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

fn as_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        Expr::Rat(v) if v.is_integer() => v.numer().to_i64(),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1i64, |acc, x| acc.checked_mul(as_i64(x)?)),
        _ => None,
    }
}
