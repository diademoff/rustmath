//! Independent TCB projective `(sin(k*x), cos(k*x))` angle parsing and rational
//! polynomial arithmetic for verifying homogeneous trigonometric equations.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub(super) struct Poles {
    pub(super) cos: bool,
    pub(super) sin: bool,
    pub(super) pm1: bool,
    pub(super) extra: Vec<UniPoly>,
}

#[derive(Clone)]
pub(super) struct RatSC {
    pub(super) num: MultiPoly,
    pub(super) den: MultiPoly,
}

fn min_var_deg(p: &MultiPoly, name: &str) -> u32 {
    let sym = SymbolId::new(name);
    p.terms()
        .keys()
        .map(|m| *m.get(&sym).unwrap_or(&0))
        .min()
        .unwrap_or(0)
}

fn div_monomial(p: &MultiPoly, ks: u32, kc: u32) -> Option<MultiPoly> {
    if ks == 0 && kc == 0 {
        return Some(p.clone());
    }
    let (s, c) = (SymbolId::new("s"), SymbolId::new("c"));
    let mut terms = BTreeMap::new();
    for (mon, coeff) in p.terms() {
        let mut m = mon.clone();
        if ks > 0 {
            let d = m.get(&s).copied().unwrap_or(0).checked_sub(ks)?;
            if d == 0 {
                m.remove(&s);
            } else {
                m.insert(s.clone(), d);
            }
        }
        if kc > 0 {
            let d = m.get(&c).copied().unwrap_or(0).checked_sub(kc)?;
            if d == 0 {
                m.remove(&c);
            } else {
                m.insert(c.clone(), d);
            }
        }
        terms.insert(m, coeff.clone());
    }
    MultiPoly::from_terms(terms).ok()
}

impl RatSC {
    pub(super) fn from_poly(num: MultiPoly) -> Self {
        Self {
            num,
            den: MultiPoly::one(),
        }
    }

    fn reduce(mut self) -> Option<Self> {
        if self.num.is_zero() {
            return Some(Self::from_poly(MultiPoly::zero()));
        }
        self.num = fold_unit_circle_deg2(self.num)?;
        self.den = fold_unit_circle_deg2(self.den)?;
        let ks = min_var_deg(&self.num, "s").min(min_var_deg(&self.den, "s"));
        let kc = min_var_deg(&self.num, "c").min(min_var_deg(&self.den, "c"));
        Some(Self {
            num: div_monomial(&self.num, ks, kc)?,
            den: div_monomial(&self.den, ks, kc)?,
        })
    }

    pub(super) fn add(&self, other: &Self) -> Option<Self> {
        if self.den == other.den {
            return Self {
                num: self.num.checked_add(&other.num).ok()?,
                den: self.den.clone(),
            }
            .reduce();
        }
        if let Ok(Some(q)) = self.den.exact_div_by(&other.den) {
            return Self {
                num: self
                    .num
                    .checked_add(&other.num.checked_mul(&q).ok()?)
                    .ok()?,
                den: self.den.clone(),
            }
            .reduce();
        }
        if let Ok(Some(q)) = other.den.exact_div_by(&self.den) {
            return Self {
                num: self
                    .num
                    .checked_mul(&q)
                    .ok()?
                    .checked_add(&other.num)
                    .ok()?,
                den: other.den.clone(),
            }
            .reduce();
        }
        let a = self.num.checked_mul(&other.den).ok()?;
        let b = other.num.checked_mul(&self.den).ok()?;
        Self {
            num: a.checked_add(&b).ok()?,
            den: self.den.checked_mul(&other.den).ok()?,
        }
        .reduce()
    }

    pub(super) fn mul(&self, other: &Self) -> Option<Self> {
        Self {
            num: self.num.checked_mul(&other.num).ok()?,
            den: self.den.checked_mul(&other.den).ok()?,
        }
        .reduce()
    }
}

fn fold_unit_circle_deg2(p: MultiPoly) -> Option<MultiPoly> {
    let max_d = p
        .terms()
        .keys()
        .map(|m| m.values().sum::<u32>())
        .max()
        .unwrap_or(0);
    if max_d != 2 || !p.terms().contains_key(&BTreeMap::new()) {
        return Some(p);
    }
    if p.terms().keys().any(|m| m.values().sum::<u32>() % 2 != 0) {
        return Some(p);
    }
    let s2_c2 = s_poly()
        .checked_mul(&s_poly())
        .ok()?
        .checked_add(&c_poly().checked_mul(&c_poly()).ok()?)
        .ok()?;
    let mut out = MultiPoly::zero();
    for (m, v) in p.terms() {
        let term = if m.is_empty() {
            s2_c2.checked_scale(v).ok()?
        } else {
            MultiPoly::from_terms(BTreeMap::from([(m.clone(), v.clone())])).ok()?
        };
        out = out.checked_add(&term).ok()?;
    }
    Some(out)
}

pub(super) fn s_poly() -> MultiPoly {
    MultiPoly::var(SymbolId::new("s"))
}

pub(super) fn c_poly() -> MultiPoly {
    MultiPoly::var(SymbolId::new("c"))
}

pub(super) fn neg_poly(p: &MultiPoly) -> Option<MultiPoly> {
    p.checked_scale(&Rat::from_i64(-1)).ok()
}

pub(super) fn rat_of(e: &Expr) -> Option<Rat> {
    super::exact_eval::constant_rational(e)
}

fn collect_angle_terms<'a>(e: &'a Expr, scale: &Rat, out: &mut Vec<(Rat, &'a Expr)>) -> Option<()> {
    match e {
        Expr::Add(v) => {
            for item in v {
                collect_angle_terms(item, scale, out)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let mut add = None;
            let mut rat = scale.clone();
            let mut other = 0usize;
            for item in items {
                if matches!(item, Expr::Add(_)) && add.is_none() {
                    add = Some(item);
                } else if let Some(r) = rat_of(item) {
                    rat = rat.checked_mul(&r).ok()?;
                } else {
                    other += 1;
                }
            }
            if let Some(a) = add
                && other == 0
            {
                return collect_angle_terms(a, &rat, out);
            }
            out.push((scale.clone(), e));
            Some(())
        }
        _ => {
            out.push((scale.clone(), e));
            Some(())
        }
    }
}

fn flatten_mul_atom<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(items) = e {
        for item in items {
            flatten_mul_atom(item, out);
        }
    } else {
        out.push(e);
    }
}

fn split_atom(term: &Expr, x: &SymbolId) -> Option<(Rat, bool)> {
    let mut flat = Vec::new();
    flatten_mul_atom(term, &mut flat);
    let (mut coeff, mut kind) = (Rat::one(), None);
    for item in flat {
        match item {
            Expr::Symbol(s) if s == x => {
                if kind.replace(false).is_some() {
                    return None;
                }
            }
            Expr::Const(MathConst::Pi) => {
                if kind.replace(true).is_some() {
                    return None;
                }
            }
            _ => coeff = coeff.checked_mul(&rat_of(item)?).ok()?,
        }
    }
    Some((coeff, kind?))
}

pub(super) fn parse_quarter_angle(arg: &Expr, x: &SymbolId) -> Option<(Rat, i64)> {
    let (mut slope, mut pi_coeff, mut terms) = (Rat::zero(), Rat::zero(), Vec::new());
    collect_angle_terms(arg, &Rat::one(), &mut terms)?;
    for (scale, term) in terms {
        if let Some(r) = rat_of(term) {
            if r.is_zero() {
                continue;
            }
            return None;
        }
        let (c, is_pi) = split_atom(term, x)?;
        let sc = c.checked_mul(&scale).ok()?;
        if is_pi {
            pi_coeff = pi_coeff.checked_add(&sc).ok()?;
        } else {
            slope = slope.checked_add(&sc).ok()?;
        }
    }
    if slope.is_zero() {
        return None;
    }
    let quarters = pi_coeff.checked_mul(&Rat::from_i64(4)).ok()?;
    quarters
        .is_integer()
        .then(|| quarters.numer().to_i64())
        .flatten()
        .map(|q| (slope, q.rem_euclid(8)))
}

pub(super) fn parse_angle(arg: &Expr, x: &SymbolId) -> Option<(Rat, i64)> {
    let (slope, q) = parse_quarter_angle(arg, x)?;
    (q % 2 == 0).then_some((slope, (q / 2).rem_euclid(4)))
}

fn collect_slopes(e: &Expr, x: &SymbolId, out: &mut Vec<Rat>) -> Option<()> {
    match e {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) if args.len() == 1 => {
            let (slope, _) = parse_quarter_angle(&args[0], x)?;
            let pos = if slope.is_negative() {
                slope.neg_val()
            } else {
                slope
            };
            if !out.contains(&pos) {
                out.push(pos);
            }
            Some(())
        }
        Expr::Add(v) | Expr::Mul(v) | Expr::Func(_, v) => {
            for item in v {
                collect_slopes(item, x, out)?;
            }
            Some(())
        }
        Expr::Pow(b, k) | Expr::Rel(_, b, k) => {
            collect_slopes(b, x, out)?;
            collect_slopes(k, x, out)
        }
        _ => Some(()),
    }
}

pub(super) fn base_frequency(problem: &Expr, x: &SymbolId) -> Option<(Rat, bool)> {
    let mut slopes = Vec::new();
    collect_slopes(problem, x, &mut slopes)?;
    if slopes.is_empty() {
        return None;
    }
    let min = slopes.iter().min()?.clone();
    let mut max_ratio = 1_i64;
    for s in &slopes {
        let ratio = s.checked_div(&min).ok()?;
        let r = ratio
            .is_integer()
            .then(|| ratio.numer().to_i64())
            .flatten()?;
        if !(1..=6).contains(&r) {
            return None;
        }
        max_ratio = max_ratio.max(r);
    }
    Some((min, max_ratio <= 3))
}

fn sin_cos_mult(mult: i64) -> Option<(MultiPoly, MultiPoly)> {
    if !(1..=6).contains(&mult) {
        return None;
    }
    let (s, c) = (s_poly(), c_poly());
    let (mut sk, mut ck) = (s.clone(), c.clone());
    for _ in 1..mult {
        let next_s = sk
            .checked_mul(&c)
            .ok()?
            .checked_add(&ck.checked_mul(&s).ok()?)
            .ok()?;
        let next_c = ck
            .checked_mul(&c)
            .ok()?
            .checked_sub(&sk.checked_mul(&s).ok()?)
            .ok()?;
        sk = next_s;
        ck = next_c;
    }
    Some((sk, ck))
}

pub(super) fn sin_cos_for(mult: i64, q: i64) -> Option<(MultiPoly, MultiPoly)> {
    let (mut s_m, c_m) = sin_cos_mult(mult.abs())?;
    if mult < 0 {
        s_m = neg_poly(&s_m)?;
    }
    Some(match q.rem_euclid(4) {
        0 => (s_m, c_m),
        1 => (c_m, neg_poly(&s_m)?),
        2 => (neg_poly(&s_m)?, neg_poly(&c_m)?),
        3 => (neg_poly(&c_m)?, s_m),
        _ => return None,
    })
}

pub(super) fn formal_quarter_pi_square(
    kind: FuncKind,
    arg: &Expr,
    x: &SymbolId,
    freq: &Rat,
) -> Option<RatSC> {
    let (slope, q) = parse_quarter_angle(arg, x)?;
    if q % 2 == 0 {
        return None;
    }
    let ratio = slope
        .checked_mul(&Rat::from_i64(2))
        .ok()?
        .checked_div(freq)
        .ok()?;
    let mult2 = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()?;
    let (_, cos2) = sin_cos_for(mult2, q.rem_euclid(4))?;
    let signed = if kind == FuncKind::Sin {
        neg_poly(&cos2)?
    } else {
        cos2
    };
    let num = MultiPoly::one()
        .checked_add(&signed)
        .ok()?
        .checked_scale(&Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?)
        .ok()?;
    Some(RatSC::from_poly(num))
}

pub(super) fn homogenize_to_tan_poly(p: &MultiPoly, max_allowed: u32) -> Option<(UniPoly, bool)> {
    if p.is_zero() {
        return None;
    }
    let max_deg = p.terms().keys().map(|m| m.values().sum::<u32>()).max()?;
    if !(1..=max_allowed).contains(&max_deg) {
        return None;
    }
    let s2_c2 = s_poly()
        .checked_mul(&s_poly())
        .ok()?
        .checked_add(&c_poly().checked_mul(&c_poly()).ok()?)
        .ok()?;
    let mut hom = MultiPoly::zero();
    for (mon, coeff) in p.terms() {
        let d: u32 = mon.values().sum();
        if !(max_deg - d).is_multiple_of(2) {
            return None;
        }
        let mut term =
            MultiPoly::from_terms(BTreeMap::from([(mon.clone(), coeff.clone())])).ok()?;
        for _ in 0..(max_deg - d) / 2 {
            term = term.checked_mul(&s2_c2).ok()?;
        }
        hom = hom.checked_add(&term).ok()?;
    }
    let mut coeffs = vec![Rat::zero(); max_deg as usize + 1];
    for (mon, coeff) in hom.terms() {
        let s_deg = *mon.get(&SymbolId::new("s")).unwrap_or(&0) as usize;
        coeffs[s_deg] = coeffs[s_deg].checked_add(coeff).ok()?;
    }
    let poly = UniPoly::from_coeffs(coeffs).ok()?;
    let has_cos_pole = poly.degree().is_none_or(|d| d < max_deg as usize);
    Some((poly, has_cos_pole))
}

pub(super) fn mark_poly_pole(p: &MultiPoly, poles: &mut Poles) -> Option<()> {
    if p.as_constant().is_some_and(|c| !c.is_zero()) {
        return Some(());
    }
    if p.terms().len() == 1 {
        let (mon, _) = p.terms().iter().next()?;
        for (sym, &deg) in mon {
            if deg > 0 {
                match sym.as_str() {
                    "s" => poles.sin = true,
                    "c" => poles.cos = true,
                    _ => return None,
                }
            }
        }
        return Some(());
    }
    let c2_m_s2 = c_poly()
        .checked_mul(&c_poly())
        .ok()?
        .checked_sub(&s_poly().checked_mul(&s_poly()).ok()?)
        .ok()?;
    if *p == c2_m_s2 || *p == neg_poly(&c2_m_s2)? {
        poles.pm1 = true;
        return Some(());
    }
    let (poly, has_cos_pole) = homogenize_to_tan_poly(p, 10)?;
    if has_cos_pole {
        poles.cos = true;
    }
    if poly.degree().is_some_and(|d| d >= 1) && poles.extra.len() < 8 {
        poles.extra.push(poly);
    }
    Some(())
}

/// True when `e` contains at least one trigonometric call with zero pi-shift (`k*x`).
pub(super) fn has_unshifted_trig(e: &Expr, x: &SymbolId) -> bool {
    match e {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) if args.len() == 1 => parse_angle(&args[0], x).is_some_and(|(_, q)| q == 0),
        other => other.any_child(|c| has_unshifted_trig(c, x)),
    }
}
