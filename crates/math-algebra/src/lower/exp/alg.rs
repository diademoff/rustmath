//! Algebraic-operand helpers shared by `Exp`, `VarExp`, and `Factored` in `math-algebra`.
use super::super::logarithm::{Log, LogBase};
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Q, Result};
use super::poly::MAX_ALIGN_SCALE;
use crate::Binary;
use math_kernel::op;

pub(in crate::lower) const MAX_NEST_DEPTH: u8 = 3;

pub(in crate::lower) fn is_algebraic(item: &Item) -> bool {
    matches!(
        item,
        Item::Value(_, _) | Item::SameBase(_) | Item::Quadratic(_)
    )
}

pub(in crate::lower) fn is_opaque_algebraic(item: &Item) -> bool {
    super::super::power::is_opaque_scalar(item)
        || matches!(item, Item::SameBase(sb) if !sb.index.is_power_of_two())
}

pub(in crate::lower) fn is_tower_algebraic(item: &Item) -> bool {
    is_algebraic(item) && !is_opaque_algebraic(item)
}

pub(in crate::lower) fn nest_depth(item: &Item) -> u8 {
    match item {
        Item::Value(_, _) | Item::SameBase(_) | Item::Quadratic(_) => 0,
        Item::Exp(e) => 1 + nest_depth(&e.scale_exp).max(nest_depth(&e.ratio_exp)),
        Item::SurdExp(s) => 1 + nest_depth(&s.exp),
        Item::Log(l) => match l.as_ref() {
            Log::Rat(r) => {
                let base_d = match &r.base {
                    LogBase::Alg(x) => nest_depth(x),
                    _ => 0,
                };
                1 + nest_depth(&r.arg_num)
                    .max(nest_depth(&r.arg_den))
                    .max(base_d)
            }
            Log::Prod(_) => MAX_NEST_DEPTH + 1,
        },
        _ => MAX_NEST_DEPTH + 1,
    }
}

pub(in crate::lower) fn is_exp_operand(item: &Item) -> bool {
    is_algebraic(item)
        || (matches!(item, Item::Exp(_) | Item::SurdExp(_))
            || matches!(item, Item::Log(l) if matches!(l.as_ref(), Log::Rat(_))))
            && nest_depth(item) < MAX_NEST_DEPTH
}

pub(in crate::lower) fn is_log_operand(item: &Item) -> bool {
    is_exp_operand(item)
}

pub(in crate::lower) fn copy_alg(item: &Item, b: &mut Budget) -> Result<Item> {
    match item {
        Item::Value(f, x) => Ok(Item::Value(*f, x.duplicate(b)?)),
        Item::SameBase(x) => Ok(Item::SameBase(Box::new(x.duplicate(b)?))),
        Item::Quadratic(x) => Ok(Item::Quadratic(Box::new(x.duplicate(b)?))),
        Item::Exp(e) => Ok(Item::Exp(Box::new(e.duplicate(b)?))),
        Item::SurdExp(s) => Ok(Item::SurdExp(Box::new(s.duplicate(b)?))),
        Item::Log(l) => Ok(Item::Log(Box::new(l.duplicate(b)?))),
        _ => Err(Error::Unsupported("expected an algebraic operand")),
    }
}

pub(in crate::lower) fn const_alg(q: Q) -> Item {
    Item::Value(Form::PLAIN, Fraction::constant(q))
}

pub(super) fn zero_alg() -> Item {
    const_alg(Q::zero())
}

/// Returns `Some(c)` when `item` is a globally constant plain rational `c`
/// (ignoring nonconstant guards, which stay tracked in `Cover`).
pub(in crate::lower) fn plain_const_value(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    let Item::Value(Form::PLAIN, f) = item else {
        return Ok(None);
    };
    if f.nowhere() || !f.numerator().is_constant() || !f.denominator().is_constant() {
        return Ok(None);
    }
    let n = f.numerator().coefficient(0);
    let d = f.denominator().coefficient(0);
    if d.is_zero() {
        return Ok(None);
    }
    Ok(Some(n.div(&d, b)?))
}

/// Returns `Some(c)` only when `item` is a strict constant with NO domain guards.
pub(in crate::lower) fn strict_const(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    let Item::Value(Form::PLAIN, f) = item else {
        return Ok(None);
    };
    f.as_scalar(b)
}

pub(in crate::lower) fn alg_domain_cuts(
    cover: &mut Cover,
    item: &Item,
    b: &mut Budget,
) -> Result<()> {
    match item {
        Item::Value(_, f) => {
            cover.domain(f, b)?;
            if !matches!(item, Item::Value(Form::PLAIN, _)) {
                cover.add(f.numerator(), b)?;
                cover.needs_sign_domain = true;
            }
            Ok(())
        }
        Item::SameBase(sb) => {
            cover.needs_sign_domain = true;
            sb.domain_cuts(cover, b)
        }
        Item::Quadratic(q) => {
            cover.needs_sign_domain = true;
            q.cuts(cover, b)
        }
        Item::Exp(e) => e.domain_cuts(cover, b),
        Item::SurdExp(s) => s.domain_cuts(cover, b),
        Item::Log(l) => l.domain_cuts(cover, b),
        _ => Err(Error::Unsupported("expected an algebraic operand")),
    }
}

pub(in crate::lower) fn alg_binary(
    cover: &mut Cover,
    name: &str,
    a: &Item,
    d: &Item,
    b: &mut Budget,
) -> Result<Item> {
    if matches!(a, Item::Log(_)) || matches!(d, Item::Log(_)) {
        return cover.log_binary(name, a, d, b);
    }
    if matches!(a, Item::SurdExp(_)) || matches!(d, Item::SurdExp(_)) {
        return super::SurdExp::combine(cover, name, a, d, b);
    }
    if matches!(a, Item::Exp(_)) || matches!(d, Item::Exp(_)) {
        return super::Exp::combine(cover, name, a, d, b);
    }
    if let (Item::Value(Form::PLAIN, x), Item::Value(Form::PLAIN, y)) = (a, d) {
        let bin = match name {
            op::ADD => Binary::Add,
            op::SUB => Binary::Subtract,
            op::MUL => Binary::Multiply,
            op::DIV => Binary::Divide,
            _ => return Err(Error::Unsupported("unsupported algebraic op")),
        };
        return Ok(Item::Value(Form::PLAIN, x.combine(bin, y, b)?));
    }
    cover.call_binary_extended(name, a, d, b)
}

pub(in crate::lower) fn alg_scale(
    cover: &mut Cover,
    item: &Item,
    k: &Q,
    b: &mut Budget,
) -> Result<Item> {
    if k.is_one() {
        return copy_alg(item, b);
    }
    let c = const_alg(k.clone());
    alg_binary(cover, op::MUL, &c, item, b)
}

pub(super) fn alg_add_const(cover: &mut Cover, item: &Item, c: &Q, b: &mut Budget) -> Result<Item> {
    if c.is_zero() {
        return copy_alg(item, b);
    }
    let k = const_alg(c.clone());
    alg_binary(cover, op::ADD, item, &k, b)
}

fn rational_affine(f1: &Fraction, f2: &Fraction, b: &mut Budget) -> Result<Option<(Q, Q)>> {
    if f1.nowhere() || f2.nowhere() {
        return Ok(None);
    }
    let (p1, q1) = (f1.numerator(), f1.denominator());
    let (p2, q2) = (f2.numerator(), f2.denominator());
    if q1 != q2 {
        return Ok(None);
    }
    let max_d = p1
        .degree()
        .unwrap_or(0)
        .max(q1.degree().unwrap_or(0))
        .max(p2.degree().unwrap_or(0));
    let i0 = q1.degree().unwrap_or(0);
    let (p1_0, p2_0) = (p1.coefficient(i0), p2.coefficient(i0));
    let mut pivot = None;
    for j in 0..=max_d {
        if j == i0 {
            continue;
        }
        b.work(1)?;
        let qj = q1.coefficient(j);
        let delta = p1.coefficient(j).sub(&p1_0.mul(&qj, b)?, b)?;
        if !delta.is_zero() {
            pivot = Some((j, qj, delta));
            break;
        }
    }
    let Some((j, qj, delta)) = pivot else {
        return Ok(None);
    };
    let alpha = p2
        .coefficient(j)
        .sub(&p2_0.mul(&qj, b)?, b)?
        .div(&delta, b)?;
    if alpha.is_zero() {
        return Ok(None);
    }
    let beta = p2_0.sub(&alpha.mul(&p1_0, b)?, b)?;
    let expected = p1.scale(&alpha, b)?.add(&q1.scale(&beta, b)?, b)?;
    Ok((expected == *p2).then_some((alpha, beta)))
}

// A leading coefficient gives a candidate even at a zero of the
// exponent. Different coordinates may have unrelated leading terms, so
// the caller always verifies the affine identity in the original algebra.
fn weight(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    let mut leading = |n: &crate::Poly, d: &crate::Poly| -> Result<Option<Q>> {
        match (n.leading(), d.leading()) {
            (Some(p), Some(q)) => p.div(q, b).map(Some),
            _ => Ok(None),
        }
    };
    Ok(match item {
        Item::SameBase(s) => {
            let Some(br) = s.pos.as_ref().or(s.neg.as_ref()) else {
                return Ok(None);
            };
            leading(&br.num, &br.den)?
        }
        Item::Exp(e) => leading(&e.num, &e.den)?,
        Item::SurdExp(e) => leading(&e.num, &e.den)?,
        Item::Log(l) => match l.as_ref() {
            Log::Rat(r) => r.linear_parts().map(|(a, _)| a),
            _ => None,
        },
        Item::Quadratic(q) => {
            let Some((_, p)) = q.num.0.iter().find(|(k, _)| **k != 0) else {
                return Ok(None);
            };
            let (Some(a), Some(d)) = (p.leading(), q.den.0.get(&0).and_then(|v| v.leading()))
            else {
                return Ok(None);
            };
            Some(a.div(d, b)?)
        }
        Item::Value(_, _) => Some(Q::one()),
        _ => None,
    })
}

// Align the generators only while proposing a slope. A common denominator
// fixes the same square-root branch, including changes of sign at poles.
fn rebase_radical(
    cover: &mut Cover,
    x: &Item,
    y: &Item,
    b: &mut Budget,
) -> Result<Option<(Item, Item)>> {
    let candidate = |t: &Item| {
        matches!(t, Item::Quadratic(_))
            || matches!(t, Item::SameBase(s) if s.index == 2)
            || matches!(t, Item::Value(f, _) if f.b == 2 && f.a == 1 && f.signs.contains(&0))
    };
    if !candidate(x) || !candidate(y) {
        return Ok(None);
    }
    let u = cover.extend(x, b)?;
    let mut v = cover.extend(y, b)?;
    let ([g], [h]) = (u.squares.as_slice(), v.squares.as_slice()) else {
        return Ok(None);
    };
    if g.denominator != h.denominator
        || g.square == h.square
        || !u.den.0.contains_key(&0)
        || !v.den.0.contains_key(&0)
        || u.den.0.len() != 1
        || v.den.0.len() != 1
    {
        return Ok(None);
    }
    let (Some(a), Some(d)) = (g.square.0.get(&0), h.square.0.get(&0)) else {
        return Ok(None);
    };
    let (Some(ap), Some(dp)) = (a.leading(), d.leading()) else {
        return Ok(None);
    };
    let ratio = dp.div(ap, b)?;
    let Some(scale) = ratio.exact_sqrt(b)? else {
        return Ok(None);
    };
    if a.scale(&ratio, b)? != *d {
        return Ok(None);
    }
    let Some(coefficient) = v.num.0.get_mut(&1) else {
        return Ok(None);
    };
    *coefficient = coefficient.scale(&scale, b)?;
    v.squares[0].square.0.insert(0, a.scale(&Q::one(), b)?);
    Ok(Some((
        Item::Quadratic(Box::new(u)),
        Item::Quadratic(Box::new(v)),
    )))
}

pub(super) fn affine_relation(
    cover: &mut Cover,
    f1: &Item,
    f2: &Item,
    b: &mut Budget,
) -> Result<Option<(Q, Q)>> {
    let bounded = |a: &Q| {
        a.exponent().is_some_and(|(n, d)| {
            n != 0 && n.unsigned_abs() <= u64::from(MAX_ALIGN_SCALE) && d <= MAX_ALIGN_SCALE
        })
    };
    if let (Item::Value(Form::PLAIN, x), Item::Value(Form::PLAIN, y)) = (f1, f2) {
        let Some((a, beta)) = rational_affine(x, y, b)? else {
            return Ok(None);
        };
        if !bounded(&a) {
            return Ok(None);
        }
        cover.scale(a.clone(), b)?;
        return Ok(Some((a, beta)));
    }
    let rebased = match rebase_radical(cover, f1, f2, b) {
        Err(Error::Unsupported(_)) => None,
        result => result?,
    };
    let (f1, f2) = rebased.as_ref().map_or((f1, f2), |(u, v)| (u, v));
    let scale = match (weight(f1, b)?, weight(f2, b)?) {
        (Some(a), Some(d)) if !a.is_zero() => Some(d.div(&a, b)?),
        _ => None,
    };
    for alpha in scale
        .filter(|a| !a.abs().is_one())
        .into_iter()
        .chain([Q::one()])
        .flat_map(|x| [x.clone(), x.neg()])
    {
        if !bounded(&alpha) {
            continue;
        }
        let Ok(scaled) = alg_scale(cover, f1, &alpha, b) else {
            continue;
        };
        let Ok(diff) = alg_binary(cover, op::SUB, f2, &scaled, b) else {
            continue;
        };
        if let Some(beta) = alg_constant_value(&diff, b)? {
            cover.scale(alpha.clone(), b)?;
            return Ok(Some((alpha, beta)));
        }
    }
    Ok(None)
}

/// Returns `Some(c)` if `item` simplifies identically to constant `c` on its branches.
pub(in crate::lower) fn alg_constant_value(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    if let Some(c) = plain_const_value(item, b)? {
        return Ok(Some(c));
    }
    if let Item::SameBase(sb) = item {
        let mut val: Option<Q> = None;
        for br in [&sb.pos, &sb.neg].into_iter().flatten() {
            if !br.num.is_constant() || !br.den.is_constant() {
                return Ok(None);
            }
            let c = br.num.coefficient(0).div(&br.den.coefficient(0), b)?;
            if val.as_ref().is_some_and(|v| v != &c) {
                return Ok(None);
            }
            val = Some(c);
        }
        if let Some(z) = &sb.zero
            && val.as_ref().is_some_and(|v| v != z)
        {
            return Ok(None);
        }
        return Ok(val.or_else(|| sb.zero.clone()));
    }
    if let Item::Quadratic(q) = item {
        return q.constant_rational(b);
    }
    if let Item::Exp(e) = item
        && !e.invalid
        && e.scale_base.is_one()
        && e.num.is_constant()
        && e.den.is_constant()
        && !e.den.is_zero()
    {
        return Ok(Some(e.num.coefficient(0).div(&e.den.coefficient(0), b)?));
    }
    if let Item::SurdExp(s) = item
        && !s.invalid
        && s.num.is_constant()
        && s.den.is_constant()
        && !s.den.is_zero()
    {
        return Ok(Some(s.num.coefficient(0).div(&s.den.coefficient(0), b)?));
    }
    if let Item::Log(l) = item
        && let Log::Rat(r) = l.as_ref()
        && !r.invalid
        && r.num.is_constant()
        && r.den.is_constant()
        && !r.den.is_zero()
    {
        return Ok(Some(r.num.coefficient(0).div(&r.den.coefficient(0), b)?));
    }
    Ok(None)
}

pub(super) fn poly_is_const_zero_item(item: &Item, b: &mut Budget) -> Result<bool> {
    Ok(alg_constant_value(item, b)?.is_some_and(|c| c.is_zero()))
}

pub(in crate::lower) fn neg_trans(cover: &mut Cover, x: &Item, b: &mut Budget) -> Result<Item> {
    Ok(match x {
        Item::Log(l) => Item::Log(Box::new(l.duplicate(b)?.negate(b)?)),
        Item::Exp(e) => Item::Exp(Box::new(e.duplicate(b)?.negate(b)?)),
        Item::SurdExp(s) => Item::SurdExp(Box::new(s.duplicate(b)?.negate(b)?)),
        Item::VarExp(_) => Item::Factored(Box::new(super::Factored::from_item(x, b)?.negate())),
        Item::Factored(f) => Item::Factored(Box::new(f.duplicate(b)?.negate())),
        Item::LinCombo(lc) => Item::LinCombo(Box::new(lc.duplicate(b)?.negate(cover, b)?)),
        _ => return Err(Error::Invariant("neg_trans")),
    })
}

pub(in crate::lower) fn root_exp(
    cover: &mut Cover,
    n: &Item,
    x: &Item,
    b: &mut Budget,
) -> Result<Item> {
    let Some(k) = n
        .plain()?
        .as_scalar(b)?
        .and_then(|q| q.integer())
        .filter(|k| *k > 0)
    else {
        return Err(Error::Unsupported("root degree must be positive integer"));
    };
    super::Exp::from_power(
        cover,
        x,
        &Item::Value(Form::PLAIN, Fraction::constant(Q::ratio(1, k)?)),
        b,
    )
}

pub(in crate::lower) fn domain_trans(cover: &mut Cover, x: &Item, b: &mut Budget) -> Result<()> {
    match x {
        Item::Value(_, _) | Item::SameBase(_) => alg_domain_cuts(cover, x, b),
        Item::Log(l) => l.domain_cuts(cover, b),
        Item::Exp(e) => e.domain_cuts(cover, b),
        Item::SurdExp(s) => s.domain_cuts(cover, b),
        Item::VarExp(v) => v.domain_cuts(cover, b),
        Item::Factored(f) => f.domain_cuts(cover, b),
        Item::LinCombo(lc) => lc.domain_cuts(cover, b),
        Item::TransRad(tr) => tr.domain_cuts(cover, b),
        _ => Err(Error::Invariant("domain_trans")),
    }
}
