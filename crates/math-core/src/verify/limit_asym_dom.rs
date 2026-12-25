#![forbid(unsafe_code)]
//! Independent exact dominant-asymptotic verifier at `±inf` for nested radicals
//! and rational-base exponential sequences.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};

pub(super) use super::limit_asym_dom_conj::rationalize_conjugate_inf;
use super::limit_param_dom::{is_defined_at_point, is_real_domain};
use super::{calc_deriv_equiv, exact_eval, m4_support, trig_equiv};

pub(super) use super::limit_asym_dom_conj::flatten_mul;

const MAX_DOM_DEPTH: usize = 48;

/// Exact dominant asymptotic `coeff * exp_base^t * t^poly` as `t -> +inf`.
#[derive(Clone, Debug)]
pub(super) struct DomTerm {
    pub(super) coeff: Expr,
    pub(super) sign: i8,
    pub(super) exp_base: Rat,
    pub(super) poly: Rat,
}

/// Independently verifies nested-radical, conjugate, and exponential-ratio limits at `±inf`.
pub(crate) fn dominant_radical_or_exp_limit(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
    dom: &Domain,
) -> bool {
    if !is_real_domain(dom) || !is_defined_at_point(claimed, dom, 0) {
        return false;
    }
    let Some(positive) = signed_inf(point) else {
        return false;
    };
    if let Some(val) = eval_dom_limit(body, var, positive)
        && equiv_real(&val, claimed, dom)
    {
        return true;
    }
    if let Some(rationalized) = rationalize_conjugate_inf(body, var, positive)
        && let Some(val) = eval_dom_limit(&rationalized, var, positive)
        && equiv_real(&val, claimed, dom)
    {
        return true;
    }
    false
}

/// Independently verifies divergent dominant-asymptotic limits at `±inf`.
pub(crate) fn dominant_diverges(
    parts: &super::calc_support::LimitParts,
    kind: crate::ast::DivergenceKind,
    dom: &Domain,
) -> bool {
    if !is_real_domain(dom) {
        return false;
    }
    let Some(positive) = signed_inf(&parts.point) else {
        return false;
    };
    let (body, var) = (&parts.body, &parts.var);
    let check = |expr: &Expr| {
        let Some(term) = dom_asym(expr, var, positive, 0) else {
            return false;
        };
        if (term.exp_base, term.poly) <= (Rat::one(), Rat::zero()) {
            return false;
        }
        matches!(
            (term.sign, kind),
            (1, crate::ast::DivergenceKind::PosInfinity)
                | (-1, crate::ast::DivergenceKind::NegInfinity)
        )
    };
    check(body) || rationalize_conjugate_inf(body, var, positive).is_some_and(|r| check(&r))
}

pub(super) fn signed_inf(point: &Expr) -> Option<bool> {
    if point.is_pos_infinity() {
        Some(true)
    } else if point.is_neg_infinity() {
        Some(false)
    } else {
        None
    }
}

fn eval_dom_limit(expr: &Expr, var: &SymbolId, positive: bool) -> Option<Expr> {
    let term = dom_asym(expr, var, positive, 0)?;
    match (term.exp_base, term.poly).cmp(&(Rat::one(), Rat::zero())) {
        Ordering::Less => Some(Expr::int(0)),
        Ordering::Equal => Some(term.coeff),
        Ordering::Greater => None,
    }
}

pub(super) fn dom_asym(
    expr: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<DomTerm> {
    if depth > MAX_DOM_DEPTH {
        return None;
    }
    let next = depth + 1;
    if !expr.free_symbols().contains(var) {
        let sign = const_sign(expr, 0).unwrap_or(2);
        return Some(DomTerm {
            coeff: expr.clone(),
            sign,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(DomTerm {
            coeff: Expr::int(if positive { 1 } else { -1 }),
            sign: if positive { 1 } else { -1 },
            exp_base: Rat::one(),
            poly: Rat::one(),
        }),
        Expr::Mul(items) => items.iter().try_fold(
            DomTerm {
                coeff: Expr::int(1),
                sign: 1,
                exp_base: Rat::one(),
                poly: Rat::zero(),
            },
            |acc, item| mul_dom(&acc, &dom_asym(item, var, positive, next)?),
        ),
        Expr::Add(items) => sum_dom(items, var, positive, next),
        Expr::Pow(base, exp) => pow_dom(base, exp, var, positive, next),
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            abs_dom_tcb(dom_asym(&args[0], var, positive, next)?)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            root_dom(&dom_asym(&args[0], var, positive, next)?, 2)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = exact_eval::constant_rational(&args[0])?;
            let k = deg.is_integer().then(|| deg.numer().to_i64())??;
            if !(2..=12).contains(&k) {
                return None;
            }
            root_dom(&dom_asym(&args[1], var, positive, next)?, k)
        }
        _ => None,
    }
}

fn abs_dom_tcb(inner: DomTerm) -> Option<DomTerm> {
    if inner.sign == 0 || inner.sign == 2 {
        return None;
    }
    let coeff = if inner.sign < 0 {
        Expr::mul(vec![Expr::int(-1), inner.coeff])
    } else {
        inner.coeff
    };
    Some(DomTerm {
        coeff,
        sign: 1,
        exp_base: inner.exp_base,
        poly: inner.poly,
    })
}

fn mul_dom(a: &DomTerm, b: &DomTerm) -> Option<DomTerm> {
    if a.sign == 0 || b.sign == 0 {
        return Some(DomTerm {
            coeff: Expr::int(0),
            sign: 0,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    let sign = if a.sign == 2 || b.sign == 2 {
        2
    } else {
        a.sign * b.sign
    };
    Some(DomTerm {
        coeff: Expr::mul(vec![a.coeff.clone(), b.coeff.clone()]),
        sign,
        exp_base: a.exp_base.checked_mul(&b.exp_base).ok()?,
        poly: a.poly.checked_add(&b.poly).ok()?,
    })
}

fn sum_dom(items: &[Expr], var: &SymbolId, positive: bool, depth: usize) -> Option<DomTerm> {
    let mut grouped: BTreeMap<(Rat, Rat), Vec<DomTerm>> = BTreeMap::new();
    for item in items {
        let term = dom_asym(item, var, positive, depth)?;
        if term.sign == 0 {
            continue;
        }
        grouped
            .entry((term.exp_base.clone(), term.poly.clone()))
            .or_default()
            .push(term);
    }
    let (max_key, terms) = grouped.into_iter().next_back()?;
    let coeffs: Vec<Expr> = terms.iter().map(|t| t.coeff.clone()).collect();
    let coeff = if coeffs.len() == 1 {
        coeffs[0].clone()
    } else {
        Expr::add(coeffs)
    };
    let sign = if terms.iter().all(|t| t.sign == 1) {
        1
    } else if terms.iter().all(|t| t.sign == -1) {
        -1
    } else if terms.len() == 1 && terms[0].sign == 2 {
        2
    } else {
        let s = const_sign(&coeff, 0)?;
        if s == 0 {
            return None;
        }
        s
    };
    Some(DomTerm {
        coeff,
        sign,
        exp_base: max_key.0,
        poly: max_key.1,
    })
}

fn pow_dom(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<DomTerm> {
    if !base.free_symbols().contains(var) {
        return exp_base_dom(base, exp, var, positive);
    }
    let power = exact_eval::constant_rational(exp)?;
    let inner = dom_asym(base, var, positive, depth)?;
    if inner.sign == 0 {
        return power.is_positive().then(|| DomTerm {
            coeff: Expr::int(0),
            sign: 0,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    let den = power.denom().to_i64()?;
    let num = power.numer().to_i64()?;
    if inner.sign == 2 && (den > 1 || num < 0) {
        return None;
    }
    let rooted = if den == 1 {
        inner
    } else if (2..=12).contains(&den) {
        root_dom(&inner, den)?
    } else {
        return None;
    };
    let p = i32::try_from(num).ok()?;
    let sign = if rooted.sign == 2 {
        2
    } else if rooted.sign < 0 && num.rem_euclid(2) != 0 {
        -1
    } else {
        1
    };
    Some(DomTerm {
        coeff: Expr::pow(rooted.coeff, Expr::int(num)),
        sign,
        exp_base: rooted.exp_base.checked_pow(p).ok()?,
        poly: rooted.poly.checked_mul(&Rat::from_i64(num)).ok()?,
    })
}

fn exp_base_dom(base: &Expr, exp: &Expr, var: &SymbolId, positive: bool) -> Option<DomTerm> {
    let b = exact_eval::constant_rational(base)?;
    if !b.is_positive() {
        return None;
    }
    let ep = crate::poly::unipoly::UniPoly::from_expr(exp, var).ok()??;
    if ep.degree() != Some(1) {
        return None;
    }
    let a = ep
        .coeff(1)
        .is_integer()
        .then(|| ep.coeff(1).numer().to_i64())??;
    let d = ep
        .coeff(0)
        .is_integer()
        .then(|| ep.coeff(0).numer().to_i64())??;
    let (k, d32) = (i32::try_from(a).ok()?, i32::try_from(d).ok()?);
    if k.unsigned_abs() > 8 || d32.unsigned_abs() > 16 {
        return None;
    }
    let signed_k = if positive { k } else { k.checked_neg()? };
    let exp_base = b.checked_pow(signed_k).ok()?;
    let scale = b.checked_pow(d32).ok()?;
    let coeff = if scale.is_integer() {
        Expr::Int(scale.numer())
    } else {
        Expr::Rat(scale)
    };
    Some(DomTerm {
        coeff,
        sign: 1,
        exp_base,
        poly: Rat::zero(),
    })
}

fn root_dom(inner: &DomTerm, k: i64) -> Option<DomTerm> {
    if !inner.exp_base.is_one()
        || inner.sign == 0
        || inner.sign == 2
        || (k % 2 == 0 && inner.sign < 0)
    {
        return None;
    }
    let inv = Rat::new(Int::one(), Int::from_i64(k)).ok()?;
    let poly = inner.poly.checked_mul(&inv).ok()?;
    let coeff = if k == 2 {
        Expr::func(FuncKind::Sqrt, vec![inner.coeff.clone()])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(k), inner.coeff.clone()])
    };
    Some(DomTerm {
        coeff,
        sign: if inner.sign < 0 { -1 } else { 1 },
        exp_base: Rat::one(),
        poly,
    })
}

fn const_sign(expr: &Expr, depth: usize) -> Option<i8> {
    if depth > 24 {
        return None;
    }
    if let Some(ord) = m4_support::sign_of(expr) {
        return Some(match ord {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        });
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            (const_sign(&args[0], depth + 1)? > 0).then_some(1)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = exact_eval::constant_rational(&args[0])?;
            let k = deg.is_integer().then(|| deg.numer().to_i64())??;
            if k < 2 {
                return None;
            }
            let s = const_sign(&args[1], depth + 1)?;
            if k % 2 == 0 {
                (s > 0).then_some(1)
            } else {
                Some(s)
            }
        }
        Expr::Mul(items) => items
            .iter()
            .try_fold(1i8, |acc, i| Some(acc * const_sign(i, depth + 1)?)),
        Expr::Pow(b, e) => {
            let r = exact_eval::constant_rational(e)?;
            let s = const_sign(b, depth + 1)?;
            if s == 0 {
                return r.is_positive().then_some(0);
            }
            if r.is_integer() {
                let p = r.numer().to_i64()?;
                return Some(if s < 0 && p.rem_euclid(2) != 0 { -1 } else { 1 });
            }
            (s > 0).then_some(1)
        }
        _ => None,
    }
}

fn equiv_real(left: &Expr, right: &Expr, dom: &Domain) -> bool {
    trig_equiv::equivalent(left, right) || calc_deriv_equiv::equivalent_in_domain(left, right, dom)
}
