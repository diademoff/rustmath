//! Independent TCB exponential substitutions over exact range intervals.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ir::{VDom, VEnd};
use super::subst::{
    VSubstResult, const_rat_tcb, exact_log_int_tcb, is_all_reals_vdom, map_children_tcb,
};

#[derive(Clone, Debug, PartialEq, Eq)]
enum ExpKind {
    PlainX,
    TrigUnit,
    AbsTrigUnit,
    AbsLinear,
}

pub(super) fn try_exp_subst_tcb(
    expr: &Expr,
    x: &SymbolId,
    x_dom: &VDom,
    t_sym: &SymbolId,
    need_bijection: bool,
) -> Option<VSubstResult> {
    if !need_bijection && let Some(res) = try_exp_cosh(expr, x, x_dom, t_sym) {
        return Some(res);
    }
    if let Some(res) = try_homog_exp(expr, x, x_dom, t_sym) {
        return Some(res);
    }
    let mut cands = Vec::new();
    collect_exp_atoms(expr, x, &mut cands);
    for (base, kind) in cands {
        let Some((range, bijective)) = exp_range_for(&base, &kind, x_dom, need_bijection) else {
            continue;
        };
        let mut hit = false;
        let out = replace_exp_atom(expr, x, &base, &kind, t_sym, &mut hit);
        if hit && !out.free_symbols().contains(x) {
            return Some(VSubstResult {
                expr: out,
                range,
                bijective,
            });
        }
    }
    None
}

fn exp_range_for(
    base: &Rat,
    kind: &ExpKind,
    x_dom: &VDom,
    need_bijection: bool,
) -> Option<(VDom, bool)> {
    match (kind, is_all_reals_vdom(x_dom)) {
        (ExpKind::PlainX, true) => Some((VDom::const_iv(Some((Rat::zero(), false)), None), true)),
        (ExpKind::PlainX, false) => Some((mapped_exp_dom(base, x_dom)?, true)),
        (ExpKind::TrigUnit, true) if !need_bijection => {
            let inv = base.checked_recip().ok()?;
            let (lo, hi) = if inv < *base {
                (inv, base.clone())
            } else {
                (base.clone(), inv)
            };
            Some((VDom::const_iv(Some((lo, true)), Some((hi, true))), false))
        }
        (ExpKind::AbsTrigUnit, true) if !need_bijection => {
            let (lo, hi) = if *base > Rat::one() {
                (Rat::one(), base.clone())
            } else {
                (base.clone(), Rat::one())
            };
            Some((VDom::const_iv(Some((lo, true)), Some((hi, true))), false))
        }
        (ExpKind::AbsLinear, true) if !need_bijection => {
            let dom = if *base > Rat::one() {
                VDom::const_iv(Some((Rat::one(), true)), None)
            } else {
                VDom::const_iv(Some((Rat::zero(), false)), Some((Rat::one(), true)))
            };
            Some((dom, false))
        }
        _ => None,
    }
}

fn collect_exp_atoms(expr: &Expr, x: &SymbolId, out: &mut Vec<(Rat, ExpKind)>) {
    if let Expr::Pow(b, e) = expr
        && let Some(base) = const_rat_tcb(b)
        && base.is_positive()
        && !base.is_one()
        && let Some(kind) = classify_exp_arg(e, x)
    {
        let root_base = base.checked_exact_sqrt().ok().flatten().unwrap_or(base);
        if !out.iter().any(|(r, k)| r == &root_base && k == &kind) {
            out.push((root_base, kind));
        }
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_exp_atoms(item, x, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_exp_atoms(a, x, out);
            collect_exp_atoms(b, x, out);
        }
        _ => {}
    }
}

fn classify_exp_arg(e: &Expr, x: &SymbolId) -> Option<ExpKind> {
    if e == &Expr::Symbol(x.clone()) {
        return Some(ExpKind::PlainX);
    }
    if let Ok(Some(u)) = UniPoly::from_expr(e, x)
        && u.degree() == Some(1)
        && u.coeff(0).is_zero()
    {
        return Some(ExpKind::PlainX);
    }
    if matches!(e, Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 && args[0] == Expr::Symbol(x.clone()))
    {
        return Some(ExpKind::TrigUnit);
    }
    if let Expr::Func(FuncKind::Abs, args) = e
        && let [inner] = args.as_slice()
    {
        if matches!(inner, Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 && a[0] == Expr::Symbol(x.clone()))
        {
            return Some(ExpKind::AbsTrigUnit);
        }
        if let Ok(Some(u)) = UniPoly::from_expr(inner, x)
            && u.degree() == Some(1)
        {
            return Some(ExpKind::AbsLinear);
        }
    }
    None
}

fn replace_exp_atom(
    expr: &Expr,
    x: &SymbolId,
    base: &Rat,
    kind: &ExpKind,
    t_sym: &SymbolId,
    hit: &mut bool,
) -> Expr {
    if let Expr::Pow(b, e) = expr
        && let Some(b_rat) = const_rat_tcb(b)
        && let Some(k_base) = exact_log_int_tcb(base, &b_rat)
        && let Some(mult) = exp_arg_mult(e, x, kind)
    {
        let total = k_base.saturating_mul(mult);
        *hit = true;
        return if total == 1 {
            Expr::Symbol(t_sym.clone())
        } else {
            Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(total))
        };
    }
    map_children_tcb(expr, |c| replace_exp_atom(c, x, base, kind, t_sym, hit))
}

fn exp_arg_mult(e: &Expr, x: &SymbolId, kind: &ExpKind) -> Option<i64> {
    match kind {
        ExpKind::PlainX => {
            let u = UniPoly::from_expr(e, x).ok()??;
            if u.degree() != Some(1) || !u.coeff(0).is_zero() || !u.coeff(1).is_integer() {
                return None;
            }
            u.coeff(1).numer().to_i64()
        }
        _ => (classify_exp_arg(e, x).as_ref() == Some(kind)).then_some(1),
    }
}

fn try_homog_exp(
    expr: &Expr,
    x: &SymbolId,
    x_dom: &VDom,
    t_sym: &SymbolId,
) -> Option<VSubstResult> {
    if !is_all_reals_vdom(x_dom) {
        return None;
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let mut bases = Vec::new();
    collect_plain_exp_bases(&diff, x, &mut bases);
    bases.sort();
    bases.dedup();
    if bases.len() != 3 {
        return None;
    }
    let (b1, b2, b3) = (&bases[0], &bases[1], &bases[2]);
    if b1.checked_mul(b3).ok()? != b2.checked_mul(b2).ok()? || b1.checked_div(b2).ok()?.is_one() {
        return None;
    }
    let (mut ok, mut hit) = (true, false);
    let rw = rewrite_homog_exp(&diff, x, &[b1, b2, b3], t_sym, &mut ok, &mut hit);
    if !ok || !hit || rw.free_symbols().contains(x) {
        return None;
    }
    Some(VSubstResult {
        expr: Expr::rel(*op, rw, Expr::int(0)),
        range: VDom::const_iv(Some((Rat::zero(), false)), None),
        bijective: true,
    })
}

fn collect_plain_exp_bases(expr: &Expr, x: &SymbolId, out: &mut Vec<Rat>) {
    if let Expr::Pow(b, e) = expr
        && e.as_ref() == &Expr::Symbol(x.clone())
        && let Some(r) = const_rat_tcb(b)
        && r.is_positive()
    {
        out.push(r);
        return;
    }
    if let Expr::Add(xs) | Expr::Mul(xs) = expr {
        for item in xs {
            collect_plain_exp_bases(item, x, out);
        }
    }
}

fn rewrite_homog_exp(
    expr: &Expr,
    x: &SymbolId,
    bases: &[&Rat; 3],
    t_sym: &SymbolId,
    ok: &mut bool,
    hit: &mut bool,
) -> Expr {
    if let Expr::Pow(b, e) = expr
        && e.as_ref() == &Expr::Symbol(x.clone())
        && let Some(r) = const_rat_tcb(b)
    {
        *hit = true;
        if &r == bases[0] {
            return Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2));
        }
        if &r == bases[1] {
            return Expr::Symbol(t_sym.clone());
        }
        if &r == bases[2] {
            return Expr::int(1);
        }
        *ok = false;
    }
    map_children_tcb(expr, |c| rewrite_homog_exp(c, x, bases, t_sym, ok, hit))
}

fn try_exp_cosh(expr: &Expr, x: &SymbolId, x_dom: &VDom, t_sym: &SymbolId) -> Option<VSubstResult> {
    if !is_all_reals_vdom(x_dom) {
        return None;
    }
    for base_i in [2_i64, 3, 5] {
        let base = Rat::from_i64(base_i);
        let sq = Rat::from_i64(base_i * base_i);
        let mut hit = false;
        let out = replace_cosh_exp(expr, x, &base, &sq, t_sym, &mut hit);
        if hit && !out.free_symbols().contains(x) {
            return Some(VSubstResult {
                expr: out,
                range: VDom::const_iv(Some((Rat::from_i64(2), true)), None),
                bijective: false,
            });
        }
    }
    None
}

fn replace_cosh_exp(
    expr: &Expr,
    x: &SymbolId,
    base: &Rat,
    sq: &Rat,
    t_sym: &SymbolId,
    hit: &mut bool,
) -> Expr {
    if let Expr::Add(items) = expr {
        let (mut p_b, mut m_b, mut p_sq, mut m_sq) = (false, false, false, false);
        let mut rest = Vec::new();
        for it in items {
            if is_pow_pm(it, base, x, 1) {
                p_b = true;
            } else if is_pow_pm(it, base, x, -1) {
                m_b = true;
            } else if is_pow_pm(it, sq, x, 1) {
                p_sq = true;
            } else if is_pow_pm(it, sq, x, -1) {
                m_sq = true;
            } else {
                rest.push(replace_cosh_exp(it, x, base, sq, t_sym, hit));
            }
        }
        if p_b && m_b {
            *hit = true;
            rest.push(Expr::Symbol(t_sym.clone()));
            return if rest.len() == 1 {
                rest.remove(0)
            } else {
                Expr::add(rest)
            };
        }
        if p_sq && m_sq {
            *hit = true;
            rest.push(Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2)));
            rest.push(Expr::int(-2));
            return Expr::add(rest);
        }
    }
    map_children_tcb(expr, |c| replace_cosh_exp(c, x, base, sq, t_sym, hit))
}

fn is_pow_pm(expr: &Expr, base: &Rat, x: &SymbolId, sign: i64) -> bool {
    let Expr::Pow(b, e) = expr else {
        return false;
    };
    if const_rat_tcb(b).as_ref() != Some(base) {
        return false;
    }
    UniPoly::from_expr(e, x).ok().flatten().is_some_and(|u| {
        u.degree() == Some(1) && u.coeff(0).is_zero() && u.coeff(1) == Rat::from_i64(sign)
    })
}

fn mapped_exp_dom(base: &Rat, x_dom: &VDom) -> Option<VDom> {
    if !x_dom.excl.is_empty() || x_dom.ivs.len() != 1 {
        return None;
    }
    let iv = &x_dom.ivs[0];
    let map_end = |e: &VEnd| -> Option<Option<Rat>> {
        match e {
            VEnd::NegInf | VEnd::PosInf => Some(None),
            VEnd::Poly(p) => {
                if p.degree().is_some_and(|d| d > 0) {
                    return None;
                }
                let r = p.coeff(0);
                let k32 = i32::try_from(r.is_integer().then(|| r.numer().to_i64())??).ok()?;
                if k32.unsigned_abs() > 16 {
                    return None;
                }
                Some(Some(base.checked_pow(k32).ok()?))
            }
        }
    };
    let (a, b) = (map_end(&iv.lo)?, map_end(&iv.hi)?);
    if base > &Rat::one() {
        let lo = a.map(|v| (v, iv.lo_incl)).unwrap_or((Rat::zero(), false));
        let hi = b.map(|v| (v, iv.hi_incl));
        Some(VDom::const_iv(Some(lo), hi))
    } else {
        let lo = b.map(|v| (v, iv.hi_incl)).unwrap_or((Rat::zero(), false));
        let hi = a.map(|v| (v, iv.lo_incl));
        Some(VDom::const_iv(Some(lo), hi))
    }
}
