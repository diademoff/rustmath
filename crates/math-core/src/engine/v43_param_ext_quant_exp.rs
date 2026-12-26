//! Family D3 Part 4a: Exponential `nexists` and homogeneous `exists_uniq` quantifiers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::sturm_real_root_count;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_opt::rewrite_exp_in_t;
use super::v43_param_ext_util::{
    as_i64, certified_uni_roots, diff_expr, func_call_args, mp_to_uni, sort_surds,
    surd_cell_samples,
};

pub(super) fn try_exp_quant_or_card(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_nexists_exp_pos_sum(input, tv)
        .or_else(|| try_homog_exp_exists_uniq(input, tv))
        .or_else(|| super::v43_param_ext_quant_exp_sym::try_exp_sym_quant(input, tv))
}

fn try_nexists_exp_pos_sum(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (x, param, diff) = parse_nexists_exp_eq(input, tv)?;
    let t_sym = SymbolId::new("__etn");
    for base in [2_i64, 3, 5, 7] {
        let Some(rw) = rewrite_exp_in_t(&diff, &x, &t_sym, base, false) else {
            continue;
        };
        if rw.free_symbols().contains(&x) {
            continue;
        }
        let Ok(Some(mp)) = MultiPoly::from_expr(&rw) else {
            continue;
        };
        if mp.degree_in(&t_sym) != 2 {
            continue;
        }
        let cs = mp.coeffs_in(&t_sym);
        let a_u = mp_to_uni(cs.get(&2)?, &param)?;
        let b_u = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
        let c_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
        if poly_strictly_pos(&a_u) && poly_strictly_pos(&b_u) {
            let crit = certified_uni_roots(&c_u)?;
            let probes = surd_cell_samples(&crit)?;
            let check =
                |p: &QuadSurd| Some(c_u.eval_surd(p).ok()?.sign_real().ok()? != Ordering::Less);
            let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
            let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
            return Some((param, assemble_intervals(&crit, &open_h, &pt_h)?));
        }
    }
    None
}

fn parse_nexists_exp_eq(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, SymbolId, Expr)> {
    let (exp_p, core) = if let Some([b, body]) = func_call_args(input, "set_builder", 2)
        && let Some([Expr::Symbol(p), sr]) = func_call_args(b, "set_in", 2)
        && func_call_args(sr, "set_R", 1).is_some()
    {
        (Some(p.clone()), body)
    } else {
        (None, input)
    };
    let [xb, Expr::Rel(RelOp::Eq, el, er)] = func_call_args(core, "nexists_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sr] = func_call_args(xb, "set_in", 2)? else {
        return None;
    };
    func_call_args(sr, "set_R", 1)?;
    let diff = diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if exp_p.as_ref().is_some_and(|p| p != &param) || tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((x.clone(), param, diff))
}

fn poly_strictly_pos(u: &UniPoly) -> bool {
    !u.is_zero()
        && u.leading_coeff().is_some_and(Rat::is_positive)
        && sturm_real_root_count(u).ok() == Some(0)
}

fn try_homog_exp_exists_uniq(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [xb, Expr::Rel(RelOp::Eq, el, er)] = func_call_args(input, "exists_uniq_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sr] = func_call_args(xb, "set_in", 2)? else {
        return None;
    };
    func_call_args(sr, "set_R", 1)?;
    let diff = diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let t_sym = SymbolId::new("__ht");
    for (p, q) in [(2_i64, 3_i64), (2, 5), (3, 5), (3, 2)] {
        let Some(mp) = rewrite_homog_exp(&diff, x, &t_sym, p, q) else {
            continue;
        };
        if mp.degree_in(&t_sym) != 2 {
            continue;
        }
        let cs = mp.coeffs_in(&t_sym);
        let a = mp_to_uni(cs.get(&2)?, &param)?;
        let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
        let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
        return Some((param, solve_quad_unique_pos_root(&a, &b, &c)?));
    }
    None
}

fn solve_quad_unique_pos_root(a: &UniPoly, b: &UniPoly, c: &UniPoly) -> Option<Vec<Interval>> {
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(
            &a.checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let mut crit = Vec::new();
    for cp in [a, b, c, &disc] {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let check = |pv: &QuadSurd| quad_has_unique_pos_root_at(a, b, c, &disc, pv);
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn quad_has_unique_pos_root_at(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    disc: &UniPoly,
    pv: &QuadSurd,
) -> Option<bool> {
    let (av, bv, cv) = (
        a.eval_surd(pv).ok()?,
        b.eval_surd(pv).ok()?,
        c.eval_surd(pv).ok()?,
    );
    let zero = QuadSurd::from_rat(&Rat::zero());
    if av.is_zero() {
        if bv.is_zero() {
            return Some(false);
        }
        let r = zero.checked_sub(&cv).ok()?.checked_div(&bv).ok()?;
        return Some(r.sign_real().ok()? == Ordering::Greater);
    }
    match disc.eval_surd(pv).ok()?.sign_real().ok()? {
        Ordering::Less => Some(false),
        Ordering::Equal => {
            let two_a = av
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
            let r = zero.checked_sub(&bv).ok()?.checked_div(&two_a).ok()?;
            Some(r.sign_real().ok()? == Ordering::Greater)
        }
        Ordering::Greater => {
            let prod = cv.checked_div(&av).ok()?;
            let sum = zero.checked_sub(&bv).ok()?.checked_div(&av).ok()?;
            Some(
                prod.sign_real().ok()? == Ordering::Less
                    || (prod.is_zero() && sum.sign_real().ok()? == Ordering::Greater),
            )
        }
    }
}

fn rewrite_homog_exp(
    expr: &Expr,
    x: &SymbolId,
    t_sym: &SymbolId,
    p: i64,
    q: i64,
) -> Option<MultiPoly> {
    let (p2, pq, q2) = (p * p, p * q, q * q);
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut out = Vec::with_capacity(terms.len());
    for term in terms {
        let factors = match term {
            Expr::Mul(fs) => fs.as_slice(),
            other => core::slice::from_ref(other),
        };
        let (mut x_base, mut rest) = (None, Vec::new());
        for f in factors {
            if let Expr::Pow(b, e) = f
                && e.as_ref() == &Expr::Symbol(x.clone())
                && let Some(bv) = as_i64(b)
                && (bv == p2 || bv == pq || bv == q2)
            {
                if x_base.is_some() {
                    return None;
                }
                x_base = Some(bv);
            } else if !f.free_symbols().contains(x) {
                rest.push(f.clone());
            } else {
                return None;
            }
        }
        let b = x_base?;
        rest.push(if b == p2 {
            Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2))
        } else if b == pq {
            Expr::Symbol(t_sym.clone())
        } else {
            Expr::int(1)
        });
        out.push(Expr::mul(rest));
    }
    MultiPoly::from_expr(&Expr::add(out)).ok()?
}
