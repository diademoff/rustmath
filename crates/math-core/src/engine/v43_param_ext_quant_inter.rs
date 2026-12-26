//! Family D3 (set intersection): Factored polynomial `set_inter(...) = set_empty` queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_quant::sub_param_to_uni;
use super::v43_param_ext_util::{
    as_rat, between_rat, certified_uni_roots, diff_expr, func_call_args, mp_to_uni, rel_holds,
    sort_surds, surd_cell_samples,
};

pub(super) fn try_set_inter_factored_empty(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (s1, s2) = unwrap_set_inter_empty(input)?;
    let (x, p1, p2) = parse_two_reals_builders(s1, s2)?;
    let (param_rel, bound_rel) = if p2.free_symbols().len() == 1 {
        (p1, p2)
    } else if p1.free_symbols().len() == 1 {
        (p2, p1)
    } else {
        return None;
    };
    let Expr::Rel(RelOp::Le, bl, br) = bound_rel else {
        return None;
    };
    let b_roots = certified_uni_roots(&UniPoly::from_expr(&diff_expr(bl, br), &x).ok()??)?;
    if b_roots.len() != 2 || !b_roots[0].b().is_zero() || !b_roots[1].b().is_zero() {
        return None;
    }
    let (lo, hi) = (b_roots[0].a().clone(), b_roots[1].a().clone());
    let Expr::Rel(pop, pl, pr) = param_rel else {
        return None;
    };
    if as_rat(pr) != Some(Rat::zero()) {
        return None;
    }
    let Expr::Mul(facs) = pl.as_ref() else {
        return None;
    };
    if facs.len() != 2 {
        return None;
    }
    let mut syms = param_rel.free_symbols();
    syms.remove(&x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let f0 = MultiPoly::from_expr(&facs[0]).ok()??;
    let f1 = MultiPoly::from_expr(&facs[1]).ok()??;
    Some((
        param.clone(),
        eval_set_inter_empty(&f0, &f1, &x, &param, &lo, &hi, *pop)?,
    ))
}

fn unwrap_set_inter_empty(input: &Expr) -> Option<(&Expr, &Expr)> {
    match input {
        Expr::Rel(RelOp::Eq, l, r) if func_call_args(r, "set_empty", 1).is_some() => {
            let [a, b] = func_call_args(l, "set_inter", 2)? else {
                return None;
            };
            Some((a, b))
        }
        _ => {
            let [a, Expr::Rel(RelOp::Eq, b, emp)] = func_call_args(input, "set_inter", 2)? else {
                return None;
            };
            func_call_args(emp, "set_empty", 1)?;
            Some((a, b.as_ref()))
        }
    }
}

fn parse_two_reals_builders<'a>(
    s1: &'a Expr,
    s2: &'a Expr,
) -> Option<(SymbolId, &'a Expr, &'a Expr)> {
    let [b1, p1] = func_call_args(s1, "set_builder", 2)? else {
        return None;
    };
    let [b2, p2] = func_call_args(s2, "set_builder", 2)? else {
        return None;
    };
    let [Expr::Symbol(x1), r1] = func_call_args(b1, "set_in", 2)? else {
        return None;
    };
    let [Expr::Symbol(x2), r2] = func_call_args(b2, "set_in", 2)? else {
        return None;
    };
    func_call_args(r1, "set_R", 1)?;
    func_call_args(r2, "set_R", 1)?;
    (x1 == x2).then(|| (x1.clone(), p1, p2))
}

fn eval_set_inter_empty(
    f0: &MultiPoly,
    f1: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    pop: RelOp,
) -> Option<Vec<Interval>> {
    let crit = set_inter_crits(f0, f1, x, param, lo, hi)?;
    let probes = surd_cell_samples(&crit)?;
    let check = |pv: &QuadSurd| set_inter_empty_at(f0, f1, x, param, lo, hi, pop, pv);
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn set_inter_crits(
    f0: &MultiPoly,
    f1: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
) -> Option<Vec<QuadSurd>> {
    let mut crit_polys = Vec::new();
    for f in [f0, f1] {
        for xv in [lo, hi] {
            crit_polys.push(mp_to_uni(
                &f.substitute_var(x, &MultiPoly::constant(xv.clone())).ok()?,
                param,
            )?);
        }
        if f.degree_in(x) == 2 {
            let cs = f.coeffs_in(x);
            let a = mp_to_uni(cs.get(&2)?, param)?;
            let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
            let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
            crit_polys.push(
                b.checked_mul(&b)
                    .ok()?
                    .checked_sub(
                        &a.checked_mul(&c)
                            .ok()?
                            .checked_scale(&Rat::from_i64(4))
                            .ok()?,
                    )
                    .ok()?,
            );
        }
    }
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_uni_roots(cp)?);
    }
    sort_surds(crit)
}

#[allow(clippy::too_many_arguments)]
fn set_inter_empty_at(
    f0: &MultiPoly,
    f1: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    pop: RelOp,
    pv: &QuadSurd,
) -> Option<bool> {
    let (u0, u1) = (
        sub_param_to_uni(f0, param, pv, x)?,
        sub_param_to_uni(f1, param, pv, x)?,
    );
    let (ls, hs) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut xcs = vec![ls.clone(), hs.clone()];
    for r in certified_uni_roots(&u0)?
        .into_iter()
        .chain(certified_uni_roots(&u1)?)
    {
        if r.cmp_real(&ls).ok()? == Ordering::Greater && r.cmp_real(&hs).ok()? == Ordering::Less {
            xcs.push(r);
        }
    }
    let xcs = sort_surds(xcs)?;
    let holds = |xv: &QuadSurd| -> Option<bool> {
        let v = u0
            .eval_surd(xv)
            .ok()?
            .checked_mul(&u1.eval_surd(xv).ok()?)
            .ok()?;
        Some(rel_holds(pop, v.sign_real().ok()?))
    };
    if xcs.iter().any(|pt| holds(pt) == Some(true)) {
        return Some(false);
    }
    for pair in xcs.windows(2) {
        if holds(&between_rat(&pair[0], &pair[1])?)? {
            return Some(false);
        }
    }
    Some(true)
}
