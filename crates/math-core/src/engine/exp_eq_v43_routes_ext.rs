//! Factorable mixed poly-exp and grouped two-base routes for `exp_eq_v43`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, Constraint, Expr, Opts, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::exp_eq_v43_helpers::{affine_expr, base_primes, flatten_add_signed, flatten_mul};
use super::super::exp_subst_common::{
    eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::poly_extract::rat_expr;
use super::{routes, try_pv_subst};

pub(super) fn try_factorable(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    opts: &Opts,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let mut raw = Vec::new();
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    let mut groups: BTreeMap<BTreeMap<i64, Expr>, Vec<Expr>> = BTreeMap::new();
    for (scale, term) in raw {
        let (alg, key) = split_alg_exp(&term, scale, var)?;
        groups.entry(key).or_default().push(alg);
    }
    if groups.len() < 2 || !groups.keys().any(|k| !k.is_empty()) {
        return None;
    }
    let (a0_expr, exp_pairs) = factor_group_polys(groups)?;
    let b_terms: Vec<Expr> = exp_pairs
        .iter()
        .map(|(c, k)| {
            let mut fs = vec![rat_expr(c)];
            for (p, e) in k {
                fs.push(Expr::pow(Expr::int(*p), e.clone()));
            }
            if fs.len() == 1 {
                fs.remove(0)
            } else {
                Expr::mul(fs)
            }
        })
        .collect();
    let b_expr = Expr::add(b_terms);
    let mut out = solve_alg_eq(&Expr::rel(RelOp::Eq, a0_expr.clone(), Expr::int(0)), opts)?;
    if let Some(extra) = solve_two_term_exp(&exp_pairs, opts) {
        out.extend(extra);
        return Some((out, vec![Expr::int(3), a0_expr, b_expr]));
    }
    let (br, _) = try_pv_subst(&b_expr, &Expr::int(0), var, guards, opts)?;
    out.extend(br);
    Some((out, vec![Expr::int(3), a0_expr, b_expr]))
}

type ExpGroupTerms = Vec<(Rat, BTreeMap<i64, Expr>)>;

fn factor_group_polys(
    groups: BTreeMap<BTreeMap<i64, Expr>, Vec<Expr>>,
) -> Option<(Expr, ExpGroupTerms)> {
    let (mut atoms, mut polys) = (Vec::new(), Vec::new());
    for (k, terms) in groups {
        let sum = if terms.len() == 1 {
            terms.into_iter().next()?
        } else {
            Expr::add(terms)
        };
        let mp = MultiPoly::from_expr(&abstract_nonpoly(&sum, &mut atoms)).ok()??;
        if !mp.is_zero() {
            polys.push((k, sum, mp));
        }
    }
    if polys.len() < 2 || polys[0].2.as_constant().is_some() {
        return None;
    }
    let (a0_expr, a0_mp) = (polys[0].1.clone(), polys[0].2.clone());
    let (lm, lc) = a0_mp.terms().iter().next()?;
    let mut exp_pairs = Vec::new();
    for (k, _, mp) in &polys {
        let ratio = mp.terms().get(lm)?.checked_div(lc).ok()?;
        if a0_mp.checked_scale(&ratio).ok()? != *mp {
            return None;
        }
        exp_pairs.push((ratio, k.clone()));
    }
    Some((a0_expr, exp_pairs))
}

fn solve_two_term_exp(exp_pairs: &[(Rat, BTreeMap<i64, Expr>)], opts: &Opts) -> Option<Vec<Expr>> {
    let [(c1, k1), (c2, k2)] = exp_pairs else {
        return None;
    };
    if k1.len() != 1 || k2.len() != 1 {
        return None;
    }
    let ((&p1, e1), (&p2, e2)) = (k1.iter().next()?, k2.iter().next()?);
    let ratio = c2.neg_val().checked_div(c1).ok()?;
    if p1 != p2 || !ratio.is_positive() {
        return None;
    }
    let k = vec_ratio(&rat_prime_vec(&ratio)?, &BTreeMap::from([(p1, Rat::one())]))?;
    let eq = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            e1.clone(),
            Expr::mul(vec![Expr::int(-1), e2.clone()]),
            rat_expr(&k.neg_val()),
        ]),
        Expr::int(0),
    );
    solve_alg_eq(&eq, opts)
}

fn solve_alg_eq(eq: &Expr, opts: &Opts) -> Option<Vec<Expr>> {
    let (sol, _) = super::super::api::solve_with_report(eq, opts).ok()?;
    match sol.answer {
        Answer::RootSet { roots, .. } => Some(roots.into_iter().map(|r| r.expr).collect()),
        Answer::NoSolution { .. } => Some(Vec::new()),
        _ => None,
    }
}

fn split_pow_factor(
    b: &Expr,
    e: &Expr,
    var: &SymbolId,
    coeff: &mut Rat,
    key: &mut BTreeMap<i64, Vec<Expr>>,
) -> Option<()> {
    let bp = base_primes(b)?;
    let c = canon(e).ok()?;
    let (mut sh, mut vs) = (Rat::zero(), Vec::new());
    for it in match &c {
        Expr::Add(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    } {
        if let Some(r) = eval_const_rat(it) {
            sh = sh.checked_add(&r).ok()?;
        } else if it.free_symbols().contains(var) {
            vs.push(it.clone());
        } else {
            return None;
        }
    }
    if !sh.is_zero() {
        *coeff = coeff
            .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &sh)?)?)
            .ok()?;
    }
    let ve = match vs.len() {
        0 => Expr::int(0),
        1 => vs.remove(0),
        _ => Expr::add(vs),
    };
    for (p, m) in bp {
        key.entry(p)
            .or_default()
            .push(affine_expr(&Rat::zero(), &m, ve.clone()));
    }
    Some(())
}

fn split_alg_exp(term: &Expr, scale: Rat, var: &SymbolId) -> Option<(Expr, BTreeMap<i64, Expr>)> {
    let (mut coeff, mut alg, mut key): (Rat, Vec<Expr>, BTreeMap<i64, Vec<Expr>>) =
        (scale, Vec::new(), BTreeMap::new());
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    for f in fs {
        if let Some(r) = eval_const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && b.free_symbols().is_empty()
        {
            split_pow_factor(b, e, var, &mut coeff, &mut key)?;
        } else {
            alg.push(f.clone());
        }
    }
    let norm = key
        .into_iter()
        .map(|(p, ts)| {
            let sum = if ts.len() == 1 {
                ts.into_iter().next()?
            } else {
                Expr::add(ts)
            };
            Some((p, canon(&sum).ok()?))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    alg.insert(0, rat_expr(&coeff));
    Some((
        if alg.len() == 1 {
            alg.remove(0)
        } else {
            Expr::mul(alg)
        },
        norm,
    ))
}

fn abstract_nonpoly(e: &Expr, atoms: &mut Vec<Expr>) -> Expr {
    match e {
        Expr::Func(_, _) => {
            let idx = atoms.iter().position(|p| p == e).unwrap_or_else(|| {
                atoms.push(e.clone());
                atoms.len() - 1
            });
            Expr::Symbol(SymbolId::new(format!("#a{idx}")))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| abstract_nonpoly(x, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| abstract_nonpoly(x, atoms)).collect()),
        Expr::Pow(b, exp) => Expr::pow(abstract_nonpoly(b, atoms), abstract_nonpoly(exp, atoms)),
        _ => e.clone(),
    }
}

fn collect_two_base_groups(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<(i64, UniPoly, Rat)>> {
    let mut raw = Vec::new();
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    let mut groups: Vec<(i64, UniPoly, Rat)> = Vec::new();
    for (s, term) in raw {
        let (mut c, pow) = routes::extract_scaled_pow(&term, s, var)?;
        let (base, exp) = pow?;
        let bp = base_primes(base)?;
        let (&p, m) = (bp.len() == 1).then(|| bp.iter().next()).flatten()?;
        let poly = UniPoly::from_expr(exp, var).ok()??;
        if !(1..=2).contains(&poly.degree()?) {
            return None;
        }
        let sh = poly.coeff(0);
        if !sh.is_zero() {
            c = c
                .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &sh)?)?)
                .ok()?;
        }
        let u = poly
            .checked_sub(&UniPoly::constant(sh))
            .ok()?
            .checked_scale(m)
            .ok()?;
        if let Some(e) = groups.iter_mut().find(|(gp, gu, _)| *gp == p && *gu == u) {
            e.2 = e.2.checked_add(&c).ok()?;
        } else {
            groups.push((p, u, c));
        }
    }
    groups.retain(|(_, _, c)| !c.is_zero());
    Some(groups)
}

pub(super) fn try_two_base_grouped(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let groups = collect_two_base_groups(left, right, var)?;
    let [(p1, u1, c1), (p2, u2, c2)] = groups.as_slice() else {
        return None;
    };
    let ratio = c2.neg_val().checked_div(c1).ok()?;
    let vr = (*p1 != *p2 && ratio.is_positive())
        .then(|| rat_prime_vec(&ratio))
        .flatten()?;
    if vr.keys().any(|k| *k != *p1 && *k != *p2) {
        return None;
    }
    let a = u1
        .checked_sub(&UniPoly::constant(
            vr.get(p1).cloned().unwrap_or_else(Rat::zero),
        ))
        .ok()?;
    let b = u2
        .checked_add(&UniPoly::constant(
            vr.get(p2).cloned().unwrap_or_else(Rat::zero),
        ))
        .ok()?;
    let g = a.checked_gcd(&b).ok()?;
    let (a1, b1) = (a.checked_div_rem(&g).ok()?.0, b.checked_div_rem(&g).ok()?.0);
    if a1.degree().unwrap_or(0) > 1 || b1.degree().unwrap_or(0) > 1 {
        return None;
    }
    let mut out: Vec<Expr> = super::super::ineq_roots::roots_of(&g)
        .ok()?
        .into_iter()
        .map(|s| s.to_expr())
        .collect();
    let (aa1, aa0, bb1, bb0) = (a1.coeff(1), a1.coeff(0), b1.coeff(1), b1.coeff(0));
    if aa1.is_zero() && !bb1.is_zero() {
        let inv = bb1.checked_recip().ok()?;
        out.push(affine_expr(
            &bb0.neg_val().checked_mul(&inv).ok()?,
            &aa0.checked_mul(&inv).ok()?,
            Expr::log(Expr::int(*p1), Expr::int(*p2)),
        ));
    } else if bb1.is_zero() && !aa1.is_zero() {
        let inv = aa1.checked_recip().ok()?;
        out.push(affine_expr(
            &aa0.neg_val().checked_mul(&inv).ok()?,
            &bb0.checked_mul(&inv).ok()?,
            Expr::log(Expr::int(*p2), Expr::int(*p1)),
        ));
    } else {
        return None;
    }
    Some((out, vec![Expr::int(4)]))
}
