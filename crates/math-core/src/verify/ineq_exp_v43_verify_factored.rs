//! Factorable mixed poly-exp verification for `ineq_exp_v43_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use super::super::exp_subst_eval::{
    add_scaled_vec, eval_const_exp_rat, flatten_mul_expr, rat_expr, vec_ratio,
};
use super::super::ineq_exp_subst_parse::{PrimeVec, has_var_exp};
use super::super::ineq_varbase_verify::{flip_op, poly_pow};
use super::super::ineq_verify::holds;
use super::super::interval_scan::{cell_samples, sorted_critical};
use super::{
    FactoredModel, MixedPt, ReqGuards, build_intervals, cert_roots, collect_affine_vecs, int_exp,
    parse_affine_pow, rat, root_mult,
};
use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

struct MulAcc {
    pn: UniPoly,
    pd: UniPoly,
    pp: Vec<UniPoly>,
    en: UniPoly,
    ed: UniPoly,
    ep: Vec<UniPoly>,
    neq: Vec<Expr>,
}

fn flatten_mul_pow(expr: &Expr, exp: i64, out: &mut Vec<(Expr, i64)>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul_pow(x, exp, out)),
        Expr::Pow(b, e) if !b.free_symbols().is_empty() => {
            if let Some(k) = int_exp(e)
                && let Some(n) = exp.checked_mul(k)
            {
                flatten_mul_pow(b, n, out);
            } else {
                out.push((expr.clone(), exp));
            }
        }
        _ => out.push((expr.clone(), exp)),
    }
}

fn push_mul_factor(
    f: Expr,
    k: i64,
    var: &SymbolId,
    unit: &PrimeVec,
    acc: &mut MulAcc,
) -> Option<()> {
    let mag = u32::try_from(k.unsigned_abs())
        .ok()
        .filter(|&m| (1..=4).contains(&m))?;
    let zero = Rat::zero();
    if has_var_exp(&f, var) {
        let (fn_p, fd_p) = rat::eval_rat_t(&f, var, unit, &zero, &mut acc.ep, &mut acc.neq)?;
        let (np, dp) = (poly_pow(&fn_p, mag)?, poly_pow(&fd_p, mag)?);
        if k > 0 {
            (acc.en, acc.ed) = (acc.en.checked_mul(&np).ok()?, acc.ed.checked_mul(&dp).ok()?);
        } else if !fn_p.is_zero() {
            acc.ep.push(fn_p);
            acc.neq.push(f);
            (acc.en, acc.ed) = (acc.en.checked_mul(&dp).ok()?, acc.ed.checked_mul(&np).ok()?);
        } else {
            return None;
        }
    } else {
        let p = UniPoly::from_expr(&f, var).ok()??;
        let q = poly_pow(&p, mag)?;
        if k > 0 {
            acc.pn = acc.pn.checked_mul(&q).ok()?;
        } else if !p.is_zero() {
            acc.pp.push(p);
            acc.neq.push(f);
            acc.pd = acc.pd.checked_mul(&q).ok()?;
        } else {
            return None;
        }
    }
    Some(())
}

pub(super) fn extract_factored_mul(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<FactoredModel> {
    let (op, target) = if eval_const_exp_rat(right, 0) == Some(Rat::zero()) {
        (op, left)
    } else if eval_const_exp_rat(left, 0) == Some(Rat::zero()) {
        (flip_op(op), right)
    } else {
        return None;
    };
    let (mut flat, zero, mut vecs) = (Vec::new(), Rat::zero(), Vec::new());
    flatten_mul_pow(target, 1, &mut flat);
    if flat.len() < 2
        || flat
            .iter()
            .any(|(f, _)| has_var_exp(f, var) && !collect_affine_vecs(f, var, &zero, &mut vecs))
    {
        return None;
    }
    let unit = rat::common_unit(&vecs)?;
    let mut acc = MulAcc {
        pn: UniPoly::one(),
        pd: UniPoly::one(),
        pp: Vec::new(),
        en: UniPoly::one(),
        ed: UniPoly::one(),
        ep: Vec::new(),
        neq: Vec::new(),
    };
    for (f, k) in flat {
        push_mul_factor(f, k, var, &unit, &mut acc)?;
    }
    ((acc.pn.degree().unwrap_or(0) >= 1 || acc.pd.degree().unwrap_or(0) >= 1)
        && (acc.en.degree().unwrap_or(0) >= 1 || acc.ed.degree().unwrap_or(0) >= 1))
        .then_some(FactoredModel {
            op,
            p_num: acc.pn,
            p_den: acc.pd,
            p_poles: acc.pp,
            e_num: acc.en,
            e_den: acc.ed,
            e_poles: acc.ep,
            unit,
            shift: zero,
            guards: ReqGuards {
                neq: acc.neq,
                nonneg: Vec::new(),
            },
        })
}

fn collect_sum_groups(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<BTreeMap<PrimeVec, UniPoly>> {
    let (mut raw, zero, mut groups): (_, _, BTreeMap<PrimeVec, UniPoly>) =
        (Vec::new(), Rat::zero(), BTreeMap::new());
    rat::flatten_dist(left, Rat::one(), &mut raw);
    rat::flatten_dist(right, Rat::from_i64(-1), &mut raw);
    for (s, term) in raw {
        let (mut fs, mut p_acc, mut ev, mut c_acc) =
            (Vec::new(), UniPoly::one(), BTreeMap::new(), s);
        flatten_mul_expr(&term, &mut fs);
        for f in fs {
            if let Expr::Pow(b, e) = &f
                && b.free_symbols().is_empty()
                && e.free_symbols().contains(var)
            {
                let (c, v) = parse_affine_pow(b, e, var, &zero)?;
                c_acc = c_acc.checked_mul(&c).ok()?;
                add_scaled_vec(&mut ev, &v, &Rat::one())?;
            } else {
                p_acc = p_acc
                    .checked_mul(&UniPoly::from_expr(&f, var).ok()??)
                    .ok()?;
            }
        }
        let slot = groups.entry(ev).or_insert_with(UniPoly::zero);
        *slot = slot.checked_add(&p_acc.checked_scale(&c_acc).ok()?).ok()?;
    }
    groups.retain(|_, p| !p.is_zero());
    Some(groups)
}

pub(super) fn extract_factored_sum(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<FactoredModel> {
    let groups = collect_sum_groups(left, right, var)?;
    let q = (groups.len() >= 2)
        .then(|| groups.values().next().cloned())
        .flatten()?;
    let ql = q.leading_coeff().filter(|_| q.degree().unwrap_or(0) >= 1)?;
    let terms: Vec<_> = groups
        .iter()
        .map(|(v, p)| {
            let r = p.leading_coeff()?.checked_div(ql).ok()?;
            (q.checked_scale(&r).ok()? == *p).then(|| (v.clone(), r))
        })
        .collect::<Option<_>>()?;
    let (unit, e_num) = rat::prime_terms_to_poly(terms, 4)?;
    Some(FactoredModel {
        op,
        p_num: q,
        p_den: UniPoly::one(),
        p_poles: Vec::new(),
        e_num,
        e_den: UniPoly::one(),
        e_poles: Vec::new(),
        unit,
        shift: Rat::zero(),
        guards: ReqGuards {
            neq: Vec::new(),
            nonneg: Vec::new(),
        },
    })
}

fn collect_exp_pts(
    f: &FactoredModel,
    e_roots: Vec<QuadSurd>,
    pts: &mut Vec<MixedPt>,
) -> Option<()> {
    for r in sorted_critical(e_roots)? {
        let (mn, md) = (root_mult(&f.e_num, &r)?, root_mult(&f.e_den, &r)?);
        let has_pole = f
            .e_poles
            .iter()
            .any(|p| p.eval_surd(&r).is_ok_and(|v| v.is_zero()));
        let (is_pole, e_flip, is_zero) = (
            md > 0 || has_pole,
            (mn + md) % 2 == 1,
            md == 0 && mn > 0 && !has_pole,
        );
        if let Some(k) = rat::surd_pv(&r).and_then(|pv| vec_ratio(&pv, &f.unit)) {
            let x = k.checked_add(&f.shift).ok()?;
            let (surd, log_t) = if f.shift.is_zero() {
                (Some(QuadSurd::from_rat(&x)), None)
            } else {
                (None, Some((r, None)))
            };
            pts.push(MixedPt {
                surd,
                log_t,
                expr: rat_expr(&x),
                is_p: false,
                e_flip,
                is_pole,
                is_zero,
            });
        } else {
            let (lx, ci) = rat::lift_log(&r, &f.unit)?;
            let expr = if f.shift.is_zero() {
                lx
            } else {
                Expr::add(vec![lx, rat_expr(&f.shift)])
            };
            pts.push(MixedPt {
                surd: None,
                log_t: Some((r, ci)),
                expr,
                is_p: false,
                e_flip,
                is_pole,
                is_zero,
            });
        }
    }
    Some(())
}

fn sort_and_merge_pts(mut pts: Vec<MixedPt>) -> Option<Vec<MixedPt>> {
    for i in 1..pts.len() {
        let mut j = i;
        while j > 0 {
            if rat::cmp_pt(&pts[j - 1], &pts[j])? != Ordering::Greater {
                break;
            }
            pts.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut merged: Vec<MixedPt> = Vec::with_capacity(pts.len());
    for pt in pts {
        if let Some(l) = merged.last_mut()
            && rat::cmp_pt(l, &pt) == Some(Ordering::Equal)
        {
            (l.is_p, l.e_flip, l.is_pole, l.is_zero) = (
                l.is_p || pt.is_p,
                l.e_flip ^ pt.e_flip,
                l.is_pole || pt.is_pole,
                l.is_zero || pt.is_zero,
            );
        } else {
            merged.push(pt);
        }
    }
    Some(merged)
}

fn eval_merged_ivs(
    f: &FactoredModel,
    p_crit: &[QuadSurd],
    merged: &[MixedPt],
) -> Option<Vec<Interval>> {
    let p_signs: Vec<Ordering> = cell_samples(p_crit)?
        .iter()
        .map(|s| {
            let (ds, ns) = (
                f.p_den.eval_surd(s).ok()?.sign_real().ok()?,
                f.p_num.eval_surd(s).ok()?.sign_real().ok()?,
            );
            Some(if ds == Ordering::Less {
                ns.reverse()
            } else {
                ns
            })
        })
        .collect::<Option<_>>()?;
    let (ez, en) = (
        f.e_num.is_zero(),
        f.e_num.leading_coeff().is_some_and(Rat::is_negative)
            != f.e_den.leading_coeff().is_some_and(Rat::is_negative),
    );
    let cell_ok: Vec<bool> = (0..=merged.len())
        .map(|i| {
            holds(
                f.op,
                if ez {
                    Ordering::Equal
                } else if (merged[i..].iter().filter(|m| m.e_flip).count() % 2 == 1) ^ en {
                    p_signs[merged[..i].iter().filter(|m| m.is_p).count()].reverse()
                } else {
                    p_signs[merged[..i].iter().filter(|m| m.is_p).count()]
                },
            )
        })
        .collect();
    let pt_ok: Vec<bool> = merged
        .iter()
        .map(|m| !m.is_pole && (m.is_zero || ez) && holds(f.op, Ordering::Equal))
        .collect();
    build_intervals(merged, &cell_ok, &pt_ok)
}

pub(super) fn expected_factored_ivs(f: FactoredModel) -> Option<(Vec<Interval>, ReqGuards)> {
    let (mut p_crit, mut e_roots) = (Vec::new(), Vec::new());
    for p in [&f.p_num, &f.p_den].into_iter().chain(&f.p_poles) {
        p_crit.extend(cert_roots(p, 0)?);
    }
    for p in [&f.e_num, &f.e_den].into_iter().chain(&f.e_poles) {
        e_roots.extend(cert_roots(p, 1)?);
    }
    let (p_crit, mut pts) = (sorted_critical(p_crit)?, Vec::new());
    for s in &p_crit {
        let pole = f.p_den.eval_surd(s).ok()?.is_zero()
            || f.p_poles
                .iter()
                .any(|p| p.eval_surd(s).is_ok_and(|v| v.is_zero()));
        pts.push(MixedPt {
            surd: Some(s.clone()),
            log_t: None,
            expr: s.to_expr(),
            is_p: true,
            e_flip: false,
            is_pole: pole,
            is_zero: !pole && f.p_num.eval_surd(s).ok()?.is_zero(),
        });
    }
    collect_exp_pts(&f, e_roots, &mut pts)?;
    let merged = sort_and_merge_pts(pts)?;
    Some((eval_merged_ivs(&f, &p_crit, &merged)?, f.guards))
}
