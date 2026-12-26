//! Independent TCB verifier for v4.3.0 exponential equations (homogeneous, rational,
//! conjugate-surd, factorable poly-exp, grouped two-base, and monotone-bound no-solution).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, Step, StepKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{
    add_scaled_vec, eval_const_exp_rat, flatten_mul_expr, rat_expr, scale_vec, vec_to_const_rat,
};
use super::obligations::VerificationContext;
use super::{domain_check, eval, exact_eval, rational_eval};

#[path = "exp_eq_v43_verify_ext.rs"]
mod ext;
#[path = "exp_eq_v43_verify_ext2.rs"]
mod ext2;
#[path = "exp_eq_v43_verify_routes.rs"]
mod routes;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;
pub(super) type PvPoly = BTreeMap<PrimeVec, Rat>;
pub(super) type PvFrac = (PvPoly, PvPoly);

const MAX_TERMS: usize = 32;

#[derive(Clone)]
pub(super) enum Slot {
    Poly(UniPoly),
    Rat(UniPoly, UniPoly),
    Opaque(Expr),
}

pub(super) struct PvState<'a> {
    pub(super) var: &'a SymbolId,
    pub(super) delta: &'a Rat,
    pub(super) slot: Option<Slot>,
    pub(super) dens: Vec<PvPoly>,
}

/// Verifies `RootIsolation` or `NoSolutionProof` conclusion steps produced by `exp_eq_v43`.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
    {
        return false;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let syms = ctx.original_problem.free_symbols();
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return false;
    };
    let raw = match step
        .args
        .first()
        .and_then(|e| exact_eval::as_int(e)?.to_i64())
    {
        Some(1) => {
            let d = step
                .args
                .get(1)
                .and_then(|e| eval_const_exp_rat(e, 0))
                .unwrap_or_else(Rat::zero);
            routes::derive_top_frac(left, right, &var, &d)
                .or_else(|| routes::derive_abs_or_pv(left, right, &var, &d))
        }
        Some(2) => step
            .args
            .get(1)
            .and_then(|a| ext::derive_surd_base(left, right, &var, a)),
        Some(3) => step
            .args
            .get(1)
            .zip(step.args.get(2))
            .and_then(|(a, b)| ext2::derive_factorable(left, right, &var, a, b)),
        Some(4) => ext2::derive_two_base(left, right, &var),
        _ => None,
    };
    let Some(raw) = raw else {
        return false;
    };
    verify_answer(ctx, &var, raw)
}

fn verify_answer(ctx: &VerificationContext<'_>, var: &SymbolId, raw: Vec<Expr>) -> bool {
    let mut expected = Vec::new();
    for r in raw {
        let ok = exact_eval::constant_expr_value(&r).is_none_or(|pt| {
            domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, &pt)
                .is_none()
        });
        if ok && !expected.iter().any(|prev| eq_root(prev, &r)) {
            expected.push(r);
        }
    }
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if !expected.is_empty()
            && roots.len() == expected.len()
            && roots.iter().all(|r| r.multiplicity == 1) =>
        {
            for r in roots {
                let Some(pos) = expected.iter().position(|e| eq_root(&r.expr, e)) else {
                    return false;
                };
                expected.remove(pos);
            }
            expected.is_empty()
        }
        _ => false,
    }
}

fn eq_root(a: &Expr, b: &Expr) -> bool {
    a == b
        || eval::eval_diff_is_zero(a, b)
        || exact_eval::constant_expr_value(a)
            .zip(exact_eval::constant_expr_value(b))
            .is_some_and(|(x, y)| x == y)
}

pub(super) fn pv_add(a: &PvPoly, b: &PvPoly, s: &Rat) -> Option<PvPoly> {
    let mut out = a.clone();
    for (k, v) in b {
        let n = out
            .get(k)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(&v.checked_mul(s).ok()?)
            .ok()?;
        if n.is_zero() {
            out.remove(k);
        } else {
            out.insert(k.clone(), n);
        }
    }
    (out.len() <= MAX_TERMS).then_some(out)
}

pub(super) fn pv_mul(a: &PvPoly, b: &PvPoly) -> Option<PvPoly> {
    let mut out: PvPoly = BTreeMap::new();
    for (ka, va) in a {
        for (kb, vb) in b {
            let mut key = ka.clone();
            add_scaled_vec(&mut key, kb, &Rat::one())?;
            let n = out
                .get(&key)
                .cloned()
                .unwrap_or_else(Rat::zero)
                .checked_add(&va.checked_mul(vb).ok()?)
                .ok()?;
            if n.is_zero() {
                out.remove(&key);
            } else {
                out.insert(key, n);
            }
            if out.len() > MAX_TERMS {
                return None;
            }
        }
    }
    Some(out)
}

pub(super) fn pv_fadd((n1, d1): &PvFrac, (n2, d2): &PvFrac, sign: i64) -> Option<PvFrac> {
    let s = Rat::from_i64(sign);
    if d1 == d2 {
        return Some((pv_add(n1, n2, &s)?, d1.clone()));
    }
    Some((
        pv_add(&pv_mul(n1, d2)?, &pv_mul(n2, d1)?, &s)?,
        pv_mul(d1, d2)?,
    ))
}

pub(super) fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x > 0).then(|| (a / x).checked_mul(b)).flatten()
}

pub(super) fn pv_gt_one(v: &PrimeVec) -> Option<bool> {
    if v.is_empty() {
        return Some(false);
    }
    let l = v.values().try_fold(1i64, |a, r| {
        lcm_i64(a, r.denom().to_i64()?).filter(|&k| k <= 24)
    })?;
    Some(vec_to_const_rat(&scale_vec(v, &Rat::from_i64(l))?)? > Rat::one())
}

pub(super) fn affine_expr(c0: &Rat, c1: &Rat, e: Expr) -> Expr {
    let s = if c1.is_one() {
        e
    } else {
        Expr::mul(vec![rat_expr(c1), e])
    };
    if c0.is_zero() {
        s
    } else {
        Expr::add(vec![rat_expr(c0), s])
    }
}

pub(super) fn entries_to_unipoly(entries: &[(i64, Rat)]) -> Option<UniPoly> {
    let (lo, hi) = entries
        .iter()
        .fold((0i64, 0i64), |(a, b), (d, _)| (a.min(*d), b.max(*d)));
    let span = usize::try_from(hi - lo)
        .ok()
        .filter(|&s| (1..=6).contains(&s))?;
    let mut cs = vec![Rat::zero(); span + 1];
    for (d, c) in entries {
        let i = usize::try_from(*d - lo).ok()?;
        cs[i] = cs[i].checked_add(c).ok()?;
    }
    UniPoly::from_coeffs(cs).ok()
}

pub(super) fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, out)),
        o => out.push(o),
    }
}

fn subst_sqrt_var(e: &Expr, var: &SymbolId, sym: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if matches!(a.as_slice(), [Expr::Symbol(s)] if s == var) => {
            Expr::Symbol(sym.clone())
        }
        Expr::Symbol(s) if s == var => Expr::pow(Expr::Symbol(sym.clone()), Expr::int(2)),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| subst_sqrt_var(x, var, sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| subst_sqrt_var(x, var, sym)).collect()),
        Expr::Pow(b, p) => Expr::pow(subst_sqrt_var(b, var, sym), p.as_ref().clone()),
        _ => e.clone(),
    }
}

fn simplify_sqrt_quot(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut den, mut nums) = (None, Vec::new());
    for it in items {
        if let Expr::Pow(b, e) = it
            && eval_const_exp_rat(e, 0) == Some(Rat::from_i64(-1))
            && den.is_none()
        {
            den = Some(b.as_ref());
        } else {
            nums.push(it.clone());
        }
    }
    let (sym, num_e) = (
        SymbolId::new("#s"),
        if nums.len() == 1 {
            nums.remove(0)
        } else {
            Expr::mul(nums)
        },
    );
    let np = UniPoly::from_expr(&subst_sqrt_var(&num_e, var, &sym), &sym).ok()??;
    let dp = UniPoly::from_expr(&subst_sqrt_var(den?, var, &sym), &sym).ok()??;
    let (q, r) = (dp.degree() == Some(1))
        .then(|| np.checked_div_rem(&dp).ok())
        .flatten()?;
    (r.is_zero() && q.degree() == Some(1)).then(|| {
        affine_expr(
            &q.coeff(0),
            &q.coeff(1),
            Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(var.clone())]),
        )
    })
}

pub(super) fn align_exp(raw: &Expr, var: &SymbolId, slot: &mut Option<Slot>) -> Option<(Rat, Rat)> {
    let exp = simplify_sqrt_quot(raw, var).unwrap_or_else(|| raw.clone());
    if let Some(r) = eval_const_exp_rat(&exp, 0) {
        return Some((Rat::zero(), r));
    }
    if let Ok(Some(poly)) = UniPoly::from_expr(&exp, var)
        && let Some(deg) = poly.degree().filter(|&d| d >= 1)
    {
        let (sh, lead) = (poly.coeff(0), poly.leading_coeff()?.clone());
        let mut cs = vec![Rat::zero(); deg + 1];
        for (i, s) in cs.iter_mut().enumerate().skip(1) {
            *s = poly.coeff(i).checked_div(&lead).ok()?;
        }
        let norm = UniPoly::from_coeffs(cs).ok()?;
        return match slot {
            Some(Slot::Poly(p)) if *p == norm => Some((lead, sh)),
            None => {
                *slot = Some(Slot::Poly(norm));
                Some((lead, sh))
            }
            _ => None,
        };
    }
    if let Some((n, d)) = rational_eval::univariate_fraction(&exp, &Expr::int(0), var)
        && d.degree().is_some_and(|k| k >= 1)
    {
        return align_rat_exp(n, d, slot);
    }
    let (sl, core, sh) = split_opaque_exp(&exp, var)?;
    match slot {
        Some(Slot::Opaque(prev)) if opaque_diff_is_zero(prev, &core) => Some((sl, sh)),
        None => {
            *slot = Some(Slot::Opaque(core));
            Some((sl, sh))
        }
        _ => None,
    }
}

fn align_rat_exp(n: UniPoly, d: UniPoly, slot: &mut Option<Slot>) -> Option<(Rat, Rat)> {
    let g = n.checked_gcd(&d).ok()?;
    let (rn, rd) = (n.checked_div_rem(&g).ok()?.0, d.checked_div_rem(&g).ok()?.0);
    let inv = rd.leading_coeff()?.checked_recip().ok()?;
    let (rn, rd) = (rn.checked_scale(&inv).ok()?, rd.checked_scale(&inv).ok()?);
    match slot {
        None => {
            *slot = Some(Slot::Rat(rn, rd));
            Some((Rat::one(), Rat::zero()))
        }
        Some(Slot::Rat(pn, pd)) if *pd == rd => {
            let ((q0, r0), (q1, r1)) =
                (pn.checked_div_rem(pd).ok()?, rn.checked_div_rem(&rd).ok()?);
            let sl = (r0.degree()? == r1.degree()?)
                .then(|| r1.leading_coeff()?.checked_div(r0.leading_coeff()?).ok())
                .flatten()?;
            if r0.checked_scale(&sl).ok()? != r1 {
                return None;
            }
            let dq = q1.checked_sub(&q0.checked_scale(&sl).ok()?).ok()?;
            dq.degree()
                .is_none_or(|k| k == 0)
                .then(|| (sl, dq.coeff(0)))
        }
        _ => None,
    }
}

pub(super) fn split_opaque_exp(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Rat)> {
    let (mut flat, mut sh, mut vs) = (Vec::new(), Rat::zero(), Vec::new());
    flatten_add(expr, &mut flat);
    for it in flat {
        if let Some(r) = eval_const_exp_rat(it, 0) {
            sh = sh.checked_add(&r).ok()?;
        } else if it.free_symbols().contains(var) {
            vs.push(it.clone());
        } else {
            return None;
        }
    }
    let ce = match vs.len() {
        0 => return Some((Rat::zero(), Expr::int(0), sh)),
        1 => vs.remove(0),
        _ => Expr::add(vs),
    };
    let (mut fs, mut sl, mut rest) = (Vec::new(), Rat::one(), Vec::new());
    flatten_mul_expr(&ce, &mut fs);
    for f in fs {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            sl = sl.checked_mul(&r).ok()?;
        } else {
            rest.push(f);
        }
    }
    Some((
        sl,
        match rest.len() {
            0 => return None,
            1 => rest.remove(0),
            _ => Expr::mul(rest),
        },
        sh,
    ))
}
