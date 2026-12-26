//! Independent TCB verifier for 2-radical, power-radical, and fractional-power
//! 2-atom substitution systems (`sys_v43_rad_two_atom`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, StepDetail, SubProofRole, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, exact_nth_root_rat};
use super::eval_v::{Tuple, cmp_real_exact, diff_expr, rat_expr, real_vars_tcb, tuple_valid};
use super::match_v::{eq_rows_equiv, extract_answer_tuples, verify_expected_tuples};
use super::rad_sym_v::poly_affine_tcb;

/// Verifies `sys_v43_rad_two_atom`: checks `(au, av) -> (u, v)` rewrite against
/// the verified `SubProof` and independently inverts every `(u, v)` tuple.
pub(super) fn verify_rad_two_atom(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[Expr],
) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2
        || vars.len() != 2
        || ctx.target_vars != vars.as_slice()
        || step.args.len() != 2
    {
        return false;
    }
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return false;
    };
    let Expr::System(uv_rows) = &proof.problem else {
        return false;
    };
    if uv_rows.len() != 2
        || proof.target_vars.len() != 2
        || proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
    {
        return false;
    }
    let (au, av) = (&step.args[0], &step.args[1]);
    let (u, v) = (&proof.target_vars[0], &proof.target_vars[1]);
    for (orig, uv_r) in items.iter().zip(uv_rows.iter()) {
        let Some(rw) = rewrite_rad_pair_tcb(orig, au, av, u, v) else {
            return false;
        };
        if !eq_rows_equiv(&rw, uv_r) {
            return false;
        }
    }
    let Some(uv_ts) = extract_answer_tuples(&proof.answer, &[u.clone(), v.clone()]) else {
        return false;
    };
    let mut expected = Vec::new();
    for t in &uv_ts {
        let (Some(uval), Some(vval)) = (t.get(u), t.get(v)) else {
            return false;
        };
        let Some(lifted) = invert_two_rad_pair_tcb(au, av, uval, vval, &vars) else {
            return false;
        };
        for xy in lifted {
            if tuple_valid(ctx.original_problem, items, &xy) {
                expected.push(xy);
            }
        }
    }
    verify_expected_tuples(ctx, &vars, expected)
}

fn rewrite_rad_pair_tcb(
    row: &Expr,
    au: &Expr,
    av: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let nl = rewrite_rad_expr_tcb(l, au, av, u, v)?;
    let nr = rewrite_rad_expr_tcb(r, au, av, u, v)?;
    if nl
        .free_symbols()
        .iter()
        .chain(nr.free_symbols().iter())
        .all(|s| s == u || s == v)
    {
        return Some(Expr::rel(RelOp::Eq, nl, nr));
    }
    let (Expr::Func(FuncKind::Sqrt, xu), Expr::Func(FuncKind::Sqrt, xv)) = (au, av) else {
        return None;
    };
    if xu.len() != 1 || xv.len() != 1 {
        return None;
    }
    let prod = MultiPoly::from_expr(&xu[0])
        .ok()??
        .checked_mul(&MultiPoly::from_expr(&xv[0]).ok()??)
        .ok()?;
    let dp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let (scale, shift) = poly_affine_tcb(&dp, &prod)?;
    let u2v2 = Expr::mul(vec![
        rat_expr(&scale),
        Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)),
        Expr::pow(Expr::Symbol(v.clone()), Expr::int(2)),
    ]);
    Some(Expr::rel(
        RelOp::Eq,
        Expr::add(vec![u2v2, rat_expr(&shift)]),
        Expr::int(0),
    ))
}

fn rewrite_rad_expr_tcb(
    e: &Expr,
    au: &Expr,
    av: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if e == au {
        return Some(Expr::Symbol(u.clone()));
    }
    if e == av {
        return Some(Expr::Symbol(v.clone()));
    }
    for (atom, sym) in [(au, u), (av, v)] {
        if let Some(pw) = match_rad_pow_tcb(e, atom, sym) {
            return Some(pw);
        }
    }
    match e {
        Expr::Add(xs) => xs
            .iter()
            .map(|c| rewrite_rad_expr_tcb(c, au, av, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|c| rewrite_rad_expr_tcb(c, au, av, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rewrite_rad_expr_tcb(b, au, av, u, v)?,
            rewrite_rad_expr_tcb(ex, au, av, u, v)?,
        )),
        _ => Some(e.clone()),
    }
}

fn match_rad_pow_tcb(e: &Expr, atom: &Expr, sym: &SymbolId) -> Option<Expr> {
    match atom {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 && *e == xs[0] => {
            Some(Expr::pow(Expr::Symbol(sym.clone()), Expr::int(2)))
        }
        Expr::Pow(b, aexp) => {
            let ar = exact_eval::constant_rational(aexp)?;
            if *e == **b {
                let inv = ar.checked_recip().ok()?;
                let k = inv.is_integer().then(|| inv.numer().to_i64()).flatten()?;
                return (1..=6)
                    .contains(&k)
                    .then(|| Expr::pow(Expr::Symbol(sym.clone()), Expr::int(k)));
            }
            if let Expr::Pow(eb, eexp) = e
                && eb == b
                && let Some(q) = exact_eval::constant_rational(eexp)?.checked_div(&ar).ok()
                && let Some(k) = q.is_integer().then(|| q.numer().to_i64()).flatten()
                && (1..=6).contains(&k)
            {
                return Some(Expr::pow(Expr::Symbol(sym.clone()), Expr::int(k)));
            }
            None
        }
        _ => None,
    }
}

fn invert_two_rad_pair_tcb(
    au: &Expr,
    av: &Expr,
    uv: &Expr,
    vv: &Expr,
    vars: &[SymbolId],
) -> Option<Vec<Tuple>> {
    if let (Expr::Func(FuncKind::Sqrt, xu), Expr::Func(FuncKind::Sqrt, xv)) = (au, av)
        && xu.len() == 1
        && xv.len() == 1
        && let Some(res) = invert_coupled_linear_sqrts(&xu[0], &xv[0], uv, vv, vars)
    {
        return Some(res);
    }
    let (v0, xs0) = invert_single_var_rad_tcb(au, uv)?;
    let (v1, xs1) = invert_single_var_rad_tcb(av, vv)?;
    if v0 == v1 || !vars.contains(&v0) || !vars.contains(&v1) {
        return None;
    }
    let mut out = Vec::new();
    for x0 in &xs0 {
        for x1 in &xs1 {
            out.push(BTreeMap::from([
                (v0.clone(), x0.clone()),
                (v1.clone(), x1.clone()),
            ]));
        }
    }
    Some(out)
}

fn invert_coupled_linear_sqrts(
    r0: &Expr,
    r1: &Expr,
    uv: &Expr,
    vv: &Expr,
    vars: &[SymbolId],
) -> Option<Vec<Tuple>> {
    let (x, y) = (&vars[0], &vars[1]);
    let (a1, b1, c1) = affine_2var_coeffs(r0, x, y)?;
    let (a2, b2, c2) = affine_2var_coeffs(r1, x, y)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let (su, sv) = (
        cmp_real_exact(uv, &Expr::int(0))?,
        cmp_real_exact(vv, &Expr::int(0))?,
    );
    if su == Ordering::Less || sv == Ordering::Less {
        return Some(Vec::new());
    }
    let rhs1 = Expr::add(vec![
        Expr::pow(uv.clone(), Expr::int(2)),
        rat_expr(&c1.neg_val()),
    ]);
    let rhs2 = Expr::add(vec![
        Expr::pow(vv.clone(), Expr::int(2)),
        rat_expr(&c2.neg_val()),
    ]);
    let inv = det.checked_recip().ok()?;
    let xv = Expr::mul(vec![
        rat_expr(&inv),
        Expr::add(vec![
            Expr::mul(vec![rat_expr(&b2), rhs1.clone()]),
            Expr::mul(vec![rat_expr(&b1.neg_val()), rhs2.clone()]),
        ]),
    ]);
    let yv = Expr::mul(vec![
        rat_expr(&inv),
        Expr::add(vec![
            Expr::mul(vec![rat_expr(&a1), rhs2]),
            Expr::mul(vec![rat_expr(&a2.neg_val()), rhs1]),
        ]),
    ]);
    Some(vec![BTreeMap::from([(x.clone(), xv), (y.clone(), yv)])])
}

fn affine_2var_coeffs(e: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let p = MultiPoly::from_expr(e).ok()??;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (mono, coeff) in p.terms() {
        match mono.values().copied().sum::<u32>() {
            0 => c = c.checked_add(coeff).ok()?,
            1 if mono.get(x) == Some(&1) => a = a.checked_add(coeff).ok()?,
            1 if mono.get(y) == Some(&1) => b = b.checked_add(coeff).ok()?,
            _ => return None,
        }
    }
    Some((a, b, c))
}

fn invert_single_var_rad_tcb(atom: &Expr, val: &Expr) -> Option<(SymbolId, Vec<Expr>)> {
    match atom {
        Expr::Symbol(s) => Some((s.clone(), vec![val.clone()])),
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => {
            let syms: Vec<SymbolId> = xs[0].free_symbols().into_iter().collect();
            let v = (syms.len() == 1).then(|| syms[0].clone())?;
            let p = MultiPoly::from_expr(&xs[0]).ok()??;
            let cs = p.coeffs_in(&v);
            if cs.keys().any(|&d| d > 1) {
                return None;
            }
            let a = cs.get(&1)?.as_constant()?;
            let b = cs
                .get(&0)
                .and_then(MultiPoly::as_constant)
                .cloned()
                .unwrap_or_else(Rat::zero);
            if cmp_real_exact(val, &Expr::int(0))? == Ordering::Less {
                return Some((v, Vec::new()));
            }
            let rhs = Expr::mul(vec![
                rat_expr(&a.checked_recip().ok()?),
                Expr::add(vec![
                    Expr::pow(val.clone(), Expr::int(2)),
                    rat_expr(&b.neg_val()),
                ]),
            ]);
            Some((v, vec![rhs]))
        }
        Expr::Pow(b, exp) => invert_pow_atom_tcb(b, exp, val),
        _ => None,
    }
}

fn invert_pow_atom_tcb(b: &Expr, exp: &Expr, val: &Expr) -> Option<(SymbolId, Vec<Expr>)> {
    let Expr::Symbol(s) = b else { return None };
    let er = exact_eval::constant_rational(exp)?;
    if er.is_integer() {
        let k = u32::try_from(er.numer().to_i64()?).ok()?;
        if !(2..=6).contains(&k) {
            return None;
        }
        let ord = cmp_real_exact(val, &Expr::int(0))?;
        if k % 2 == 0 {
            return match ord {
                Ordering::Less => Some((s.clone(), Vec::new())),
                Ordering::Equal => Some((s.clone(), vec![Expr::int(0)])),
                Ordering::Greater => {
                    let pos = exact_eval::constant_rational(val)
                        .and_then(|vr| exact_nth_root_rat(&vr, k))
                        .map(|r| rat_expr(&r))
                        .unwrap_or_else(|| Expr::root(Expr::int(i64::from(k)), val.clone()));
                    let neg = Expr::mul(vec![Expr::int(-1), pos.clone()]);
                    Some((s.clone(), vec![pos, neg]))
                }
            };
        }
        let root = exact_eval::constant_rational(val)
            .and_then(|vr| {
                if vr.is_negative() {
                    exact_nth_root_rat(&vr.neg_val(), k).map(|r| rat_expr(&r.neg_val()))
                } else {
                    exact_nth_root_rat(&vr, k).map(|r| rat_expr(&r))
                }
            })
            .unwrap_or_else(|| Expr::root(Expr::int(i64::from(k)), val.clone()));
        return Some((s.clone(), vec![root]));
    }
    let d = er.denom().to_i64()?;
    if !er.numer().is_one() || !(2..=4).contains(&d) {
        return None;
    }
    if d % 2 == 0 && cmp_real_exact(val, &Expr::int(0))? == Ordering::Less {
        return Some((s.clone(), Vec::new()));
    }
    Some((s.clone(), vec![Expr::pow(val.clone(), Expr::int(d))]))
}
