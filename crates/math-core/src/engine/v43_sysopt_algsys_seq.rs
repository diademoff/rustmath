//! Sequential / ratio / progression / Vieta-secant algebraic systems (A3):
//! homogeneous-ratio rational (`[10]`), finite GP (`[14]`), 4-var Vieta-power (`[180]`),
//! infinite GP (`[196]`), and chained quadratic-line secant (`[210]`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, RuleId, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::algsys::{AlgRootAns, AlgSysAns};
use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, flatten_items, flip_rel, func_args, poly_coeff_1,
    poly_coeff_2, rat_expr, solve_quad_rat, sub_one, tuple_ok,
};

pub(super) fn try_solve_seq_sys(input: &Expr) -> Option<AlgSysAns> {
    let Expr::System(raw) = input else {
        return None;
    };
    let items = flatten_items(raw);
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    try_homog_ratio_3var(&items, &syms)
        .or_else(|| try_finite_gp_sys(&items, &syms))
        .or_else(|| super::algsys_vieta::try_vieta_pow_4var(&items, &syms))
        .or_else(|| super::algsys_vieta::try_inf_gp_3var(&items, &syms))
        .or_else(|| super::algsys_vieta::try_secant_line_4var(&items, &syms))
}

/// Handles `[14]` when `opts.target_var() == Some(x)` (returns `RootSet` for `x`).
pub(super) fn try_solve_gp_target(input: &Expr, tv: &SymbolId) -> Option<AlgRootAns> {
    let Expr::System(raw) = input else {
        return None;
    };
    let items = flatten_items(raw);
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    let ans = try_finite_gp_sys(&items, &syms)?;
    let vals: Vec<Expr> = ans
        .tuples
        .into_iter()
        .filter_map(|t| t.get(tv).cloned())
        .collect();
    (!vals.is_empty()).then_some(AlgRootAns {
        var: tv.clone(),
        roots: vals,
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

/// A3a: 3-var rational system with 1 explicit def `S = E(u, v)` + 1 homogeneous deg-2 eq.
fn try_homog_ratio_3var(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if syms.len() != 3 {
        return None;
    }
    let eqs: Vec<&Expr> = items
        .iter()
        .filter(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        .collect();
    if eqs.len() != 3 {
        return None;
    }
    for (di, def_eq) in eqs.iter().enumerate() {
        let Some((def_var, def_rhs)) = extract_explicit_def(def_eq) else {
            continue;
        };
        let others: Vec<&Expr> = eqs
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != di)
            .map(|(_, e)| *e)
            .collect();
        if others.iter().any(|e| e.free_symbols().contains(&def_var)) {
            continue;
        }
        let rem: Vec<SymbolId> = syms.iter().filter(|s| *s != &def_var).cloned().collect();
        let nums: Vec<MultiPoly> = others
            .iter()
            .map(|e| {
                let Expr::Rel(RelOp::Eq, l, r) = e else {
                    return None;
                };
                extract_multivar_rational(&diff_expr(l, r))
                    .ok()?
                    .map(|(n, _)| n)
            })
            .collect::<Option<Vec<_>>>()?;
        for (hi, oi) in [(0, 1), (1, 0)] {
            if let Some(tuples) = solve_homog_pair(
                items, &nums[hi], &nums[oi], &rem[0], &rem[1], &def_var, &def_rhs,
            ) {
                return Some(AlgSysAns {
                    vars: syms.to_vec(),
                    tuples: dedup_tuples(syms, tuples),
                    rule: RuleId::new("sys_v43_side_ineq"),
                });
            }
        }
    }
    None
}

fn solve_homog_pair(
    items: &[Expr],
    hom: &MultiPoly,
    oth: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
    def_var: &SymbolId,
    def_rhs: &Expr,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if !is_homog_deg2(hom, u, v) {
        return None;
    }
    let (a, b, c) = (
        poly_coeff_1(hom, u, 2),
        poly_coeff_2(hom, u, v),
        poly_coeff_1(hom, v, 2),
    );
    let mut tuples = Vec::new();
    for ratio in solve_quad_rat(&a, &b, &c)? {
        let Some(kr) = const_rat(&ratio) else {
            continue;
        };
        let u_sub = Expr::mul(vec![rat_expr(&kr), Expr::Symbol(v.clone())]);
        let Ok(Some(up)) = UniPoly::from_expr(&sub_one(&oth.to_expr(), u, &u_sub), v) else {
            continue;
        };
        if up.is_zero() || up.degree().unwrap_or(9) > 2 {
            continue;
        }
        for vv in solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
            let uv = clean(&Expr::mul(vec![rat_expr(&kr), vv.clone()]));
            let sv = clean(&sub_one(&sub_one(def_rhs, u, &uv), v, &vv));
            let env = BTreeMap::from([(def_var.clone(), sv), (u.clone(), uv), (v.clone(), vv)]);
            if tuple_ok(items, &env) {
                tuples.push(env);
            }
        }
    }
    Some(tuples)
}

fn extract_explicit_def(eq: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

fn is_homog_deg2(p: &MultiPoly, u: &SymbolId, v: &SymbolId) -> bool {
    !p.is_zero()
        && p.terms()
            .keys()
            .all(|m| m.keys().all(|k| k == u || k == v) && m.values().copied().sum::<u32>() == 2)
}

/// A3b: Finite geometric progression `{a_1 > 0, q > 0, a_k = a_1*q^(k-1), ...}`.
fn try_finite_gp_sys(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    let pos_vars: Vec<SymbolId> = items.iter().filter_map(parse_var_gt_zero).collect();
    if pos_vars.len() != 2 {
        return None;
    }
    for (ai, qi) in [(0, 1), (1, 0)] {
        let (a1, q) = (&pos_vars[ai], &pos_vars[qi]);
        if let Some(ans) = solve_gp_with_base(items, syms, a1, q) {
            return Some(ans);
        }
    }
    None
}

fn solve_gp_with_base(
    items: &[Expr],
    syms: &[SymbolId],
    a1: &SymbolId,
    q: &SymbolId,
) -> Option<AlgSysAns> {
    let (defs, tuple_def, rest_eqs) = split_gp_items(items, a1, q)?;
    let (a1_val, q_val) = solve_gp_monomials(&rest_eqs, &defs, a1, q)?;
    let mut env = BTreeMap::from([
        (a1.clone(), rat_expr(&a1_val)),
        (q.clone(), rat_expr(&q_val)),
    ]);
    for (v, rhs) in &defs {
        env.insert(v.clone(), clean(&sub_map(rhs, &env)));
    }
    if let Some((tv, trhs)) = tuple_def {
        env.insert(tv, sub_map(&trhs, &env));
    }
    if env.len() != syms.len() {
        return None;
    }
    let check_items: Vec<Expr> = items
        .iter()
        .filter(|it| {
            !matches!(
                it,
                Expr::Rel(RelOp::Eq, _, r)
                    if matches!(r.as_ref(), Expr::FuncCall { name, .. } if name.as_str() == "tuple_expr")
            )
        })
        .cloned()
        .collect();
    tuple_ok(&check_items, &env).then(|| AlgSysAns {
        vars: syms.to_vec(),
        tuples: vec![env],
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

fn solve_gp_monomials(
    rest_eqs: &[Expr],
    defs: &BTreeMap<SymbolId, Expr>,
    a1: &SymbolId,
    q: &SymbolId,
) -> Option<(Rat, Rat)> {
    let mut mon_eqs = Vec::with_capacity(2);
    for eq in rest_eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        mon_eqs.push(parse_monomial_eq(
            &sub_map(l, defs),
            &sub_map(r, defs),
            a1,
            q,
        )?);
    }
    let ((e11, e12, r1), (e21, e22, r2)) = (&mon_eqs[0], &mon_eqs[1]);
    let det = e11 * e22 - e12 * e21;
    if det == 0 {
        return None;
    }
    let a1_val = exact_pos_root(
        &rat_signed_pow(r1, *e22)?
            .checked_div(&rat_signed_pow(r2, *e12)?)
            .ok()?,
        det,
    )?;
    let q_val = exact_pos_root(
        &rat_signed_pow(r2, *e11)?
            .checked_div(&rat_signed_pow(r1, *e21)?)
            .ok()?,
        det,
    )?;
    Some((a1_val, q_val))
}

type GpSplit = (
    BTreeMap<SymbolId, Expr>,
    Option<(SymbolId, Expr)>,
    Vec<Expr>,
);

fn split_gp_items(items: &[Expr], a1: &SymbolId, q: &SymbolId) -> Option<GpSplit> {
    let mut defs = BTreeMap::new();
    let mut tuple_def = None;
    let mut rest_eqs = Vec::new();
    for it in items {
        if parse_var_gt_zero(it).is_some() {
            continue;
        }
        let Expr::Rel(RelOp::Eq, _, _) = it else {
            return None;
        };
        if let Some((v, rhs)) = extract_explicit_def(it) {
            if func_args(&rhs, "tuple_expr", rhs.free_symbols().len()).is_some()
                || matches!(&rhs, Expr::FuncCall { name, order: 0, .. } if name.as_str() == "tuple_expr")
            {
                tuple_def = Some((v, rhs));
                continue;
            }
            if v != *a1 && v != *q && rhs.free_symbols().iter().all(|s| s == a1 || s == q) {
                defs.insert(v, rhs);
                continue;
            }
        }
        rest_eqs.push(it.clone());
    }
    (!defs.is_empty() && rest_eqs.len() == 2).then_some((defs, tuple_def, rest_eqs))
}

fn parse_var_gt_zero(rel: &Expr) -> Option<SymbolId> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if *op == RelOp::Gt
        && let Expr::Symbol(s) = l.as_ref()
        && const_rat(r).is_some_and(|c| c.is_zero())
    {
        return Some(s.clone());
    }
    if flip_rel(*op) == RelOp::Gt
        && let Expr::Symbol(s) = r.as_ref()
        && const_rat(l).is_some_and(|c| c.is_zero())
    {
        return Some(s.clone());
    }
    None
}

fn sub_map(e: &Expr, m: &BTreeMap<SymbolId, Expr>) -> Expr {
    match e {
        Expr::Symbol(s) => m.get(s).cloned().unwrap_or_else(|| e.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| sub_map(c, m)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| sub_map(c, m)).collect()),
        Expr::Pow(b, ex) => Expr::pow(sub_map(b, m), sub_map(ex, m)),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|c| sub_map(c, m)).collect(),
        ),
        _ => e.clone(),
    }
}

/// Parses `c_l * a1^p1 * q^q1 = c_r * a1^p2 * q^q2` into `(p1-p2, q1-q2, c_r/c_l)`.
fn parse_monomial_eq(l: &Expr, r: &Expr, a1: &SymbolId, q: &SymbolId) -> Option<(i64, i64, Rat)> {
    let (cl, al, ql) = parse_pos_monomial(l, a1, q)?;
    let (cr, ar, qr) = parse_pos_monomial(r, a1, q)?;
    let ratio = cr.checked_div(&cl).ok()?;
    ratio.is_positive().then_some((al - ar, ql - qr, ratio))
}

fn parse_pos_monomial(e: &Expr, a1: &SymbolId, q: &SymbolId) -> Option<(Rat, i64, i64)> {
    if let Some(c) = const_rat(e) {
        return c.is_positive().then_some((c, 0, 0));
    }
    match e {
        Expr::Symbol(s) if s == a1 => Some((Rat::one(), 1, 0)),
        Expr::Symbol(s) if s == q => Some((Rat::one(), 0, 1)),
        Expr::Pow(b, ex) => {
            let k = const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?;
            let (c, pa, pq) = parse_pos_monomial(b, a1, q)?;
            Some((
                rat_signed_pow(&c, k)?,
                pa.checked_mul(k)?,
                pq.checked_mul(k)?,
            ))
        }
        Expr::Mul(xs) => {
            let (mut c, mut pa, mut pq) = (Rat::one(), 0i64, 0i64);
            for x in xs {
                let (xc, xa, xq) = parse_pos_monomial(x, a1, q)?;
                c = c.checked_mul(&xc).ok()?;
                pa = pa.checked_add(xa)?;
                pq = pq.checked_add(xq)?;
            }
            Some((c, pa, pq))
        }
        _ => None,
    }
}

fn rat_signed_pow(r: &Rat, k: i64) -> Option<Rat> {
    let ki = i32::try_from(k).ok()?;
    (ki.unsigned_abs() <= 16).then(|| r.checked_pow(ki).ok())?
}

fn exact_pos_root(val: &Rat, deg: i64) -> Option<Rat> {
    let (v, d) = if deg < 0 {
        (Rat::one().checked_div(val).ok()?, -deg)
    } else {
        (val.clone(), deg)
    };
    let du = u32::try_from(d).ok()?;
    if !v.is_positive() || du == 0 || du > 12 {
        return None;
    }
    let nr = exact_u64_root(u64::try_from(v.numer().to_i64()?).ok()?, du)?;
    let dr = exact_u64_root(u64::try_from(v.denom().to_i64()?).ok()?, du)?;
    Rat::new(
        Int::from_i64(i64::try_from(nr).ok()?),
        Int::from_i64(i64::try_from(dr).ok()?),
    )
    .ok()
}

fn exact_u64_root(n: u64, d: u32) -> Option<u64> {
    if n <= 1 || d == 1 {
        return Some(n);
    }
    let approx = (n as f64).powf(1.0 / f64::from(d)).round() as u64;
    (approx.saturating_sub(2)..=approx.saturating_add(2))
        .find(|&cand| cand.checked_pow(d) == Some(n))
}
