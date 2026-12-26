//! Independent TCB verifier for D1c (periodic 2nd-deriv) and D2 (tangent systems).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Answer, Completeness, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{diff, trig_v43_interval_verify};
use super::common::{
    VTuple, v_const_eq, v_const_rat, v_diff, v_func_args, v_rat_expr, v_sub_many, v_sub_one,
    v_tuple_satisfies, v_verify_unipoly_roots,
};
use super::deriv_v::v_has_deriv;

pub(super) fn check_second_deriv_periodic(ctx: &VerificationContext<'_>) -> bool {
    let Expr::System(items) = ctx.original_problem else {
        return false;
    };
    if items.len() != 2 {
        return false;
    }
    let Some(Answer::PeriodicSet {
        var,
        families,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    let [fam] = families.as_slice() else {
        return false;
    };
    let Some((body, pv, want_pos)) = parse_d12_v(items) else {
        return false;
    };
    if &pv != var {
        return false;
    }
    let Some((exp_base, exp_per)) = compute_expected_periodic_v(body, var, want_pos) else {
        return false;
    };
    v_const_eq(&fam.period, &exp_per) && v_const_eq(&fam.base, &exp_base)
}

fn compute_expected_periodic_v(
    body: &Expr,
    var: &SymbolId,
    want_pos: bool,
) -> Option<(Expr, Expr)> {
    let freq = detect_freq_v(body, var)?;
    let df = diff::differentiate(body, var).ok()?;
    let (ss, cs) = (SymbolId::new("__vsf"), SymbolId::new("__vcf"));
    let mp = MultiPoly::from_expr(&repl_sc_freq_v(&df, var, &freq, &ss, &cs)).ok()??;
    let (g_sign, a, b) = factor_harm_v(&mp, var, &ss, &cs)?;
    if a.is_zero() {
        return None;
    }
    let tan_v = b.neg_val().checked_div(&a).ok()?;
    let want_cos_pos =
        (if want_pos { 1i8 } else { -1 }) * g_sign * (if a.is_positive() { 1 } else { -1 }) > 0;
    let atan_e = Expr::func(FuncKind::Atan, vec![v_rat_expr(&tan_v)]);
    let angle = if want_cos_pos {
        atan_e
    } else {
        Expr::add(vec![atan_e, Expr::Const(MathConst::Pi)])
    };
    let inv_k = freq.checked_recip().ok()?;
    let per_r = Rat::from_i64(2).checked_div(&freq).ok()?;
    Some((
        Expr::mul(vec![v_rat_expr(&inv_k), angle]),
        trig_v43_interval_verify::pi_mul(per_r),
    ))
}

fn parse_d12_v(items: &[Expr]) -> Option<(&Expr, SymbolId, bool)> {
    let (mut b1, mut b2, mut var, mut wp) = (None, None, None, None);
    for it in items {
        let Expr::Rel(op, l, r) = it else {
            return None;
        };
        if v_const_rat(r) != Some(Rat::zero()) {
            return None;
        }
        let Expr::Deriv {
            body,
            var: Some(v),
            order,
        } = l.as_ref()
        else {
            return None;
        };
        if *op == RelOp::Eq && *order == 1 {
            b1 = Some(body.as_ref());
            var = Some(v.clone());
        } else if matches!(op, RelOp::Gt | RelOp::Lt) && *order == 2 {
            b2 = Some(body.as_ref());
            wp = Some(*op == RelOp::Gt);
        } else {
            return None;
        }
    }
    let (b1, b2, v, w) = (b1?, b2?, var?, wp?);
    (b1 == b2).then_some((b1, v, w))
}

fn detect_freq_v(e: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Expr::Func(FuncKind::Sin | FuncKind::Cos, a) = e
        && a.len() == 1
        && let Ok(Some(p)) = UniPoly::from_expr(&a[0], var)
        && p.degree() == Some(1)
        && p.coeff(0).is_zero()
        && p.coeff(1).is_positive()
    {
        return Some(p.coeff(1));
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| detect_freq_v(x, var))
        }
        Expr::Pow(b, ex) => detect_freq_v(b, var).or_else(|| detect_freq_v(ex, var)),
        _ => None,
    }
}

fn repl_sc_freq_v(e: &Expr, var: &SymbolId, freq: &Rat, s: &SymbolId, c: &SymbolId) -> Expr {
    if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = e
        && a.len() == 1
        && let Ok(Some(p)) = UniPoly::from_expr(&a[0], var)
        && p.degree() == Some(1)
        && p.coeff(0).is_zero()
        && p.coeff(1) == *freq
    {
        return Expr::Symbol(if *k == FuncKind::Sin {
            s.clone()
        } else {
            c.clone()
        });
    }
    match e {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| repl_sc_freq_v(x, var, freq, s, c))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| repl_sc_freq_v(x, var, freq, s, c))
                .collect(),
        ),
        Expr::Pow(b, ex) => Expr::pow(
            repl_sc_freq_v(b, var, freq, s, c),
            repl_sc_freq_v(ex, var, freq, s, c),
        ),
        _ => e.clone(),
    }
}

fn factor_harm_v(
    mp: &MultiPoly,
    var: &SymbolId,
    s: &SymbolId,
    c: &SymbolId,
) -> Option<(i8, Rat, Rat)> {
    if mp.degree_in(s) > 1 || mp.degree_in(c) > 1 {
        return None;
    }
    let cs = mp.coeffs_in(s);
    let ps_mp = cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let rem = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if ps_mp.degree_in(c) > 0 {
        return None;
    }
    let cc = rem.coeffs_in(c);
    if !cc.get(&0).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    let pc_mp = cc.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let (ps, pc) = (
        UniPoly::from_expr(&ps_mp.to_expr(), var).ok()??,
        UniPoly::from_expr(&pc_mp.to_expr(), var).ok()??,
    );
    let g = ps.checked_gcd(&pc).ok()?;
    if g.is_zero() || g.degree() != Some(2) {
        return None;
    }
    let disc = g
        .coeff(1)
        .checked_mul(&g.coeff(1))
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&g.coeff(2))
                .ok()?
                .checked_mul(&g.coeff(0))
                .ok()?,
        )
        .ok()?;
    if !disc.is_negative() {
        return None;
    }
    let (as_p, _) = ps.checked_div_rem(&g).ok()?;
    let (ac_p, _) = pc.checked_div_rem(&g).ok()?;
    if as_p.degree().is_some_and(|d| d > 0) || ac_p.degree().is_some_and(|d| d > 0) {
        return None;
    }
    Some((
        if g.coeff(2).is_positive() { 1 } else { -1 },
        as_p.coeff(0),
        ac_p.coeff(0),
    ))
}

pub(super) fn check_tangent_system(ctx: &VerificationContext<'_>) -> bool {
    let Expr::System(items) = ctx.original_problem else {
        return false;
    };
    if !(2..=6).contains(&items.len()) {
        return false;
    }
    let expanded: Vec<Expr> = items.iter().map(expand_eval_deriv_v).collect();
    if expanded.iter().any(v_has_deriv)
        || !expanded
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return false;
    }
    let vars: Vec<SymbolId> = expanded
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != expanded.len() {
        return false;
    }
    let Some(Answer::SolutionTuples {
        vars: av,
        tuples,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if av != &vars || tuples.is_empty() {
        return false;
    }
    for (i, t) in tuples.iter().enumerate() {
        if t.len() != vars.len() || !v_tuple_satisfies(&expanded, t) {
            return false;
        }
        let dup = tuples[i + 1..].iter().any(|o| {
            vars.iter().all(|v| {
                t.get(v)
                    .zip(o.get(v))
                    .is_some_and(|(a, b)| v_const_eq(a, b))
            })
        });
        if dup {
            return false;
        }
    }
    verify_triangular_count(&expanded, &vars, tuples)
}

fn expand_eval_deriv_v(e: &Expr) -> Expr {
    if let Some(
        [
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            Expr::Rel(RelOp::Eq, l, r),
        ],
    ) = v_func_args(e, "eval_where", 2)
        && **l == Expr::Symbol(v.clone())
        && let Ok(df) = diff::differentiate(body, v)
    {
        return v_sub_one(&df, v, r);
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_eval_deriv_v).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_eval_deriv_v).collect()),
        Expr::Pow(b, ex) => Expr::pow(expand_eval_deriv_v(b), expand_eval_deriv_v(ex)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_eval_deriv_v).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, expand_eval_deriv_v(l), expand_eval_deriv_v(r)),
        Expr::System(xs) => Expr::system(xs.iter().map(expand_eval_deriv_v).collect()),
        other => other.clone(),
    }
}

fn verify_triangular_count(eqs: &[Expr], _vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    let mut fixed = BTreeSet::new();
    let mut used = vec![false; eqs.len()];
    let mut expected_total = 1usize;
    for _ in 0..eqs.len() {
        let Some((idx, v)) = (0..eqs.len()).find_map(|i| {
            if used[i] {
                return None;
            }
            let rem: Vec<SymbolId> = eqs[i]
                .free_symbols()
                .into_iter()
                .filter(|s| !fixed.contains(s))
                .collect();
            (rem.len() == 1).then(|| (i, rem[0].clone()))
        }) else {
            return false;
        };
        used[idx] = true;
        if fixed.is_empty() {
            let Some(cnt) = verify_base_eq_roots(&eqs[idx], &v, tuples) else {
                return false;
            };
            expected_total = cnt;
        } else if !verify_linear_ext_eq(&eqs[idx], &v, &fixed, &tuples[0]) {
            return false;
        }
        fixed.insert(v);
    }
    tuples.len() == expected_total
}

fn verify_base_eq_roots(eq: &Expr, v: &SymbolId, tuples: &[VTuple]) -> Option<usize> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let form = extract_rational(&v_diff(l, r), v).ok()??;
    let mut vals: Vec<Expr> = Vec::new();
    for t in tuples {
        let val = t.get(v)?;
        if !vals.iter().any(|p| v_const_eq(p, val)) {
            vals.push(val.clone());
        }
    }
    v_verify_unipoly_roots(&form.numer, v, &vals).then_some(vals.len())
}

fn verify_linear_ext_eq(eq: &Expr, v: &SymbolId, fixed: &BTreeSet<SymbolId>, t0: &VTuple) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let mut env = VTuple::new();
    for s in fixed {
        let Some(val) = t0.get(s) else {
            return false;
        };
        env.insert(s.clone(), val.clone());
    }
    let sub = v_sub_many(&v_diff(l, r), &env);
    matches!(extract_rational(&sub, v), Ok(Some(form)) if form.numer.degree() == Some(1))
}
