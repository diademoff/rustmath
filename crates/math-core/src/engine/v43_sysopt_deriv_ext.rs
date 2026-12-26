//! Periodic 2nd-derivative extrema and tangent-line derivative systems (D1c, D2).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Completeness, Confidence, Domain, Expr, FuncKind, MathConst, MethodId, Obligation,
    Opts, PeriodicFamily, RelOp, Report, RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;
use crate::verify::verify;

use super::super::alg_eq::real_roots;
use super::super::deriv_rules::differentiate;
use super::super::eval_point::substitute_many;
use super::super::eval_where_v43::collect_intrinsic_domain;
use super::build_tuple_sol;
use super::common::{
    Tuple, clean, const_rat, dedup_exprs, dedup_tuples, diff_expr, exact_eq, func_args, rat_expr,
    sub_one, tuple_ok,
};
use super::deriv::has_any_deriv;

/// D1c: `{f'(x) = 0, f''(x) > 0 (or < 0)}` where `f'(x) = G(x)*(A*sin(kx) + B*cos(kx))`.
pub(super) fn try_solve_second_deriv_periodic(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::System(items) = input else {
        return Ok(None);
    };
    let Some((body, var, want_pos)) = (items.len() == 2)
        .then(|| parse_deriv_1_2_system(items))
        .flatten()
    else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return Ok(None);
    }
    let Some(freq) = detect_trig_freq(body, &var) else {
        return Ok(None);
    };
    let Ok((df, _)) = differentiate(body, &var) else {
        return Ok(None);
    };
    let (s_sym, c_sym) = (SymbolId::new("__sf"), SymbolId::new("__cf"));
    let Some(mp) = MultiPoly::from_expr(&replace_sc_freq(&df, &var, &freq, &s_sym, &c_sym))? else {
        return Ok(None);
    };
    let Some((g_sign, a, b)) = factor_pos_poly_harmonic(&mp, &var, &s_sym, &c_sym)? else {
        return Ok(None);
    };
    let Some(fam) = build_harmonic_family(&freq, g_sign, &a, &b, want_pos) else {
        return Ok(None);
    };
    Ok(build_periodic_deriv_sol(input, var, fam))
}

fn build_harmonic_family(
    freq: &Rat,
    g_sign: i8,
    a: &Rat,
    b: &Rat,
    want_pos: bool,
) -> Option<PeriodicFamily> {
    if a.is_zero() {
        return None;
    }
    let tan_val = b.neg_val().checked_div(a).ok()?;
    let want_cos_pos =
        (if want_pos { 1i8 } else { -1 }) * g_sign * (if a.is_positive() { 1 } else { -1 }) > 0;
    let atan_e = Expr::func(FuncKind::Atan, vec![rat_expr(&tan_val)]);
    let angle = if want_cos_pos {
        atan_e
    } else {
        Expr::add(vec![atan_e, Expr::Const(MathConst::Pi)])
    };
    let inv_k = freq.checked_recip().ok()?;
    let per_rat = Rat::from_i64(2).checked_div(freq).ok()?;
    Some(PeriodicFamily {
        base: clean(&Expr::mul(vec![rat_expr(&inv_k), angle])),
        period: clean(&Expr::mul(vec![
            rat_expr(&per_rat),
            Expr::Const(MathConst::Pi),
        ])),
        param: SymbolId::new("k"),
    })
}

fn build_periodic_deriv_sol(
    input: &Expr,
    var: SymbolId,
    fam: PeriodicFamily,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    collect_intrinsic_domain(input, &mut domain);
    let step = Step::conclusion(
        RuleId::new("sys_v43_side_ineq"),
        input.clone(),
        input.clone(),
        Obligation::TrigEquationProof,
        Confidence::Proved,
        Vec::new(),
    );
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::TrigEquation,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer: Answer::PeriodicSet {
            var,
            families: vec![fam],
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

fn parse_deriv_1_2_system(items: &[Expr]) -> Option<(&Expr, SymbolId, bool)> {
    let (mut b1, mut b2, mut var, mut want_pos) = (None, None, None, None);
    for it in items {
        let Expr::Rel(op, l, r) = it else {
            return None;
        };
        if const_rat(r) != Some(Rat::zero()) {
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
            want_pos = Some(*op == RelOp::Gt);
        } else {
            return None;
        }
    }
    let (b1, b2, v, wp) = (b1?, b2?, var?, want_pos?);
    (b1 == b2).then_some((b1, v, wp))
}

fn detect_trig_freq(e: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Expr::Func(FuncKind::Sin | FuncKind::Cos, args) = e
        && args.len() == 1
        && let Ok(Some(p)) = UniPoly::from_expr(&args[0], var)
        && p.degree() == Some(1)
        && p.coeff(0).is_zero()
        && p.coeff(1).is_positive()
    {
        return Some(p.coeff(1));
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| detect_trig_freq(x, var))
        }
        Expr::Pow(b, ex) => detect_trig_freq(b, var).or_else(|| detect_trig_freq(ex, var)),
        _ => None,
    }
}

fn replace_sc_freq(e: &Expr, var: &SymbolId, freq: &Rat, s: &SymbolId, c: &SymbolId) -> Expr {
    if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) = e
        && args.len() == 1
        && let Ok(Some(p)) = UniPoly::from_expr(&args[0], var)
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
                .map(|x| replace_sc_freq(x, var, freq, s, c))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| replace_sc_freq(x, var, freq, s, c))
                .collect(),
        ),
        Expr::Pow(b, ex) => Expr::pow(
            replace_sc_freq(b, var, freq, s, c),
            replace_sc_freq(ex, var, freq, s, c),
        ),
        _ => e.clone(),
    }
}

fn factor_pos_poly_harmonic(
    mp: &MultiPoly,
    var: &SymbolId,
    s: &SymbolId,
    c: &SymbolId,
) -> Result<Option<(i8, Rat, Rat)>, Unsupported> {
    if mp.degree_in(s) > 1 || mp.degree_in(c) > 1 {
        return Ok(None);
    }
    let cs = mp.coeffs_in(s);
    let ps_mp = cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let rem_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if ps_mp.degree_in(c) > 0 {
        return Ok(None);
    }
    let cc = rem_mp.coeffs_in(c);
    if !cc.get(&0).is_none_or(MultiPoly::is_zero) {
        return Ok(None);
    }
    let pc_mp = cc.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let (Some(ps), Some(pc)) = (
        UniPoly::from_expr(&ps_mp.to_expr(), var)?,
        UniPoly::from_expr(&pc_mp.to_expr(), var)?,
    ) else {
        return Ok(None);
    };
    let g = ps.checked_gcd(&pc)?;
    if g.is_zero() || g.degree() != Some(2) {
        return Ok(None);
    }
    let (a_g, b_g, c_g) = (g.coeff(2), g.coeff(1), g.coeff(0));
    let Ok(disc) = b_g.checked_mul(&b_g).and_then(|b2| {
        Rat::from_i64(4)
            .checked_mul(&a_g)
            .and_then(|v| v.checked_mul(&c_g))
            .and_then(|ac| b2.checked_sub(&ac))
    }) else {
        return Ok(None);
    };
    if !disc.is_negative() {
        return Ok(None);
    }
    let (as_p, _) = ps.checked_div_rem(&g)?;
    let (ac_p, _) = pc.checked_div_rem(&g)?;
    if as_p.degree().is_some_and(|d| d > 0) || ac_p.degree().is_some_and(|d| d > 0) {
        return Ok(None);
    }
    let sign_g = if a_g.is_positive() { 1 } else { -1 };
    Ok(Some((sign_g, as_p.coeff(0), ac_p.coeff(0))))
}

/// D2: Tangent-line multi-equation derivative systems (`[24]`, `[27]`).
pub(super) fn try_solve_tangent_system(
    input: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::System(items) = input else {
        return Ok(None);
    };
    if !(2..=6).contains(&items.len()) {
        return Ok(None);
    }
    let expanded: Vec<Expr> = items.iter().map(expand_eval_deriv_and_trig).collect();
    if expanded.iter().any(has_any_deriv)
        || !expanded
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = expanded
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.is_empty() || vars.len() != expanded.len() {
        return Ok(None);
    }
    let Some(partial_envs) = solve_triangular_envs(&expanded)? else {
        return Ok(None);
    };
    let valid: Vec<Tuple> = partial_envs
        .into_iter()
        .filter(|env| env.len() == vars.len() && tuple_ok(&expanded, env))
        .collect();
    let tuples = dedup_tuples(&vars, valid);
    Ok(build_tuple_sol(
        input,
        vars,
        tuples,
        "sys_v43_side_ineq",
        Vec::new(),
    ))
}

fn solve_triangular_envs(expanded: &[Expr]) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let mut partial_envs: Vec<Tuple> = vec![Tuple::new()];
    let mut solved_eqs = vec![false; expanded.len()];
    for _ in 0..expanded.len() {
        let mut progressed = false;
        let mut next_envs = Vec::new();
        for env in &partial_envs {
            let found = expanded.iter().enumerate().find_map(|(i, eq)| {
                if solved_eqs[i] {
                    return None;
                }
                let sub = substitute_many(eq, env);
                let syms = sub.free_symbols();
                (syms.len() == 1).then(|| (i, sub, syms.into_iter().next()))
            });
            if let Some((idx, sub_eq, Some(v))) = found {
                let Some(roots) = solve_1var_rat_eq(&sub_eq, &v)? else {
                    return Ok(None);
                };
                solved_eqs[idx] = true;
                progressed = true;
                for r in roots {
                    let mut ne = env.clone();
                    ne.insert(v.clone(), r);
                    next_envs.push(ne);
                }
            }
        }
        if !progressed {
            break;
        }
        partial_envs = next_envs;
    }
    Ok(solved_eqs.iter().all(|&s| s).then_some(partial_envs))
}

fn expand_eval_deriv_and_trig(e: &Expr) -> Expr {
    if let Some(
        [
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            Expr::Rel(RelOp::Eq, l, r),
        ],
    ) = func_args(e, "eval_where", 2)
        && **l == Expr::Symbol(v.clone())
        && let Ok((df, _)) = differentiate(body, v)
    {
        return clean(&sub_one(&df, v, r));
    }
    if e.free_symbols().is_empty()
        && matches!(
            e,
            Expr::Func(FuncKind::Tan | FuncKind::Sin | FuncKind::Cos, _)
        )
    {
        return clean(e);
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_eval_deriv_and_trig).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_eval_deriv_and_trig).collect()),
        Expr::Pow(b, ex) => Expr::pow(
            expand_eval_deriv_and_trig(b),
            expand_eval_deriv_and_trig(ex),
        ),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_eval_deriv_and_trig).collect()),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            expand_eval_deriv_and_trig(l),
            expand_eval_deriv_and_trig(r),
        ),
        Expr::System(xs) => Expr::system(xs.iter().map(expand_eval_deriv_and_trig).collect()),
        other => other.clone(),
    }
}

fn solve_1var_rat_eq(eq: &Expr, var: &SymbolId) -> Result<Option<Vec<Expr>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let diff = diff_expr(l, r);
    let Some(form) = extract_rational(&diff, var)? else {
        return Ok(None);
    };
    if form.numer.is_zero() {
        return Ok(None);
    }
    let ext = real_roots(&form.numer)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut out = Vec::new();
    for (rt, _) in ext.roots {
        let mut ok = true;
        for g in &form.guards {
            if exact_eq(&sub_one(g, var, &rt), &Expr::int(0)) {
                ok = false;
                break;
            }
        }
        if ok {
            out.push(clean(&rt));
        }
    }
    Ok(Some(dedup_exprs(out)))
}
