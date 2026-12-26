//! Shifted-angle univariate trigonometric equation solvers (quadratic in a
//! single trig atom, homogeneous degree-2 `(sin, cos)` double-angle reduction,
//! and fallback to `api::solve_with_report`).

#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, FuncKind, Opts, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::super::alg_eq::difference;
use super::super::m3_trig_eq_forms::{flatten_add, linear_argument, split_coefficient};
use super::super::m3_trig_eq_values::{self, ValueFamilies};
use super::super::poly_extract::rat_expr;
use super::ext::{
    UnivarSol, extract_quad_coeffs, pi_expr, pi_multiple, replace_expr, solve_quad_expr, sub_var,
};
use super::uv::collect_func_calls;

pub(super) fn solve_univar_trig_eq(eq: &Expr, var: &SymbolId) -> Option<Vec<UnivarSol>> {
    let shifted = expand_special_angle_shifts(eq, var);
    if let Some(sols) = solve_univar_quad_or_homog(&shifted, var) {
        return Some(sols);
    }
    for cand in [&shifted, eq] {
        let opts = Opts::new().with_target_var(var.clone());
        if let Ok((sol, _)) = super::super::api::solve_with_report(cand, &opts) {
            return match sol.answer {
                Answer::NoSolution { .. } => Some(Vec::new()),
                Answer::PeriodicSet { families, .. } => Some(
                    families
                        .into_iter()
                        .map(|f| UnivarSol::Periodic {
                            base: f.base,
                            period: f.period,
                        })
                        .collect(),
                ),
                Answer::RootSet { roots, .. } => Some(
                    roots
                        .into_iter()
                        .map(|r| UnivarSol::Finite(r.expr))
                        .collect(),
                ),
                _ => None,
            };
        }
    }
    None
}

fn solve_univar_quad_or_homog(eq: &Expr, var: &SymbolId) -> Option<Vec<UnivarSol>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = canon_expand(&difference(l, r)).ok()?;
    if let Some(sols) = solve_homog_deg2(&diff, var) {
        return Some(sols);
    }
    let mut calls = Vec::new();
    collect_func_calls(&diff, &mut calls);
    let (kind, arg) = calls.into_iter().find(|(k, a)| {
        matches!(
            k,
            FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot
        ) && linear_argument(a, var).is_some()
    })?;
    let (k_slope, b_shift) = linear_argument(&arg, var)?;
    let t_sym = SymbolId::new("__u_trig");
    let mut rw = replace_expr(
        &diff,
        &Expr::func(kind, vec![arg.clone()]),
        &Expr::Symbol(t_sym.clone()),
    );
    if kind == FuncKind::Tan {
        rw = replace_expr(
            &rw,
            &Expr::func(FuncKind::Cot, vec![arg]),
            &Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(-1)),
        );
    }
    if rw.free_symbols().contains(var) {
        return None;
    }
    let (cleared, denoms) = clear_linear_t_denom(&rw, &t_sym)?;
    let (qa, qb, qc) = extract_quad_coeffs(&cleared, &t_sym)?;
    let t_roots = solve_quad_expr(&qa, &qb, &qc)?;
    lift_univar_roots(kind, &t_roots, &t_sym, &denoms, &k_slope, &b_shift)
}

fn lift_univar_roots(
    kind: FuncKind,
    t_roots: &[Expr],
    t_sym: &SymbolId,
    denoms: &[Expr],
    k_slope: &Rat,
    b_shift: &Expr,
) -> Option<Vec<UnivarSol>> {
    let inv_k = Rat::one().checked_div(k_slope).ok()?;
    let p_scale = Rat::one().checked_div(&k_slope.abs()).ok()?;
    let mut out = Vec::new();
    for tr in t_roots {
        if denoms
            .iter()
            .any(|d| canon(&sub_var(d, t_sym, tr)).is_ok_and(|v| v == Expr::int(0)))
        {
            continue;
        }
        let fams = if let Some(s) = QuadSurd::try_from_expr(tr).ok().flatten() {
            match m3_trig_eq_values::solve_value(kind, &s) {
                ValueFamilies::Families(f) => f,
                ValueFamilies::NoSolution => continue,
            }
        } else {
            m3_trig_eq_values::solve_expr(kind, tr)?
        };
        for (ub, up) in fams {
            let base = canon(&Expr::mul(vec![
                Expr::add(vec![ub, Expr::mul(vec![Expr::int(-1), b_shift.clone()])]),
                rat_expr(&inv_k),
            ]))
            .ok()?;
            let period = canon(&Expr::mul(vec![up, rat_expr(&p_scale)])).ok()?;
            out.push(UnivarSol::Periodic { base, period });
        }
    }
    Some(out)
}

fn solve_homog_deg2(diff: &Expr, var: &SymbolId) -> Option<Vec<UnivarSol>> {
    let (sa, sb, sc, sd, u) = parse_homog_deg2(diff)?;
    let two_u = canon(&Expr::mul(vec![Expr::int(2), u])).ok()?;
    let cos_c = sc.checked_sub(&sa).ok()?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let const_c = sa
        .checked_add(&sc)
        .ok()?
        .checked_add(&two.checked_mul(&sd).ok()?)
        .ok()?;
    let aux_eq = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::mul(vec![
                cos_c.to_expr(),
                Expr::func(FuncKind::Cos, vec![two_u.clone()]),
            ]),
            Expr::mul(vec![sb.to_expr(), Expr::func(FuncKind::Sin, vec![two_u])]),
            const_c.to_expr(),
        ]),
        Expr::int(0),
    );
    let (sol, _) =
        super::super::api::solve_with_report(&aux_eq, &Opts::new().with_target_var(var.clone()))
            .ok()?;
    match sol.answer {
        Answer::NoSolution { .. } => Some(Vec::new()),
        Answer::PeriodicSet { families, .. } => Some(
            families
                .into_iter()
                .map(|f| UnivarSol::Periodic {
                    base: f.base,
                    period: f.period,
                })
                .collect(),
        ),
        _ => None,
    }
}

fn parse_homog_deg2(diff: &Expr) -> Option<(QuadSurd, QuadSurd, QuadSurd, QuadSurd, Expr)> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut sa, mut sb, mut sc, mut sd) = (z.clone(), z.clone(), z.clone(), z);
    let mut arg: Option<Expr> = None;
    for term in flatten_add(diff) {
        let (c, core) = split_coefficient(&term);
        if core == Expr::int(1) {
            sd = sd.checked_add(&c).ok()?;
            continue;
        }
        let (tag, u) = classify_sc_deg2(&core)?;
        if arg.as_ref().is_some_and(|e| e != &u) {
            return None;
        }
        arg.get_or_insert(u);
        match tag {
            0 => sa = sa.checked_add(&c).ok()?,
            1 => sb = sb.checked_add(&c).ok()?,
            _ => sc = sc.checked_add(&c).ok()?,
        }
    }
    let u = arg?;
    (!sa.is_zero() || !sb.is_zero() || !sc.is_zero()).then_some((sa, sb, sc, sd, u))
}

fn classify_sc_deg2(core: &Expr) -> Option<(u8, Expr)> {
    if let Expr::Pow(b, e) = core
        && *e.as_ref() == Expr::int(2)
        && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = b.as_ref()
        && a.len() == 1
    {
        return Some((if *k == FuncKind::Sin { 0 } else { 2 }, a[0].clone()));
    }
    let Expr::Mul(xs) = core else { return None };
    if xs.len() != 2 {
        return None;
    }
    let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (&xs[0], &xs[1]) else {
        return None;
    };
    if a1.len() == 1
        && a1 == a2
        && ((*k1 == FuncKind::Sin && *k2 == FuncKind::Cos)
            || (*k1 == FuncKind::Cos && *k2 == FuncKind::Sin))
    {
        return Some((1, a1[0].clone()));
    }
    None
}

fn clear_linear_t_denom(expr: &Expr, t: &SymbolId) -> Option<(Expr, Vec<Expr>)> {
    let mut cur = expr.clone();
    let mut denoms = Vec::new();
    for _ in 0..2 {
        let Some(den) = find_neg_pow_base(&cur, t) else {
            return Some((canon_expand(&cur).ok()?, denoms));
        };
        denoms.push(den.clone());
        cur = canon_expand(&Expr::mul(vec![cur, den])).ok()?;
    }
    Some((canon_expand(&cur).ok()?, denoms))
}

fn find_neg_pow_base(expr: &Expr, t: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && *e.as_ref() == Expr::int(-1)
        && b.free_symbols().contains(t)
    {
        return Some(b.as_ref().clone());
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_neg_pow_base(x, t))
        }
        Expr::Pow(b, e) => find_neg_pow_base(b, t).or_else(|| find_neg_pow_base(e, t)),
        _ => None,
    }
}

fn expand_special_angle_shifts(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a)
            if a.len() == 1 =>
        {
            expand_shifted_call(*k, &a[0], var).unwrap_or_else(|| expr.clone())
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|e| expand_special_angle_shifts(e, var))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|e| expand_special_angle_shifts(e, var))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            expand_special_angle_shifts(b, var),
            expand_special_angle_shifts(e, var),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            expand_special_angle_shifts(l, var),
            expand_special_angle_shifts(r, var),
        ),
        other => other.clone(),
    }
}

fn expand_shifted_call(kind: FuncKind, arg: &Expr, var: &SymbolId) -> Option<Expr> {
    let (k, b_expr) = linear_argument(arg, var)?;
    let r_pi = pi_multiple(&b_expr)?;
    if r_pi.is_zero() {
        return None;
    }
    let sign_neg = k.is_negative();
    let u = canon(&Expr::mul(vec![
        rat_expr(&k.abs()),
        Expr::Symbol(var.clone()),
    ]))
    .ok()?;
    let shift = pi_expr(&r_pi);
    let sc = canon(&Expr::func(FuncKind::Sin, vec![shift.clone()])).ok()?;
    let cc = canon(&Expr::func(FuncKind::Cos, vec![shift])).ok()?;
    if QuadSurd::try_from_expr(&sc).ok().flatten().is_none()
        || QuadSurd::try_from_expr(&cc).ok().flatten().is_none()
    {
        return None;
    }
    let su = Expr::func(FuncKind::Sin, vec![u.clone()]);
    let cu = Expr::func(FuncKind::Cos, vec![u.clone()]);
    let su_s = if sign_neg {
        Expr::mul(vec![Expr::int(-1), su])
    } else {
        su
    };
    match kind {
        FuncKind::Sin => Some(Expr::add(vec![
            Expr::mul(vec![su_s, cc]),
            Expr::mul(vec![cu, sc]),
        ])),
        FuncKind::Cos => Some(Expr::add(vec![
            Expr::mul(vec![cu, cc]),
            Expr::mul(vec![Expr::int(-1), su_s, sc]),
        ])),
        FuncKind::Tan | FuncKind::Cot => {
            let tu = Expr::func(FuncKind::Tan, vec![u]);
            let tu_s = if sign_neg {
                Expr::mul(vec![Expr::int(-1), tu])
            } else {
                tu
            };
            let num = Expr::add(vec![Expr::mul(vec![tu_s.clone(), cc.clone()]), sc.clone()]);
            let den = Expr::add(vec![cc, Expr::mul(vec![Expr::int(-1), tu_s, sc])]);
            Some(if kind == FuncKind::Tan {
                Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
            } else {
                Expr::mul(vec![den, Expr::pow(num, Expr::int(-1))])
            })
        }
        _ => None,
    }
}
