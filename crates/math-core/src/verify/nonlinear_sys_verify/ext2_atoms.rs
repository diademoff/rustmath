//! Independent TCB verification for bijective 2-atom nonlinear systems
//! (`Recip`, `Power`, `Radicals`) backed by a proved 2x2 `SubProof`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, Step, StepDetail, SubProofRole,
    SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::{eval, exact_eval, exact_eval_root};

use super::ext2::{
    Tuple, eq_equiv, verify_answer_exact, verify_answer_soundness, verify_back_sub_gate,
};
use super::{VerificationContext, satisfies, substitute, tuples_equivalent};

pub(super) fn check_two_atom(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    uv_rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    let u = SymbolId::new("u_s");
    let v = SymbolId::new("v_s");
    if uv_rows.len() != 2 || vars.contains(&u) || vars.contains(&v) {
        return None;
    }
    let map = infer_matching_map(rows, uv_rows, vars, &u, &v)?;
    match step.rule.as_str() {
        "kernel_eliminate_variable" => {
            if !crate::verify::is_no_op(&step.before, ctx.original_problem) || !step.args.is_empty()
            {
                return None;
            }
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(u.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            let uv_tuples = extract_uv_pairs(&proof.answer, &u, &v)?;
            let expected = invert_uv_pairs(&uv_tuples, vars, &map, rows)?;
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

#[derive(Clone)]
enum MapKind {
    Recip,
    Power(u32, u32),
    Radicals {
        k1: u32,
        l1: Expr,
        k2: u32,
        l2: Expr,
    },
}

fn infer_matching_map(
    rows: &[Expr],
    uv_rows: &[Expr],
    vars: &[SymbolId; 2],
    u: &SymbolId,
    v: &SymbolId,
) -> Option<MapKind> {
    let mut cands = vec![MapKind::Recip];
    if let Some(r) = collect_two_radicals(rows, vars) {
        cands.push(r);
    }
    for &(k, m) in &[(3, 3), (2, 2), (1, 2), (2, 1), (1, 3), (3, 1)] {
        cands.push(MapKind::Power(k, m));
    }
    for map in cands {
        let (a_expr, b_expr) = forward_atoms(vars, &map);
        let mut bind = BTreeMap::new();
        bind.insert(u.clone(), a_expr);
        bind.insert(v.clone(), b_expr);
        let ok = rows.iter().zip(uv_rows).all(|(orig, uvr)| {
            let back = normalize_back(&substitute(uvr, &bind), &map);
            let orig_n = normalize_back(orig, &map);
            eq_equiv(&orig_n, &back)
        });
        if ok {
            return Some(map);
        }
    }
    None
}

fn forward_atoms(vars: &[SymbolId; 2], map: &MapKind) -> (Expr, Expr) {
    match map {
        MapKind::Recip => (
            Expr::pow(Expr::Symbol(vars[0].clone()), Expr::int(-1)),
            Expr::pow(Expr::Symbol(vars[1].clone()), Expr::int(-1)),
        ),
        MapKind::Power(k, m) => (
            Expr::pow(Expr::Symbol(vars[0].clone()), Expr::int(i64::from(*k))),
            Expr::pow(Expr::Symbol(vars[1].clone()), Expr::int(i64::from(*m))),
        ),
        MapKind::Radicals { k1, l1, k2, l2 } => (make_root(*k1, l1), make_root(*k2, l2)),
    }
}

fn make_root(k: u32, rad: &Expr) -> Expr {
    if k == 2 {
        Expr::func(FuncKind::Sqrt, vec![rad.clone()])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(i64::from(k)), rad.clone()])
    }
}

fn normalize_back(e: &Expr, map: &MapKind) -> Expr {
    match e {
        Expr::Pow(b, exp) => {
            let nb = normalize_back(b, map);
            let ne = normalize_back(exp, map);
            if let Some((deg, rad)) = as_root(&nb)
                && let Expr::Int(p) = &ne
                && let Some(pv) = p.to_i64()
                && pv > 0
            {
                let pv_u = u32::try_from(pv).unwrap_or(0);
                if pv_u == deg {
                    return rad;
                }
                if deg.is_multiple_of(pv_u) && pv_u > 0 {
                    return make_root(deg / pv_u, &rad);
                }
            }
            Expr::pow(nb, ne)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let arg = normalize_back(&args[0], map);
            if let MapKind::Radicals { k1, l1, k2, l2 } = map
                && k1.is_multiple_of(2)
                && k2.is_multiple_of(2)
                && eval::eval_diff_is_zero(&arg, &Expr::mul(vec![l1.clone(), l2.clone()]))
            {
                return Expr::mul(vec![
                    Expr::func(FuncKind::Sqrt, vec![l1.clone()]),
                    Expr::func(FuncKind::Sqrt, vec![l2.clone()]),
                ]);
            }
            Expr::func(FuncKind::Sqrt, vec![arg])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| normalize_back(x, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| normalize_back(x, map)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, normalize_back(l, map), normalize_back(r, map)),
        other => other.clone(),
    }
}

fn collect_two_radicals(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<MapKind> {
    let mut raw = Vec::new();
    for r in rows {
        walk_radicals(r, vars, &mut raw);
    }
    let mut grouped: Vec<(u32, Expr)> = Vec::new();
    for (deg, rad) in raw {
        if let Some(e) = grouped
            .iter_mut()
            .find(|(_, g)| eval::eval_diff_is_zero(g, &rad))
        {
            e.0 = e.0.max(deg);
        } else {
            grouped.push((deg, rad));
        }
    }
    if grouped.len() != 2 {
        return None;
    }
    let (a1, b1, _) = affine_rat(&grouped[0].1, vars)?;
    let (a2, b2, _) = affine_rat(&grouped[1].1, vars)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    (!det.is_zero()).then(|| MapKind::Radicals {
        k1: grouped[0].0,
        l1: grouped[0].1.clone(),
        k2: grouped[1].0,
        l2: grouped[1].1.clone(),
    })
}

fn walk_radicals(e: &Expr, vars: &[SymbolId; 2], out: &mut Vec<(u32, Expr)>) {
    if let Some((k, r)) = as_root(e)
        && !r.free_symbols().is_empty()
        && affine_rat(&r, vars).is_some()
    {
        out.push((k, r));
    }
    let _ = e.any_child(|c| {
        walk_radicals(c, vars, out);
        false
    });
}

fn as_root(e: &Expr) -> Option<(u32, Expr)> {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some((2, a[0].clone())),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let k = u32::try_from(exact_eval::as_int(&a[0])?.to_i64()?).ok()?;
            (2..=6).contains(&k).then(|| (k, a[1].clone()))
        }
        _ => None,
    }
}

fn affine_rat(e: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat)> {
    let p = MultiPoly::from_expr(e).ok()??;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (m, coeff) in p.terms() {
        if m.is_empty() {
            c = c.checked_add(coeff).ok()?;
        } else if m.len() == 1 {
            let (s, d) = m.first_key_value()?;
            if *d != 1 {
                return None;
            }
            if s == &vars[0] {
                a = a.checked_add(coeff).ok()?;
            } else if s == &vars[1] {
                b = b.checked_add(coeff).ok()?;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    Some((a, b, c))
}

fn extract_uv_pairs(ans: &Answer, u: &SymbolId, v: &SymbolId) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => Some(vec![(
            exact_eval::constant_expr_value(assignments.get(u)?)?,
            exact_eval::constant_expr_value(assignments.get(v)?)?,
        )]),
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => tuples
            .iter()
            .map(|t| {
                Some((
                    exact_eval::constant_expr_value(t.get(u)?)?,
                    exact_eval::constant_expr_value(t.get(v)?)?,
                ))
            })
            .collect(),
        _ => None,
    }
}

fn invert_uv_pairs(
    pairs: &[(QuadSurd, QuadSurd)],
    vars: &[SymbolId; 2],
    map: &MapKind,
    rows: &[Expr],
) -> Option<Vec<Tuple>> {
    let mut out: Vec<Tuple> = Vec::new();
    for (uv, vv) in pairs {
        for (x, y) in invert_one(uv, vv, vars, map)? {
            let mut t = Tuple::new();
            t.insert(vars[0].clone(), x.to_expr());
            t.insert(vars[1].clone(), y.to_expr());
            if rows.iter().all(|r| satisfies(r, &t))
                && !out.iter().any(|p| tuples_equivalent(p, &t, vars))
            {
                out.push(t);
            }
        }
    }
    Some(out)
}

fn invert_one(
    uv: &QuadSurd,
    vv: &QuadSurd,
    vars: &[SymbolId; 2],
    map: &MapKind,
) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    let one = QuadSurd::from_rat(&Rat::one());
    match map {
        MapKind::Recip => {
            if uv.is_zero() || vv.is_zero() {
                return Some(Vec::new());
            }
            Some(vec![(one.checked_div(uv).ok()?, one.checked_div(vv).ok()?)])
        }
        MapKind::Power(k, m) => {
            if (k.is_multiple_of(2) && uv.sign_real().ok()?.is_lt())
                || (m.is_multiple_of(2) && vv.sign_real().ok()?.is_lt())
            {
                return Some(Vec::new());
            }
            let xs = nth_roots(uv, *k)?;
            let ys = nth_roots(vv, *m)?;
            let mut res = Vec::new();
            for x in &xs {
                for y in &ys {
                    res.push((x.clone(), y.clone()));
                }
            }
            Some(res)
        }
        MapKind::Radicals { k1, l1, k2, l2 } => {
            if (k1.is_multiple_of(2) && uv.sign_real().ok()?.is_lt())
                || (k2.is_multiple_of(2) && vv.sign_real().ok()?.is_lt())
            {
                return Some(Vec::new());
            }
            let (r1, r2) = (uv.checked_pow(*k1).ok()?, vv.checked_pow(*k2).ok()?);
            let (a1, b1, c1) = affine_rat(l1, vars)?;
            let (a2, b2, c2) = affine_rat(l2, vars)?;
            let d1 = r1.checked_sub(&QuadSurd::from_rat(&c1)).ok()?;
            let d2 = r2.checked_sub(&QuadSurd::from_rat(&c2)).ok()?;
            let det = QuadSurd::from_rat(
                &a1.checked_mul(&b2)
                    .ok()?
                    .checked_sub(&a2.checked_mul(&b1).ok()?)
                    .ok()?,
            );
            let xv = d1
                .checked_mul(&QuadSurd::from_rat(&b2))
                .ok()?
                .checked_sub(&d2.checked_mul(&QuadSurd::from_rat(&b1)).ok()?)
                .ok()?
                .checked_div(&det)
                .ok()?;
            let yv = QuadSurd::from_rat(&a1)
                .checked_mul(&d2)
                .ok()?
                .checked_sub(&QuadSurd::from_rat(&a2).checked_mul(&d1).ok()?)
                .ok()?
                .checked_div(&det)
                .ok()?;
            Some(vec![(xv, yv)])
        }
    }
}

fn nth_roots(v: &QuadSurd, k: u32) -> Option<Vec<QuadSurd>> {
    if k == 1 {
        return Some(vec![v.clone()]);
    }
    if k == 2 {
        if v.sign_real().ok()?.is_lt() {
            return Some(Vec::new());
        }
        if v.is_zero() {
            return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
        }
        if !v.b().is_zero() {
            return None;
        }
        let s = QuadSurd::from_sqrt_rat(v.a()).ok()?;
        let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok()?;
        return Some(vec![neg, s]);
    }
    if k == 3 && v.b().is_zero() {
        return Some(vec![QuadSurd::from_rat(&exact_eval_root::exact_rat_root(
            v.a(),
            3,
        )?)]);
    }
    None
}
