//! Bijective 2-atom change-of-variables solver for 2x2 nonlinear systems:
//! - Reciprocal `(1/x, 1/y)`
//! - Pure powers `(x^k, y^m)`
//! - Radical-of-linear pairs `(root(k, L1(x,y)), root(m, L2(x,y)))`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Obligation, Opts, StepDetail, StepKind,
    SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_atoms_rw::{
    affine_coeffs, detect_radical_pair, rewrite_system_with_map,
};
use super::m2_sys_nonlinear_ext2::{Tuple, tuple_satisfies};
use super::m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines};

#[derive(Clone, Debug)]
pub(crate) enum AtomMap {
    Recip,
    Power(u32, u32),
    Radicals {
        k1: u32,
        l1: Expr,
        k2: u32,
        l2: Expr,
    },
}

/// Attempts a bijective 2-atom substitution `(u, v) = (A(x,y), B(x,y))`.
pub(super) fn solve_two_atom(
    problem: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<KernelOutcome> {
    let u = SymbolId::new("u_s");
    let v = SymbolId::new("v_s");
    if vars.contains(&u) || vars.contains(&v) || has_transcendental_var(problem, vars) {
        return None;
    }
    for map in detect_atom_maps(problem, vars) {
        let Some(uv_rows) = rewrite_system_with_map(rows, vars, &map, &u, &v) else {
            continue;
        };
        let uv_sys = Expr::system(uv_rows);
        if uv_sys.free_symbols().iter().any(|s| s != &u && s != &v) {
            continue;
        }
        let Ok(sub_sol) = crate::solve(&uv_sys, &Opts::new()) else {
            continue;
        };
        if sub_sol.confidence != Confidence::Proved || sub_sol.steps.len() > 32 {
            continue;
        }
        let Some(uv_tuples) = extract_uv_tuples(&sub_sol.answer, &u, &v) else {
            continue;
        };
        let Some(xy_tuples) = invert_uv_tuples(&uv_tuples, vars, &map, rows) else {
            continue;
        };
        let uv_prob = sub_sol.problem.clone();
        let subproof = SubProof {
            role: SubProofRole::SystemEliminated,
            problem: sub_sol.problem,
            method: sub_sol.method,
            target_vars: sub_sol.target_vars,
            domain: sub_sol.domain,
            steps: sub_sol.steps,
            answer: sub_sol.answer,
            confidence: sub_sol.confidence,
        };
        let guards = atom_guards(vars, &map);
        return Some(build_atom_outcome(
            uv_prob, &u, subproof, guards, vars, xy_tuples,
        ));
    }
    None
}

fn detect_atom_maps(problem: &Expr, vars: &[SymbolId; 2]) -> Vec<AtomMap> {
    let mut out = Vec::new();
    if has_neg_var_power(problem, vars) {
        out.push(AtomMap::Recip);
    }
    if let Some(rad) = detect_radical_pair(problem, vars) {
        out.push(rad);
    }
    for &(k, m) in &[(3, 3), (2, 2), (1, 2), (2, 1), (1, 3), (3, 1)] {
        if has_power_of(problem, &vars[0], k) && has_power_of(problem, &vars[1], m) {
            out.push(AtomMap::Power(k, m));
        }
    }
    out
}

fn has_transcendental_var(e: &Expr, vars: &[SymbolId; 2]) -> bool {
    match e {
        Expr::Pow(_, exp) if exp.free_symbols().iter().any(|s| vars.contains(s)) => true,
        Expr::Func(
            crate::ast::FuncKind::Ln
            | crate::ast::FuncKind::Log
            | crate::ast::FuncKind::Log10
            | crate::ast::FuncKind::Sin
            | crate::ast::FuncKind::Cos
            | crate::ast::FuncKind::Tan
            | crate::ast::FuncKind::Cot
            | crate::ast::FuncKind::Sec
            | crate::ast::FuncKind::Csc
            | crate::ast::FuncKind::Asin
            | crate::ast::FuncKind::Acos
            | crate::ast::FuncKind::Atan
            | crate::ast::FuncKind::Acot,
            args,
        ) if args
            .iter()
            .any(|a| a.free_symbols().iter().any(|s| vars.contains(s))) =>
        {
            true
        }
        other => other.any_child(|c| has_transcendental_var(c, vars)),
    }
}

fn has_neg_var_power(e: &Expr, vars: &[SymbolId; 2]) -> bool {
    match e {
        Expr::Pow(b, exp)
            if matches!(b.as_ref(), Expr::Symbol(s) if vars.contains(s))
                && matches!(exp.as_ref(), Expr::Int(i) if i.is_negative()) =>
        {
            true
        }
        other => other.any_child(|c| has_neg_var_power(c, vars)),
    }
}

fn has_power_of(e: &Expr, var: &SymbolId, k: u32) -> bool {
    if k == 1 {
        return e.free_symbols().contains(var);
    }
    match e {
        Expr::Pow(b, exp)
            if matches!(b.as_ref(), Expr::Symbol(s) if s == var)
                && matches!(exp.as_ref(), Expr::Int(i) if i.to_i64() == Some(i64::from(k))) =>
        {
            true
        }
        other => other.any_child(|c| has_power_of(c, var, k)),
    }
}

fn extract_uv_tuples(
    answer: &Answer,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => {
            let uv = QuadSurd::try_from_expr(assignments.get(u)?).ok()??;
            let vv = QuadSurd::try_from_expr(assignments.get(v)?).ok()??;
            Some(vec![(uv, vv)])
        }
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => tuples
            .iter()
            .map(|t| {
                let uv = QuadSurd::try_from_expr(t.get(u)?).ok()??;
                let vv = QuadSurd::try_from_expr(t.get(v)?).ok()??;
                Some((uv, vv))
            })
            .collect(),
        _ => None,
    }
}

fn invert_uv_tuples(
    uv_tuples: &[(QuadSurd, QuadSurd)],
    vars: &[SymbolId; 2],
    map: &AtomMap,
    rows: &[Expr],
) -> Option<Vec<Tuple>> {
    let mut out = BTreeSet::new();
    for (uv, vv) in uv_tuples {
        for (xv, yv) in invert_one_pair(uv, vv, vars, map)? {
            let mut tuple = Tuple::new();
            tuple.insert(vars[0].clone(), canon(&xv.to_expr()).ok()?);
            tuple.insert(vars[1].clone(), canon(&yv.to_expr()).ok()?);
            if rows.iter().all(|row| tuple_satisfies(row, &tuple)) {
                out.insert(tuple);
            }
        }
    }
    (out.len() <= 8).then(|| out.into_iter().collect())
}

fn invert_one_pair(
    uv: &QuadSurd,
    vv: &QuadSurd,
    vars: &[SymbolId; 2],
    map: &AtomMap,
) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    let one = QuadSurd::from_rat(&Rat::one());
    match map {
        AtomMap::Recip => {
            if uv.is_zero() || vv.is_zero() {
                return Some(Vec::new());
            }
            Some(vec![(one.checked_div(uv).ok()?, one.checked_div(vv).ok()?)])
        }
        AtomMap::Power(k, m) => {
            if (k.is_multiple_of(2) && uv.sign_real().ok()?.is_lt())
                || (m.is_multiple_of(2) && vv.sign_real().ok()?.is_lt())
            {
                return Some(Vec::new());
            }
            let xs = real_nth_roots(uv, *k)?;
            let ys = real_nth_roots(vv, *m)?;
            let mut pairs = Vec::new();
            for x in &xs {
                for y in &ys {
                    pairs.push((x.clone(), y.clone()));
                }
            }
            Some(pairs)
        }
        AtomMap::Radicals { k1, l1, k2, l2 } => invert_radical_pair(uv, vv, *k1, l1, *k2, l2, vars),
    }
}

fn invert_radical_pair(
    uv: &QuadSurd,
    vv: &QuadSurd,
    k1: u32,
    l1: &Expr,
    k2: u32,
    l2: &Expr,
    vars: &[SymbolId; 2],
) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    if (k1.is_multiple_of(2) && uv.sign_real().ok()?.is_lt())
        || (k2.is_multiple_of(2) && vv.sign_real().ok()?.is_lt())
    {
        return Some(Vec::new());
    }
    let r1 = uv.checked_pow(k1).ok()?;
    let r2 = vv.checked_pow(k2).ok()?;
    let (a1, b1, c1) = affine_coeffs(l1, vars)?;
    let (a2, b2, c2) = affine_coeffs(l2, vars)?;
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

fn real_nth_roots(val: &QuadSurd, k: u32) -> Option<Vec<QuadSurd>> {
    if k == 1 {
        return Some(vec![val.clone()]);
    }
    if k == 2 {
        if val.sign_real().ok()?.is_lt() {
            return Some(Vec::new());
        }
        if val.is_zero() {
            return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
        }
        if !val.b().is_zero() {
            return None;
        }
        let s = QuadSurd::from_sqrt_rat(val.a()).ok()?;
        let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok()?;
        return Some(vec![neg, s]);
    }
    if k == 3 && val.b().is_zero() {
        let r = crate::verify::exact_nth_root_rat(val.a(), 3)?;
        return Some(vec![QuadSurd::from_rat(&r)]);
    }
    None
}

fn atom_guards(vars: &[SymbolId; 2], map: &AtomMap) -> Vec<crate::ast::Constraint> {
    match map {
        AtomMap::Recip => vec![
            crate::ast::Constraint::non_zero(Expr::Symbol(vars[0].clone())),
            crate::ast::Constraint::non_zero(Expr::Symbol(vars[1].clone())),
        ],
        AtomMap::Radicals { k1, l1, k2, l2 } => {
            let mut g = Vec::new();
            if k1.is_multiple_of(2) {
                g.push(crate::ast::Constraint::non_negative(l1.clone()));
            }
            if k2.is_multiple_of(2) {
                g.push(crate::ast::Constraint::non_negative(l2.clone()));
            }
            g
        }
        AtomMap::Power(_, _) => Vec::new(),
    }
}

fn build_atom_outcome(
    uv_sys: Expr,
    u: &SymbolId,
    subproof: SubProof,
    guards: Vec<crate::ast::Constraint>,
    vars: &[SymbolId; 2],
    tuples: Vec<Tuple>,
) -> KernelOutcome {
    let mut main = outcome(
        uv_sys.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.guards = guards;
    main.step.kind = StepKind::Transform;
    main.step.rule = Some("kernel_eliminate_variable");

    let mut solve_step = outcome(
        uv_sys.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(u.clone())],
    )
    .step;
    solve_step.kind = StepKind::Conclusion;
    solve_step.detail = Some(StepDetail::SubProof(Box::new(subproof)));
    main.extra_steps.push((Some(SOLVE_REDUCED), solve_step));

    if tuples.is_empty() {
        main.answer = Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    } else {
        let mut back = outcome(uv_sys, Obligation::NonlinearSystemProof, None, Vec::new()).step;
        back.kind = StepKind::Conclusion;
        back.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
        main.extra_steps.push((Some(BACK_SUB), back));
        main.answer = Some(Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples,
            completeness: Completeness::Complete,
        });
    }
    main
}
