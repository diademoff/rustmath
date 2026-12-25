//! Homogeneous degree-d (2 <= d <= 4) 2x2 polynomial system solver:
//! `{H_1(x, y) = c_1, H_2(x, y) = c_2}` via ratio `t = y/x` reduction
//! `c_2 * H_1(1, t) - c_1 * H_2(1, t) = 0` (`sk_2_187`, `sk_2_194`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Obligation, Opts, RelOp, StepDetail, StepKind,
    SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_ext2::{Tuple, tuple_satisfies};
use super::m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines};

/// Attempts to solve a 2x2 homogeneous-plus-constant system of common degree `2..=4`.
pub(super) fn solve(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let t_sym = SymbolId::new("t_s");
    if vars.contains(&t_sym) {
        return None;
    }
    let (h1, c1, d1) = parse_homog_row(&rows[0], vars)?;
    let (h2, c2, d2) = parse_homog_row(&rows[1], vars)?;
    if d1 != d2 || !(2..=4).contains(&d1) || (c1.is_zero() && c2.is_zero()) {
        return None;
    }
    let ratio_poly = build_ratio_poly(&h1, &c1, &h2, &c2, vars)?;
    if ratio_poly.degree().is_none_or(|d| d == 0 || d > 4) {
        return None;
    }
    let t_eq = canon(&Expr::rel(
        RelOp::Eq,
        ratio_poly.to_expr(&t_sym),
        Expr::int(0),
    ))
    .ok()?;
    let sub_sol = crate::solve(&t_eq, &Opts::new().with_target_var(t_sym.clone())).ok()?;
    if sub_sol.confidence != Confidence::Proved {
        return None;
    }
    let t_roots = match &sub_sol.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots
            .iter()
            .map(|r| QuadSurd::try_from_expr(&r.expr).ok().flatten())
            .collect::<Option<Vec<_>>>()?,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Vec::new(),
        _ => return None,
    };
    let tuples = collect_homog_tuples(&h1, &c1, &h2, &c2, d1, vars, &t_roots, rows)?;
    if tuples.len() > 8 {
        return None;
    }
    Some(build_outcome(sub_sol, &t_sym, vars, tuples))
}

#[allow(clippy::too_many_arguments)]
fn collect_homog_tuples(
    h1: &MultiPoly,
    c1: &Rat,
    h2: &MultiPoly,
    c2: &Rat,
    deg: u32,
    vars: &[SymbolId; 2],
    t_roots: &[QuadSurd],
    rows: &[Expr],
) -> Option<Vec<Tuple>> {
    let mut kept = BTreeSet::new();
    // Check x = 0 case: h1(0, 1) * y^d = c1 and h2(0, 1) * y^d = c2.
    let v1_0 = eval_homog_at(h1, vars, &Rat::zero(), &Rat::one())?;
    let v2_0 = eval_homog_at(h2, vars, &Rat::zero(), &Rat::one())?;
    let compat0 = v1_0.checked_mul(c2).ok()? == v2_0.checked_mul(c1).ok()?;
    let rhs0 = if !compat0 {
        None
    } else if !v1_0.is_zero() {
        Some(c1.checked_div(&v1_0).ok()?)
    } else if !v2_0.is_zero() {
        Some(c2.checked_div(&v2_0).ok()?)
    } else {
        None
    };
    if let Some(yd) = rhs0 {
        for y0 in real_nth_roots(&QuadSurd::from_rat(&yd), deg)? {
            let mut t = Tuple::new();
            t.insert(vars[0].clone(), Expr::int(0));
            t.insert(vars[1].clone(), canon(&y0.to_expr()).ok()?);
            if rows.iter().all(|r| tuple_satisfies(r, &t)) {
                kept.insert(t);
            }
        }
    }
    // Check x != 0 with y = t * x.
    for tv in t_roots {
        let a1 = eval_homog_1t(h1, vars, tv)?;
        let a2 = eval_homog_1t(h2, vars, tv)?;
        let xd = if !a1.is_zero() {
            QuadSurd::from_rat(c1).checked_div(&a1).ok()?
        } else if !a2.is_zero() {
            QuadSurd::from_rat(c2).checked_div(&a2).ok()?
        } else if c1.is_zero() && c2.is_zero() {
            return None;
        } else {
            continue;
        };
        for x0 in real_nth_roots(&xd, deg)? {
            let y0 = x0.checked_mul(tv).ok()?;
            let mut tup = Tuple::new();
            tup.insert(vars[0].clone(), canon(&x0.to_expr()).ok()?);
            tup.insert(vars[1].clone(), canon(&y0.to_expr()).ok()?);
            if rows.iter().all(|r| tuple_satisfies(r, &tup)) {
                kept.insert(tup);
            }
        }
    }
    Some(kept.into_iter().collect())
}

fn parse_homog_row(row: &Expr, vars: &[SymbolId; 2]) -> Option<(MultiPoly, Rat, u32)> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let p = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    let mut c = Rat::zero();
    let mut deg: Option<u32> = None;
    for (mono, coeff) in p.terms() {
        let td: u32 = mono.values().copied().sum();
        if td == 0 {
            c = coeff.neg_val();
        } else {
            if mono.keys().any(|s| !vars.contains(s)) {
                return None;
            }
            match deg {
                None => deg = Some(td),
                Some(prev) if prev != td => return None,
                _ => {}
            }
        }
    }
    let d = deg?;
    let h = p.checked_add(&MultiPoly::constant(c.clone())).ok()?;
    Some((h, c, d))
}

fn build_ratio_poly(
    h1: &MultiPoly,
    c1: &Rat,
    h2: &MultiPoly,
    c2: &Rat,
    vars: &[SymbolId; 2],
) -> Option<UniPoly> {
    let comb = h1
        .checked_scale(c2)
        .ok()?
        .checked_sub(&h2.checked_scale(c1).ok()?)
        .ok()?;
    let d = usize::try_from(comb.degree_in(&vars[1])).ok()?;
    let mut coeffs = vec![Rat::zero(); d + 1];
    for (mono, coeff) in comb.terms() {
        let dy = usize::try_from(mono.get(&vars[1]).copied().unwrap_or(0)).ok()?;
        coeffs[dy] = coeffs[dy].checked_add(coeff).ok()?;
    }
    UniPoly::from_coeffs(coeffs).ok()
}

fn eval_homog_at(h: &MultiPoly, vars: &[SymbolId; 2], xv: &Rat, yv: &Rat) -> Option<Rat> {
    let map = std::collections::BTreeMap::from([
        (vars[0].clone(), xv.clone()),
        (vars[1].clone(), yv.clone()),
    ]);
    h.eval(&map).ok()
}

fn eval_homog_1t(h: &MultiPoly, vars: &[SymbolId; 2], tv: &QuadSurd) -> Option<QuadSurd> {
    let mut acc = QuadSurd::from_rat(&Rat::zero());
    for (mono, coeff) in h.terms() {
        let dy = mono.get(&vars[1]).copied().unwrap_or(0);
        let mut p = QuadSurd::from_rat(coeff);
        for _ in 0..dy {
            p = p.checked_mul(tv).ok()?;
        }
        acc = acc.checked_add(&p).ok()?;
    }
    Some(acc)
}

fn real_nth_roots(val: &QuadSurd, k: u32) -> Option<Vec<QuadSurd>> {
    if val.is_zero() {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    }
    let ord = val.sign_real().ok()?;
    if k.is_multiple_of(2) && ord.is_lt() {
        return Some(Vec::new());
    }
    if !val.b().is_zero() {
        return None;
    }
    let r = val.a();
    match k {
        2 => {
            let s = QuadSurd::from_sqrt_rat(r).ok()?;
            let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok()?;
            Some(vec![neg, s])
        }
        3 => {
            let sign = if r.is_negative() { -1_i64 } else { 1_i64 };
            let mag = if r.is_negative() {
                r.neg_val()
            } else {
                r.clone()
            };
            let n = exact_int_root(mag.numer().to_i64()?, 3)?;
            let d = exact_int_root(mag.denom().to_i64()?, 3)?;
            let rt = Rat::new(
                crate::num::Int::from_i64(sign * n),
                crate::num::Int::from_i64(d),
            )
            .ok()?;
            Some(vec![QuadSurd::from_rat(&rt)])
        }
        4 => {
            let s1 = r.checked_exact_sqrt().ok()??;
            let s2 = QuadSurd::from_sqrt_rat(&s1).ok()?;
            let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&s2).ok()?;
            Some(vec![neg, s2])
        }
        _ => None,
    }
}

fn exact_int_root(v: i64, k: u32) -> Option<i64> {
    if v < 0 {
        return None;
    }
    let approx = (v as f64).powf(1.0 / f64::from(k)).round() as i64;
    ((approx.saturating_sub(2).max(0))..=(approx.saturating_add(2)))
        .find(|&cand| cand.checked_pow(k) == Some(v))
}

fn build_outcome(
    sub_sol: crate::ast::Solution,
    t_sym: &SymbolId,
    vars: &[SymbolId; 2],
    tuples: Vec<Tuple>,
) -> KernelOutcome {
    let red_prob = sub_sol.problem.clone();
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
    let mut main = outcome(
        red_prob.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.step.kind = StepKind::Transform;
    main.step.rule = Some("kernel_eliminate_variable");

    let mut solve_step = outcome(
        red_prob.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(t_sym.clone())],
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
        let mut back = outcome(red_prob, Obligation::NonlinearSystemProof, None, Vec::new()).step;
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
