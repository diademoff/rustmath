//! General 2x2 polynomial/rational system solver via exact Sylvester resultant
//! (`Res_y(P, Q) = 0`) over `UniPoly(x)` using fraction-free Bareiss elimination.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, Obligation, Opts, RelOp,
    StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_ext2::{Tuple, tuple_satisfies};
use super::m2_sys_nonlinear_forms::substitute;
use super::m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines};

/// Attempts to solve a 2x2 polynomial/rational system via exact Sylvester resultant.
pub(super) fn solve(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let mut guards = Vec::new();
    let p = row_to_poly(&rows[0], &mut guards)?;
    let q = row_to_poly(&rows[1], &mut guards)?;
    let (elim, keep) = choose_var_order(&p, &q, vars)?;
    let res = sylvester_resultant(&p, &q, elim, keep)?;
    res.degree()?;
    let sf = squarefree_monic(&res)?;
    if sf.degree().is_none_or(|d| d == 0 || d > 8) {
        return None;
    }
    let res_eq = canon(&Expr::rel(RelOp::Eq, sf.to_expr(keep), Expr::int(0))).ok()?;
    let sub_sol = crate::solve(&res_eq, &Opts::new().with_target_var(keep.clone())).ok()?;
    if sub_sol.confidence != Confidence::Proved {
        return None;
    }
    let x_roots = match &sub_sol.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots.iter().map(|r| r.expr.clone()).collect::<Vec<_>>(),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Vec::new(),
        _ => return None,
    };
    let tuples = back_sub_all(&p, &q, rows, &guards, keep, elim, &x_roots)?;
    if tuples.len() > 8 {
        return None;
    }
    Some(build_outcome(sub_sol, keep, guards, vars, tuples))
}

fn choose_var_order<'a>(
    p: &MultiPoly,
    q: &MultiPoly,
    vars: &'a [SymbolId; 2],
) -> Option<(&'a SymbolId, &'a SymbolId)> {
    let (dx_p, dy_p) = (p.degree_in(&vars[0]), p.degree_in(&vars[1]));
    let (dx_q, dy_q) = (q.degree_in(&vars[0]), q.degree_in(&vars[1]));
    if (1..=4).contains(&dy_p) && (1..=4).contains(&dy_q) && dx_p <= 4 && dx_q <= 4 {
        return Some((&vars[1], &vars[0]));
    }
    if (1..=4).contains(&dx_p) && (1..=4).contains(&dx_q) && dy_p <= 4 && dy_q <= 4 {
        return Some((&vars[0], &vars[1]));
    }
    None
}

fn back_sub_all(
    p: &MultiPoly,
    q: &MultiPoly,
    rows: &[Expr],
    guards: &[Constraint],
    keep: &SymbolId,
    elim: &SymbolId,
    x_roots: &[Expr],
) -> Option<Vec<Tuple>> {
    let p_expr = p.to_expr();
    let q_expr = q.to_expr();
    let mut kept = BTreeSet::new();
    for x0 in x_roots {
        let pe = canon(&substitute(&p_expr, keep, x0)).ok()?;
        let qe = canon(&substitute(&q_expr, keep, x0)).ok()?;
        let p_zero = crate::verify::is_no_op(&pe, &Expr::int(0));
        let q_zero = crate::verify::is_no_op(&qe, &Expr::int(0));
        if p_zero && q_zero {
            return None;
        }
        let target_e = if p_zero {
            qe
        } else if q_zero || p.degree_in(elim) <= q.degree_in(elim) {
            pe
        } else {
            qe
        };
        let y_eq = Expr::rel(RelOp::Eq, target_e, Expr::int(0));
        let y_sol = crate::solve(&y_eq, &Opts::new().with_target_var(elim.clone())).ok()?;
        if y_sol.confidence != Confidence::Proved {
            return None;
        }
        let y_roots = match y_sol.answer {
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            } => roots,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            } => Vec::new(),
            _ => return None,
        };
        for yr in y_roots {
            let mut t = Tuple::new();
            t.insert(keep.clone(), x0.clone());
            t.insert(elim.clone(), yr.expr);
            if guards_ok(guards, &t) && rows.iter().all(|r| tuple_satisfies(r, &t)) {
                kept.insert(t);
            }
        }
    }
    Some(kept.into_iter().collect())
}

fn guards_ok(guards: &[Constraint], t: &Tuple) -> bool {
    guards.iter().all(|g| {
        let Constraint::NonZero(e) = g else {
            return true;
        };
        let mut s = e.clone();
        for (k, v) in t {
            s = substitute(&s, k, v);
        }
        crate::verify::constant_expr_surd(&s).is_some_and(|v| !v.is_zero())
    })
}

fn build_outcome(
    sub_sol: crate::ast::Solution,
    keep: &SymbolId,
    guards: Vec<Constraint>,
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
    main.guards = guards;
    main.step.kind = StepKind::Transform;
    main.step.rule = Some("kernel_eliminate_variable");

    let mut solve_step = outcome(
        red_prob.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(keep.clone())],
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

/// Converts a rational equation `lhs = rhs` to cleared-denominator `MultiPoly` + `NonZero` guards.
pub(crate) fn row_to_poly(row: &Expr, guards: &mut Vec<Constraint>) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (nl, dl) = expr_to_frac(l, guards)?;
    let (nr, dr) = expr_to_frac(r, guards)?;
    nl.checked_mul(&dr)
        .ok()?
        .checked_sub(&nr.checked_mul(&dl).ok()?)
        .ok()
}

fn expr_to_frac(e: &Expr, guards: &mut Vec<Constraint>) -> Option<(MultiPoly, MultiPoly)> {
    match e {
        Expr::Int(n) => Some((
            MultiPoly::constant(Rat::from_int(n.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(r) => Some((MultiPoly::constant(r.clone()), MultiPoly::one())),
        Expr::Symbol(s) => Some((MultiPoly::var(s.clone()), MultiPoly::one())),
        Expr::Add(xs) => {
            let mut num = MultiPoly::zero();
            let mut den = MultiPoly::one();
            for x in xs {
                let (nx, dx) = expr_to_frac(x, guards)?;
                num = num
                    .checked_mul(&dx)
                    .ok()?
                    .checked_add(&nx.checked_mul(&den).ok()?)
                    .ok()?;
                den = den.checked_mul(&dx).ok()?;
            }
            Some((num, den))
        }
        Expr::Mul(xs) => {
            let mut num = MultiPoly::one();
            let mut den = MultiPoly::one();
            for x in xs {
                let (nx, dx) = expr_to_frac(x, guards)?;
                num = num.checked_mul(&nx).ok()?;
                den = den.checked_mul(&dx).ok()?;
            }
            Some((num, den))
        }
        Expr::Pow(b, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let ki = k.to_i64()?;
            if !(-4..=4).contains(&ki) {
                return None;
            }
            let (nb, db) = expr_to_frac(b, guards)?;
            if ki == 0 {
                return Some((MultiPoly::one(), MultiPoly::one()));
            }
            let p_num = poly_pow(&nb, ki.unsigned_abs() as u32)?;
            let p_den = poly_pow(&db, ki.unsigned_abs() as u32)?;
            if ki > 0 {
                Some((p_num, p_den))
            } else {
                if !nb.as_constant().is_some() {
                    let g = Constraint::non_zero(canon(&nb.to_expr()).ok()?);
                    if !guards.contains(&g) {
                        guards.push(g);
                    }
                }
                Some((p_den, p_num))
            }
        }
        _ => None,
    }
}

fn poly_pow(p: &MultiPoly, k: u32) -> Option<MultiPoly> {
    let mut acc = MultiPoly::one();
    for _ in 0..k {
        acc = acc.checked_mul(p).ok()?;
    }
    Some(acc)
}

/// Computes `Res_elim(p, q)` as a `UniPoly` in `keep` via exact Bareiss elimination.
pub(crate) fn sylvester_resultant(
    p: &MultiPoly,
    q: &MultiPoly,
    elim: &SymbolId,
    keep: &SymbolId,
) -> Option<UniPoly> {
    let pc = poly_coeffs_in(p, elim, keep)?;
    let qc = poly_coeffs_in(q, elim, keep)?;
    let m = pc.len().checked_sub(1)?;
    let n = qc.len().checked_sub(1)?;
    if m == 0 || n == 0 || m + n > 8 {
        return None;
    }
    let sz = m + n;
    let zero = UniPoly::from_coeffs(Vec::new()).ok()?;
    let mut mat = vec![vec![zero.clone(); sz]; sz];
    for row in 0..n {
        for j in 0..=m {
            mat[row][row + j] = pc[m - j].clone();
        }
    }
    for row in 0..m {
        for j in 0..=n {
            mat[n + row][row + j] = qc[n - j].clone();
        }
    }
    bareiss_det(mat)
}

fn poly_coeffs_in(p: &MultiPoly, elim: &SymbolId, keep: &SymbolId) -> Option<Vec<UniPoly>> {
    let d = usize::try_from(p.degree_in(elim)).ok()?;
    let map = p.coeffs_in(elim);
    let mut out = Vec::with_capacity(d + 1);
    for i in 0..=d {
        let cp = map
            .get(&(i as u32))
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let up = UniPoly::from_expr(&cp.to_expr(), keep).ok()??;
        out.push(up);
    }
    Some(out)
}

fn bareiss_det(mut mat: Vec<Vec<UniPoly>>) -> Option<UniPoly> {
    let n = mat.len();
    let mut sign = false;
    let mut prev = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    for k in 0..n {
        let piv_row = (k..n).find(|&r| mat[r][k].degree().is_some())?;
        if piv_row != k {
            mat.swap(k, piv_row);
            sign = !sign;
        }
        let piv = mat[k][k].clone();
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let prod = piv.checked_mul(&mat[i][j]).ok()?;
                let sub = mat[i][k].checked_mul(&mat[k][j]).ok()?;
                let num = prod.checked_sub(&sub).ok()?;
                let (q, rem) = num.checked_div_rem(&prev).ok()?;
                if rem.degree().is_some() {
                    return None;
                }
                mat[i][j] = q;
            }
            mat[i][k] = UniPoly::from_coeffs(Vec::new()).ok()?;
        }
        prev = piv;
    }
    let det = mat[n - 1][n - 1].clone();
    if sign {
        let neg1 = UniPoly::from_coeffs(vec![Rat::from_i64(-1)]).ok()?;
        det.checked_mul(&neg1).ok()
    } else {
        Some(det)
    }
}

fn squarefree_monic(p: &UniPoly) -> Option<UniPoly> {
    let dp = p.derivative().ok()?;
    let g = unipoly_gcd(p.clone(), dp)?;
    let (sf, rem) = p.checked_div_rem(&g).ok()?;
    if rem.degree().is_some() {
        return None;
    }
    let lc = sf.coeff(sf.degree()?);
    let inv = lc.checked_recip().ok()?;
    let scale = UniPoly::from_coeffs(vec![inv]).ok()?;
    sf.checked_mul(&scale).ok()
}

fn unipoly_gcd(mut a: UniPoly, mut b: UniPoly) -> Option<UniPoly> {
    let mut steps = 0usize;
    while b.degree().is_some() {
        steps += 1;
        if steps > 32 {
            return None;
        }
        let (_, r) = a.checked_div_rem(&b).ok()?;
        a = b;
        b = r;
    }
    Some(a)
}
