//! Independent TCB verification for 2x2 polynomial/rational systems solved via
//! Sylvester resultant (`Res_y(P, Q) = 0`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, RelOp, Step, StepDetail, SubProofRole,
    SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::ext2::{Tuple, verify_answer_exact, verify_answer_soundness, verify_back_sub_gate};
use super::resultant_surd::{surd_coeffs, surd_poly_gcd, surd_poly_real_roots};
use super::{VerificationContext, check_guards, satisfies, substitute_one, tuples_equivalent};

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    let (p, q) = (row_to_poly(&rows[0])?, row_to_poly(&rows[1])?);
    let free = step.after.free_symbols();
    if free.len() != 1 {
        return None;
    }
    let keep = free.into_iter().next()?;
    let elim = if keep == vars[0] {
        &vars[1]
    } else if keep == vars[1] {
        &vars[0]
    } else {
        return None;
    };
    let claimed = eq_unipoly(&step.after, &keep)?;
    if claimed.degree().is_none_or(|d| d == 0 || d > 8) {
        return None;
    }
    let res = sylvester_resultant(&p, &q, elim, &keep)?;
    if res.degree().is_none() || !squarefree_divides(&res, &claimed) {
        return None;
    }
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
                || step.args != [Expr::Symbol(keep.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            let x_roots = match &proof.answer {
                Answer::RootSet {
                    roots,
                    completeness: Completeness::Complete,
                } => roots.iter().map(|r| r.expr.clone()).collect::<Vec<_>>(),
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                } => Vec::new(),
                _ => return None,
            };
            let expected = verify_y_fibers(ctx, &p, &q, rows, vars, &keep, elim, &x_roots)?;
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_y_fibers(
    ctx: &VerificationContext<'_>,
    p: &MultiPoly,
    q: &MultiPoly,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    keep: &SymbolId,
    elim: &SymbolId,
    x_roots: &[Expr],
) -> Option<Vec<Tuple>> {
    let (pe, qe) = (p.to_expr(), q.to_expr());
    let mut out: Vec<Tuple> = Vec::new();
    for x0 in x_roots {
        let p_sub = substitute_one(&pe, keep, x0);
        let q_sub = substitute_one(&qe, keep, x0);
        let p_c = surd_coeffs(&p_sub, elim)?;
        let q_c = surd_coeffs(&q_sub, elim)?;
        let g = surd_poly_gcd(p_c, q_c)?;
        let y_vals = surd_poly_real_roots(&g)?;
        for y0 in y_vals {
            let mut t = Tuple::new();
            t.insert(keep.clone(), x0.clone());
            t.insert(elim.clone(), y0.to_expr());
            if check_guards(ctx, &t).is_ok()
                && rows.iter().all(|r| satisfies(r, &t))
                && !out.iter().any(|prev| tuples_equivalent(prev, &t, vars))
            {
                out.push(t);
            }
        }
    }
    Some(out)
}

fn eq_unipoly(e: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    UniPoly::from_expr(&diff, var).ok()?
}

fn squarefree_divides(res: &UniPoly, claimed: &UniPoly) -> bool {
    let Ok(dp) = res.derivative() else {
        return false;
    };
    let Some(g) = unipoly_gcd(res.clone(), dp) else {
        return false;
    };
    let Ok((sf, r0)) = res.checked_div_rem(&g) else {
        return false;
    };
    if r0.degree().is_some() || sf.degree().is_none() {
        return false;
    }
    claimed
        .checked_div_rem(&sf)
        .is_ok_and(|(_, rem)| rem.degree().is_none())
}

fn row_to_poly(row: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (nl, dl) = expr_to_frac(l)?;
    let (nr, dr) = expr_to_frac(r)?;
    nl.checked_mul(&dr)
        .ok()?
        .checked_sub(&nr.checked_mul(&dl).ok()?)
        .ok()
}

fn expr_to_frac(e: &Expr) -> Option<(MultiPoly, MultiPoly)> {
    match e {
        Expr::Int(n) => Some((
            MultiPoly::constant(Rat::from_int(n.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(r) => Some((MultiPoly::constant(r.clone()), MultiPoly::one())),
        Expr::Symbol(s) => Some((MultiPoly::var(s.clone()), MultiPoly::one())),
        Expr::Add(xs) => {
            let (mut num, mut den) = (MultiPoly::zero(), MultiPoly::one());
            for x in xs {
                let (nx, dx) = expr_to_frac(x)?;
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
            let (mut num, mut den) = (MultiPoly::one(), MultiPoly::one());
            for x in xs {
                let (nx, dx) = expr_to_frac(x)?;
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
            let (nb, db) = expr_to_frac(b)?;
            if ki == 0 {
                return Some((MultiPoly::one(), MultiPoly::one()));
            }
            let (mut pn, mut pd) = (MultiPoly::one(), MultiPoly::one());
            for _ in 0..ki.unsigned_abs() {
                pn = pn.checked_mul(&nb).ok()?;
                pd = pd.checked_mul(&db).ok()?;
            }
            Some(if ki > 0 { (pn, pd) } else { (pd, pn) })
        }
        _ => None,
    }
}

fn sylvester_resultant(
    p: &MultiPoly,
    q: &MultiPoly,
    elim: &SymbolId,
    keep: &SymbolId,
) -> Option<UniPoly> {
    let pc = poly_coeffs(p, elim, keep)?;
    let qc = poly_coeffs(q, elim, keep)?;
    let (m, n) = (pc.len().checked_sub(1)?, qc.len().checked_sub(1)?);
    if m == 0 || n == 0 || m + n > 8 {
        return None;
    }
    let sz = m + n;
    let zero = UniPoly::from_coeffs(Vec::new()).ok()?;
    let mut mat = vec![vec![zero; sz]; sz];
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

fn poly_coeffs(p: &MultiPoly, elim: &SymbolId, keep: &SymbolId) -> Option<Vec<UniPoly>> {
    let d = usize::try_from(p.degree_in(elim)).ok()?;
    let map = p.coeffs_in(elim);
    let mut out = Vec::with_capacity(d + 1);
    for i in 0..=d {
        let cp = map
            .get(&(i as u32))
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        out.push(UniPoly::from_expr(&cp.to_expr(), keep).ok()??);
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
                let num = piv
                    .checked_mul(&mat[i][j])
                    .ok()?
                    .checked_sub(&mat[i][k].checked_mul(&mat[k][j]).ok()?)
                    .ok()?;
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
        det.checked_mul(&UniPoly::from_coeffs(vec![Rat::from_i64(-1)]).ok()?)
            .ok()
    } else {
        Some(det)
    }
}

fn unipoly_gcd(mut a: UniPoly, mut b: UniPoly) -> Option<UniPoly> {
    for _ in 0..32 {
        if b.degree().is_none() {
            return Some(a);
        }
        let (_, r) = a.checked_div_rem(&b).ok()?;
        a = b;
        b = r;
    }
    None
}
