//! Periodic absolute-value and radical trigonometric equation helpers
//! (including half-angle radical reduction `sqrt(c +- c*cos(2u)) -> sqrt(2c)*|cos/sin u|`).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::common::{
    Family, diff_expr, flatten_add, flatten_mul, map_expr, neg_expr, prod_expr, sum_expr,
};
use super::ms::{ms_sqrt_quad, ms_to_quad};
use super::poly::{solve_periodic_eq, split_ms_coeff};

pub(super) fn try_periodic_abs_eq(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let diff = simplify_half_angle_radicals(&diff_expr(fl, fr));
    let abs_nodes = collect_func_nodes(&diff, FuncKind::Abs, var);
    if abs_nodes.is_empty() || abs_nodes.len() > 2 {
        return None;
    }
    let mut out = Vec::new();
    for mask in 0..(1usize << abs_nodes.len()) {
        let mut branch = diff.clone();
        for (i, inner) in abs_nodes.iter().enumerate() {
            let target = Expr::func(FuncKind::Abs, vec![inner.clone()]);
            let repl = if (mask >> i) & 1 == 0 {
                inner.clone()
            } else {
                neg_expr(inner.clone())
            };
            branch = map_expr(&branch, &mut |e| (e == &target).then(|| repl.clone()));
        }
        if let Some(fams) = solve_periodic_eq(&Expr::rel(RelOp::Eq, branch, Expr::int(0)), var) {
            out.extend(fams);
        }
    }
    Some(out)
}

pub(super) fn try_periodic_radical_eq(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let (sl, sr) = (
        simplify_half_angle_radicals(fl),
        simplify_half_angle_radicals(fr),
    );
    if (sl != *fl || sr != *fr)
        && let Some(fams) = try_periodic_abs_eq(&sl, &sr, var)
    {
        return Some(fams);
    }
    let diff = diff_expr(&sl, &sr);
    let sqrts = collect_func_nodes(&diff, FuncKind::Sqrt, var);
    if sqrts.len() == 1 {
        return solve_one_sqrt_periodic(&diff, &sqrts[0], var);
    }
    if sqrts.len() == 2
        && let (Expr::Func(FuncKind::Sqrt, la), Expr::Func(FuncKind::Sqrt, ra)) = (&sl, &sr)
        && la.len() == 1
        && ra.len() == 1
    {
        return solve_periodic_eq(&Expr::rel(RelOp::Eq, la[0].clone(), ra[0].clone()), var);
    }
    None
}

fn solve_one_sqrt_periodic(diff: &Expr, rad: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let sq = Expr::func(FuncKind::Sqrt, vec![rad.clone()]);
    let mut terms = Vec::new();
    flatten_add(&canon_expand(diff).ok()?, &mut terms);
    let (mut coeff_sq, mut rest) = (Vec::new(), Vec::new());
    for t in terms {
        let mut facs = Vec::new();
        flatten_mul(&t, &mut facs);
        if let Some(pos) = facs.iter().position(|f| f == &sq) {
            facs.remove(pos);
            coeff_sq.push(prod_expr(facs));
        } else {
            rest.push(t);
        }
    }
    if coeff_sq.is_empty() {
        return None;
    }
    let squared = diff_expr(
        &Expr::mul(vec![
            Expr::pow(sum_expr(coeff_sq), Expr::int(2)),
            rad.clone(),
        ]),
        &Expr::pow(sum_expr(rest), Expr::int(2)),
    );
    solve_periodic_eq(&Expr::rel(RelOp::Eq, squared, Expr::int(0)), var)
}

/// Rewrites `sqrt(c +- c*cos(2u)) -> sqrt(2c)*|cos/sin(u)|`.
fn simplify_half_angle_radicals(expr: &Expr) -> Expr {
    map_expr(expr, &mut |e| {
        let Expr::Func(FuncKind::Sqrt, a) = e else {
            return None;
        };
        if a.len() != 1 {
            return None;
        }
        let mut terms = Vec::new();
        flatten_add(&canon_expand(&a[0]).ok()?, &mut terms);
        if terms.len() != 2 {
            return None;
        }
        for (ci, ti) in [(0, 1), (1, 0)] {
            let cv = QuadSurd::try_from_expr(&terms[ci]).ok().flatten()?;
            if cv.sign_real().ok()? != core::cmp::Ordering::Greater {
                continue;
            }
            let (mc, core) = split_ms_coeff(&terms[ti])?;
            let cq = ms_to_quad(&mc)?;
            let Expr::Func(FuncKind::Cos, ca) = core else {
                continue;
            };
            if ca.len() != 1 {
                continue;
            }
            let same = cq == cv;
            let opp = cq == QuadSurd::from_rat(&Rat::zero()).checked_sub(&cv).ok()?;
            if !same && !opp {
                continue;
            }
            let two_c = cv
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
            let scale = ms_sqrt_quad(&two_c)?.to_expr();
            let half_u = canon(&Expr::mul(vec![Expr::rat(1, 2), ca[0].clone()])).ok()?;
            let fk = if same { FuncKind::Cos } else { FuncKind::Sin };
            return Some(Expr::mul(vec![
                scale,
                Expr::func(FuncKind::Abs, vec![Expr::func(fk, vec![half_u])]),
            ]));
        }
        None
    })
}

fn collect_func_nodes(expr: &Expr, target: FuncKind, var: &SymbolId) -> Vec<Expr> {
    let mut out = Vec::new();
    let _ = map_expr(expr, &mut |e| {
        if let Expr::Func(k, a) = e
            && *k == target
            && a.len() == 1
            && a[0].free_symbols().contains(var)
            && !out.contains(&a[0])
        {
            out.push(a[0].clone());
        }
        None
    });
    out
}
