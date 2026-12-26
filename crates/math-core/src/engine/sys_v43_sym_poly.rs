//! Exact v4.3.0 product-with-radical/factor branching and symmetric/cyclic
//! pairwise-difference polynomial factoring routes.
#![forbid(unsafe_code)]

use crate::ast::{
    BranchConnector, CaseItem, CaseSplitKind, Domain, Expr, FuncKind, Opts, RelOp, Solution,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::poly::mfactor::factor_multipoly;
use crate::poly::multivar::MultiPoly;

use super::eval::{exact_eq_holds, rat_from_expr, tuple_satisfies_all};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, diff_expr, extract_tuples, solve_sub_clean, sub_expr, sub_one,
    subproof_from,
};

/// Attempts product branching, pairwise-difference symmetric/cyclic factoring,
/// cyclic monotone cubic, and underdetermined SOS polynomial routes.
pub(super) fn try_solve_sym_poly(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if let Some(sol) = solve_product_branch(input, items, vars, opts)? {
        return Ok(Some(sol));
    }
    if let Some(sol) = solve_pairwise_diff_poly(input, items, vars, opts)? {
        return Ok(Some(sol));
    }
    super::sym_sos::try_solve_cyclic_or_sos(input, items, vars, opts)
}

/// Route R3: Product-with-radical or factored zero-product row branching (`F1 * F2 = 0`).
fn solve_product_branch(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != 2 || vars.len() != 2 {
        return Ok(None);
    }
    for (prod_idx, other_idx) in [(0, 1), (1, 0)] {
        let Some(factors) = extract_zero_product(&rows[prod_idx]) else {
            continue;
        };
        if !(2..=4).contains(&factors.len()) {
            continue;
        }
        let mut domain = Domain::real();
        collect_intrinsic_guards(input, &mut domain);
        if let Some((branches, tuples)) =
            run_product_branches(rows, &rows[other_idx], vars, &factors, &domain, opts)
        {
            let detail = Some(StepDetail::CaseSplit {
                kind: CaseSplitKind::PiecewiseIntervals,
                connector: BranchConnector::Or,
                items: branches,
            });
            return Ok(Some(build_tuple_solution(
                input,
                vars.to_vec(),
                tuples,
                domain,
                "sys_v43_rad_product",
                vec![Expr::int(i64::try_from(prod_idx).unwrap_or(0))],
                detail,
            )));
        }
    }
    Ok(None)
}

fn run_product_branches(
    rows: &[Expr],
    other: &Expr,
    vars: &[SymbolId],
    factors: &[Expr],
    domain: &Domain,
    opts: &Opts,
) -> Option<(Vec<CaseItem>, Vec<Tuple>)> {
    let (mut branches, mut out) = (Vec::new(), Vec::new());
    for f in factors {
        let f_eq = Expr::rel(RelOp::Eq, unwrap_zero_factor(f), Expr::int(0));
        let sub_sol = solve_sub_clean(&Expr::system(vec![f_eq.clone(), other.clone()]), opts)?;
        for t in extract_tuples(&sub_sol.answer, vars)? {
            if tuple_satisfies_all(rows, &t, domain) {
                out.push(t);
            }
        }
        branches.push(CaseItem::Branch {
            guard: Some(f_eq),
            subproof: Box::new(subproof_from(sub_sol)),
        });
    }
    Some((branches, out))
}

fn extract_zero_product(eq: &Expr) -> Option<Vec<Expr>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let side = if exact_eq_holds(r, &Expr::int(0)) {
        l.as_ref()
    } else if exact_eq_holds(l, &Expr::int(0)) {
        r.as_ref()
    } else {
        return None;
    };
    let Expr::Mul(xs) = side else { return None };
    let sym_factors: Vec<Expr> = xs
        .iter()
        .filter(|x| !x.free_symbols().is_empty())
        .cloned()
        .collect();
    (sym_factors.len() >= 2).then_some(sym_factors)
}

fn unwrap_zero_factor(f: &Expr) -> Expr {
    match f {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => xs[0].clone(),
        Expr::Pow(b, exp) if rat_from_expr(exp).is_some_and(|r| r.is_positive()) => {
            b.as_ref().clone()
        }
        _ => f.clone(),
    }
}

/// Route S1: Symmetric/cyclic pairwise-difference polynomial factoring (2x2 & 3x3).
fn solve_pairwise_diff_poly(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != vars.len() {
        return Ok(None);
    }
    let Some(polys) = rows.iter().map(eq_to_multipoly).collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    for i in 0..polys.len() {
        for j in (i + 1)..polys.len() {
            let diff = polys[i].checked_sub(&polys[j])?;
            let Some(factors) = factor_diff_poly(&diff, vars)? else {
                continue;
            };
            if !(2..=4).contains(&factors.len()) {
                continue;
            }
            if let Some(sol) =
                solve_factor_branches(input, rows, &polys, vars, &factors, (i, j), &domain, opts)?
            {
                return Ok(Some(sol));
            }
        }
    }
    Ok(None)
}

fn factor_diff_poly(
    diff: &MultiPoly,
    vars: &[SymbolId],
) -> Result<Option<Vec<MultiPoly>>, Unsupported> {
    if diff.is_zero() {
        return Ok(None);
    }
    if let Some(fac) = factor_multipoly(diff)? {
        let out: Vec<MultiPoly> = fac.factors.into_iter().map(|(p, _)| p).collect();
        if out.len() >= 2 {
            return Ok(Some(out));
        }
    }
    for a in 0..vars.len() {
        for b in (a + 1)..vars.len() {
            let (va, vb) = (
                MultiPoly::var(vars[a].clone()),
                MultiPoly::var(vars[b].clone()),
            );
            for lin in [va.checked_sub(&vb)?, va.checked_add(&vb)?] {
                if let Some(quot) = diff.exact_div_by(&lin)?
                    && quot.as_constant().is_none()
                {
                    return Ok(Some(vec![lin, quot]));
                }
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn solve_factor_branches(
    input: &Expr,
    rows: &[Expr],
    polys: &[MultiPoly],
    vars: &[SymbolId],
    factors: &[MultiPoly],
    pair: (usize, usize),
    domain: &Domain,
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let (mut branches, mut out) = (Vec::new(), Vec::new());
    for f in factors {
        let Some((branch, ts)) = run_one_factor_branch(rows, polys, vars, f, pair.1, domain, opts)?
        else {
            return Ok(None);
        };
        out.extend(ts);
        branches.push(branch);
    }
    let detail = Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::PiecewiseIntervals,
        connector: BranchConnector::Or,
        items: branches,
    });
    let args = vec![
        Expr::int(i64::try_from(pair.0).unwrap_or(0)),
        Expr::int(i64::try_from(pair.1).unwrap_or(1)),
    ];
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        out,
        domain.clone(),
        "sys_v43_sym_diff",
        args,
        detail,
    )))
}

fn run_one_factor_branch(
    rows: &[Expr],
    polys: &[MultiPoly],
    vars: &[SymbolId],
    factor: &MultiPoly,
    drop_idx: usize,
    domain: &Domain,
    opts: &Opts,
) -> Result<Option<(CaseItem, Vec<Tuple>)>, Unsupported> {
    let Some((elim_var, elim_expr)) = isolate_linear_var_poly(factor, vars) else {
        return Ok(None);
    };
    let rem_vars: Vec<SymbolId> = vars.iter().filter(|v| *v != &elim_var).cloned().collect();
    let mut sub_eqs = Vec::new();
    for (idx, p) in polys.iter().enumerate() {
        if idx == drop_idx {
            continue;
        }
        let subbed = canon(&sub_one(&p.to_expr(), &elim_var, &elim_expr))?;
        sub_eqs.push(Expr::rel(RelOp::Eq, subbed, Expr::int(0)));
    }
    let prob = if sub_eqs.len() == 1 {
        sub_eqs.remove(0)
    } else {
        Expr::system(sub_eqs)
    };
    let Some(sub_sol) = solve_sub_clean(&prob, opts) else {
        return Ok(None);
    };
    let Some(ts) = extract_tuples(&sub_sol.answer, &rem_vars) else {
        return Ok(None);
    };
    let mut kept = Vec::new();
    for mut t in ts {
        let val = canon(&sub_expr(&elim_expr, &t))?;
        t.insert(elim_var.clone(), val);
        if tuple_satisfies_all(rows, &t, domain) {
            kept.push(t);
        }
    }
    let branch = CaseItem::Branch {
        guard: Some(Expr::rel(RelOp::Eq, factor.to_expr(), Expr::int(0))),
        subproof: Box::new(subproof_from(sub_sol)),
    };
    Ok(Some((branch, kept)))
}

pub(super) fn isolate_linear_var_poly(
    poly: &MultiPoly,
    vars: &[SymbolId],
) -> Option<(SymbolId, Expr)> {
    for v in vars {
        let coeffs = poly.coeffs_in(v);
        if coeffs.keys().any(|&d| d > 1) {
            continue;
        }
        let c1 = coeffs.get(&1)?.as_constant()?;
        if c1.is_zero() {
            continue;
        }
        let c0 = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let scale = c1.checked_recip().ok()?.neg_val();
        return Some((v.clone(), c0.checked_scale(&scale).ok()?.to_expr()));
    }
    None
}

pub(super) fn eq_to_multipoly(eq: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    MultiPoly::from_expr(&diff_expr(l, r)).ok().flatten()
}
