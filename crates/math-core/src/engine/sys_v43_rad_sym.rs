//! Exact v4.3.0 univariate radical substitution and isolated radical squaring/
//! cubing routes, plus dispatch to 2-radical and symmetric polynomial routes.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    BranchConnector, CaseItem, CaseSplitKind, Domain, Expr, FuncKind, Opts, RelOp, Solution,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::eval::{exact_cmp_real, expr_from_rat, rat_from_expr, tuple_satisfies_all};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, diff_expr, extract_tuples, replace_exact, solve_sub_clean,
    subproof_from,
};

/// Attempts radical system routes and delegates polynomial/product routes to `sym_poly`.
pub(super) fn try_solve_rad_sym(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if !(2..=3).contains(&items.len())
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if !(2..=3).contains(&vars.len()) {
        return Ok(None);
    }
    if has_radical_or_frac_pow(input) {
        if let Some(sol) = solve_univar_radical_row(input, items, &vars, opts)? {
            return Ok(Some(sol));
        }
        if let Some(sol) = solve_isolated_radicals(input, items, &vars, opts)? {
            return Ok(Some(sol));
        }
        if let Some(sol) = super::rad_atoms::solve_two_rad_or_frac(input, items, &vars, opts)? {
            return Ok(Some(sol));
        }
    }
    super::sym_poly::try_solve_sym_poly(input, items, &vars, opts)
}

fn has_radical_or_frac_pow(e: &Expr) -> bool {
    match e {
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, _) => true,
        Expr::Pow(_, exp) => rat_from_expr(exp).is_some_and(|r| !r.is_integer()),
        _ => e.any_child(has_radical_or_frac_pow),
    }
}

/// Route R1a: One row is polynomial in `u = sqrt(R(x, y))`.
fn solve_univar_radical_row(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != 2 || vars.len() != 2 {
        return Ok(None);
    }
    let u = SymbolId::new("__u_rad");
    for (rad_idx, other_idx) in [(0, 1), (1, 0)] {
        let mut rads = BTreeSet::new();
        collect_sqrts(&rows[rad_idx], &mut rads);
        let Some(radicand) = (rads.len() == 1).then(|| rads.into_iter().next()).flatten() else {
            continue;
        };
        let Some(poly) = rewrite_row_in_sqrt_u(&rows[rad_idx], &radicand, &u) else {
            continue;
        };
        let ext = real_roots(&poly)?;
        if ext.unresolved_real {
            continue;
        }
        let mut domain = Domain::real();
        collect_intrinsic_guards(input, &mut domain);
        if let Some((detail, tuples)) = run_rad_univar_branches(
            rows,
            &rows[other_idx],
            vars,
            &radicand,
            &ext.roots,
            &domain,
            opts,
        )? {
            return Ok(Some(build_tuple_solution(
                input,
                vars.to_vec(),
                tuples,
                domain,
                "sys_v43_rad_univar",
                vec![Expr::int(i64::try_from(rad_idx).unwrap_or(0)), radicand],
                detail,
            )));
        }
    }
    Ok(None)
}

type RadBranchesResult = (Option<StepDetail>, Vec<Tuple>);

fn run_rad_univar_branches(
    rows: &[Expr],
    other: &Expr,
    vars: &[SymbolId],
    radicand: &Expr,
    roots: &[(Expr, u8)],
    domain: &Domain,
    opts: &Opts,
) -> Result<Option<RadBranchesResult>, Unsupported> {
    let (mut branches, mut out) = (Vec::new(), Vec::new());
    for (rt, _) in roots {
        if exact_cmp_real(rt, &Expr::int(0)) == Some(Ordering::Less) {
            continue;
        }
        let eq_r = Expr::rel(
            RelOp::Eq,
            radicand.clone(),
            canon(&Expr::pow(rt.clone(), Expr::int(2)))?,
        );
        let Some(sub_sol) = solve_sub_clean(&Expr::system(vec![eq_r.clone(), other.clone()]), opts)
        else {
            return Ok(None);
        };
        let Some(ts) = extract_tuples(&sub_sol.answer, vars) else {
            return Ok(None);
        };
        for t in ts {
            if tuple_satisfies_all(rows, &t, domain) {
                out.push(t);
            }
        }
        branches.push(CaseItem::Branch {
            guard: Some(eq_r),
            subproof: Box::new(subproof_from(sub_sol)),
        });
    }
    let detail = match branches.len() {
        0 => None,
        1 => match branches.remove(0) {
            CaseItem::Branch { subproof, .. } => Some(StepDetail::SubProof(subproof)),
            _ => None,
        },
        _ => Some(StepDetail::CaseSplit {
            kind: CaseSplitKind::PiecewiseIntervals,
            connector: BranchConnector::Or,
            items: branches,
        }),
    };
    Ok(Some((detail, out)))
}

fn rewrite_row_in_sqrt_u(row: &Expr, radicand: &Expr, u: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let sqrt_node = Expr::func(FuncKind::Sqrt, vec![radicand.clone()]);
    let step1 = replace_exact(&diff_expr(l, r), &sqrt_node, &Expr::Symbol(u.clone()));
    let u_sq = Expr::pow(Expr::Symbol(u.clone()), Expr::int(2));
    let step2 = replace_poly_multiple(&step1, radicand, u, &u_sq)?;
    if step2.free_symbols().iter().any(|s| s != u) {
        return None;
    }
    let poly = UniPoly::from_expr(&step2, u).ok()??;
    poly.degree().is_some_and(|d| d >= 1).then_some(poly)
}

fn replace_poly_multiple(expr: &Expr, radicand: &Expr, u: &SymbolId, u_sq: &Expr) -> Option<Expr> {
    let r_poly = MultiPoly::from_expr(radicand).ok()??;
    let e_poly = MultiPoly::from_expr(expr).ok()??;
    if r_poly.is_zero() {
        return None;
    }
    let (mut rem_terms, mut u_terms) = (BTreeMap::new(), Vec::new());
    for (mono, coeff) in e_poly.terms() {
        if mono.contains_key(u) {
            if mono.len() != 1 {
                return None;
            }
            let p = *mono.get(u)?;
            u_terms.push(Expr::mul(vec![
                expr_from_rat(coeff),
                Expr::pow(Expr::Symbol(u.clone()), Expr::int(i64::from(p))),
            ]));
        } else {
            rem_terms.insert(mono.clone(), coeff.clone());
        }
    }
    let rem = MultiPoly::from_terms(rem_terms).ok()?;
    let (scale, shift) = poly_affine_match(&rem, &r_poly)?;
    u_terms.push(Expr::mul(vec![expr_from_rat(&scale), u_sq.clone()]));
    if !shift.is_zero() {
        u_terms.push(expr_from_rat(&shift));
    }
    Some(Expr::add(u_terms))
}

pub(super) fn poly_affine_match(target: &MultiPoly, base: &MultiPoly) -> Option<(Rat, Rat)> {
    let tc = target
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let bc = base
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let t_lin = target.checked_sub(&MultiPoly::constant(tc.clone())).ok()?;
    let b_lin = base.checked_sub(&MultiPoly::constant(bc.clone())).ok()?;
    let (m0, bc0) = b_lin.terms().iter().next()?;
    let scale = t_lin.terms().get(m0)?.checked_div(bc0).ok()?;
    if b_lin.checked_scale(&scale).ok()? != t_lin {
        return None;
    }
    let shift = tc.checked_sub(&scale.checked_mul(&bc).ok()?).ok()?;
    Some((scale, shift))
}

/// Route R1b: Isolated radical rows `sqrt(R) = P` or `root(k, R) = P`.
fn solve_isolated_radicals(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != 2 || vars.len() != 2 {
        return Ok(None);
    }
    let (mut alg_rows, mut lifted) = (Vec::with_capacity(2), false);
    for row in rows {
        if has_radical_or_frac_pow(row) {
            let Some(sq) = isolate_and_raise_row(row) else {
                return Ok(None);
            };
            alg_rows.push(canon(&sq)?);
            lifted = true;
        } else {
            alg_rows.push(row.clone());
        }
    }
    if !lifted {
        return Ok(None);
    }
    let Some(sub_sol) = solve_sub_clean(&Expr::system(alg_rows), opts) else {
        return Ok(None);
    };
    let Some(raw) = extract_tuples(&sub_sol.answer, vars) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    let kept: Vec<Tuple> = raw
        .into_iter()
        .filter(|t| tuple_satisfies_all(rows, t, &domain))
        .collect();
    let detail = Some(StepDetail::SubProof(Box::new(subproof_from(sub_sol))));
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        kept,
        domain,
        "sys_v43_rad_iso",
        Vec::new(),
        detail,
    )))
}

fn isolate_and_raise_row(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    for (a, b) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        if let Expr::Func(FuncKind::Sqrt, xs) = a
            && xs.len() == 1
            && !has_radical_or_frac_pow(&xs[0])
            && !has_radical_or_frac_pow(b)
        {
            return Some(Expr::rel(
                RelOp::Eq,
                xs[0].clone(),
                Expr::pow(b.clone(), Expr::int(2)),
            ));
        }
        if let Expr::Func(FuncKind::Root, xs) = a
            && xs.len() == 2
            && let Some(n) = rat_from_expr(&xs[0])
                .and_then(|v| v.is_integer().then(|| v.numer().to_i64()).flatten())
            && (2..=4).contains(&n)
            && !has_radical_or_frac_pow(&xs[1])
            && !has_radical_or_frac_pow(b)
        {
            return Some(Expr::rel(
                RelOp::Eq,
                xs[1].clone(),
                Expr::pow(b.clone(), Expr::int(n)),
            ));
        }
    }
    None
}

pub(super) fn collect_sqrts(e: &Expr, out: &mut BTreeSet<Expr>) {
    if let Expr::Func(FuncKind::Sqrt, xs) = e
        && xs.len() == 1
        && !xs[0].free_symbols().is_empty()
    {
        out.insert(xs[0].clone());
        return;
    }
    let _ = e.any_child(|c| {
        collect_sqrts(c, out);
        false
    });
}
