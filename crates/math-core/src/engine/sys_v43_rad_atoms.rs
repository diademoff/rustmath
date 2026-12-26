//! 2-radical, power-radical, and fractional-power 2-atom substitution route
//! for `sys_v43_rad_sym`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    Domain, Expr, FuncKind, Opts, RelOp, Solution, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::poly::multivar::MultiPoly;

use super::eval::{exact_cmp_real, expr_from_rat, rat_from_expr, tuple_satisfies_all};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, diff_expr, extract_tuples, solve_sub_clean, subproof_from,
};
use super::rad_sym::{collect_sqrts, poly_affine_match};

/// Route R2: 2-radical, power-radical, or fractional-power substitution `(u, v)`.
pub(super) fn solve_two_rad_or_frac(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != 2 || vars.len() != 2 {
        return Ok(None);
    }
    let (u, v) = (SymbolId::new("__u_rad"), SymbolId::new("__v_rad"));
    let Some((au, av)) = detect_two_rad_atoms(rows, vars) else {
        return Ok(None);
    };
    let mut uv_rows = Vec::with_capacity(2);
    for row in rows {
        let Some(rw) = rewrite_rad_pair(row, &au, &av, &u, &v) else {
            return Ok(None);
        };
        uv_rows.push(canon(&rw)?);
    }
    let uv_sys = Expr::system(uv_rows);
    if uv_sys.free_symbols().iter().any(|s| s != &u && s != &v) {
        return Ok(None);
    }
    let Some(uv_sol) = solve_sub_clean(&uv_sys, opts) else {
        return Ok(None);
    };
    let Some(uv_tuples) = extract_tuples(&uv_sol.answer, &[u.clone(), v.clone()]) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    let Some(out) =
        lift_two_rad_tuples(&uv_tuples, rows, vars, (&au, &av), (&u, &v), &domain, opts)
    else {
        return Ok(None);
    };
    let detail = Some(StepDetail::SubProof(Box::new(subproof_from(uv_sol))));
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        out,
        domain,
        "sys_v43_rad_two_atom",
        vec![au, av],
        detail,
    )))
}

fn lift_two_rad_tuples(
    uv_tuples: &[Tuple],
    rows: &[Expr],
    vars: &[SymbolId],
    atoms: (&Expr, &Expr),
    uv: (&SymbolId, &SymbolId),
    domain: &Domain,
    opts: &Opts,
) -> Option<Vec<Tuple>> {
    let mut out = Vec::new();
    for t in uv_tuples {
        let (uval, vval) = (t.get(uv.0)?, t.get(uv.1)?);
        let (Some(eq0), Some(eq1)) = (
            invert_rad_atom(atoms.0, uval),
            invert_rad_atom(atoms.1, vval),
        ) else {
            continue;
        };
        let xy_sol = solve_sub_clean(&Expr::system(vec![eq0, eq1]), opts)?;
        for xy in extract_tuples(&xy_sol.answer, vars)? {
            if tuple_satisfies_all(rows, &xy, domain) {
                out.push(xy);
            }
        }
    }
    Some(out)
}

fn detect_two_rad_atoms(rows: &[Expr], vars: &[SymbolId]) -> Option<(Expr, Expr)> {
    let mut sqrts = BTreeSet::new();
    rows.iter().for_each(|r| collect_sqrts(r, &mut sqrts));
    if sqrts.len() == 2 {
        let mut it = sqrts.into_iter();
        return Some((
            Expr::func(FuncKind::Sqrt, vec![it.next()?]),
            Expr::func(FuncKind::Sqrt, vec![it.next()?]),
        ));
    }
    if sqrts.len() == 1
        && let Some(rad) = sqrts.into_iter().next()
        && let Expr::Symbol(sy) = &rad
    {
        let sx = vars.iter().find(|v| *v != sy)?.clone();
        let k = find_min_var_power(rows, &sx).unwrap_or(1);
        let au = if k == 1 {
            Expr::Symbol(sx)
        } else {
            Expr::pow(Expr::Symbol(sx), Expr::int(k))
        };
        return Some((au, Expr::func(FuncKind::Sqrt, vec![rad])));
    }
    detect_frac_power_atoms(rows, vars)
}

fn detect_frac_power_atoms(rows: &[Expr], vars: &[SymbolId]) -> Option<(Expr, Expr)> {
    let mut denoms = [1i64, 1i64];
    rows.iter()
        .for_each(|r| scan_frac_denoms(r, vars, &mut denoms));
    if denoms[0] == 1 && denoms[1] == 1 {
        return None;
    }
    let atom = |v: &SymbolId, d: i64| {
        if d == 1 {
            Expr::Symbol(v.clone())
        } else {
            Expr::pow(Expr::Symbol(v.clone()), Expr::rat(1, d))
        }
    };
    Some((atom(&vars[0], denoms[0]), atom(&vars[1], denoms[1])))
}

fn scan_frac_denoms(e: &Expr, vars: &[SymbolId], denoms: &mut [i64; 2]) {
    if let Expr::Pow(b, exp) = e
        && let Expr::Symbol(s) = b.as_ref()
        && let Some(d) = rat_from_expr(exp).and_then(|r| r.denom().to_i64())
        && (2..=4).contains(&d)
    {
        for (i, v) in vars.iter().enumerate().take(2) {
            if s == v && denoms[i] == 1 {
                denoms[i] = d;
            }
        }
    }
    let _ = e.any_child(|c| {
        scan_frac_denoms(c, vars, denoms);
        false
    });
}

fn find_min_var_power(rows: &[Expr], var: &SymbolId) -> Option<i64> {
    let mut powers = Vec::new();
    rows.iter()
        .for_each(|r| collect_var_powers(r, var, &mut powers));
    let min_p = *powers.iter().min()?;
    (min_p >= 2 && powers.iter().all(|p| p % min_p == 0)).then_some(min_p)
}

fn collect_var_powers(e: &Expr, var: &SymbolId, out: &mut Vec<i64>) {
    match e {
        Expr::Pow(b, exp) if **b == Expr::Symbol(var.clone()) => {
            if let Some(k) = rat_from_expr(exp)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&k| k > 0)
            {
                out.push(k);
            }
        }
        Expr::Symbol(s) if s == var => out.push(1),
        _ => {
            let _ = e.any_child(|c| {
                collect_var_powers(c, var, out);
                false
            });
        }
    }
}

fn rewrite_rad_pair(row: &Expr, au: &Expr, av: &Expr, u: &SymbolId, v: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let nl = rewrite_rad_expr(l, au, av, u, v)?;
    let nr = rewrite_rad_expr(r, au, av, u, v)?;
    if nl
        .free_symbols()
        .iter()
        .chain(nr.free_symbols().iter())
        .any(|s| s != u && s != v)
    {
        return rewrite_rad_via_multipoly(l, r, au, av, u, v);
    }
    Some(Expr::rel(RelOp::Eq, nl, nr))
}

fn rewrite_rad_expr(e: &Expr, au: &Expr, av: &Expr, u: &SymbolId, v: &SymbolId) -> Option<Expr> {
    if e == au {
        return Some(Expr::Symbol(u.clone()));
    }
    if e == av {
        return Some(Expr::Symbol(v.clone()));
    }
    for (atom, sym) in [(au, u), (av, v)] {
        if let Some(pw) = match_atom_power(e, atom, sym) {
            return Some(pw);
        }
    }
    match e {
        Expr::Add(xs) => xs
            .iter()
            .map(|c| rewrite_rad_expr(c, au, av, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|c| rewrite_rad_expr(c, au, av, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rewrite_rad_expr(b, au, av, u, v)?,
            rewrite_rad_expr(ex, au, av, u, v)?,
        )),
        _ => Some(e.clone()),
    }
}

fn match_atom_power(e: &Expr, atom: &Expr, sym: &SymbolId) -> Option<Expr> {
    match atom {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 && *e == xs[0] => {
            Some(Expr::pow(Expr::Symbol(sym.clone()), Expr::int(2)))
        }
        Expr::Pow(b, aexp) => {
            let ar = rat_from_expr(aexp)?;
            if *e == **b {
                let inv = ar.checked_recip().ok()?;
                let k = inv.is_integer().then(|| inv.numer().to_i64()).flatten()?;
                return (1..=6)
                    .contains(&k)
                    .then(|| Expr::pow(Expr::Symbol(sym.clone()), Expr::int(k)));
            }
            if let Expr::Pow(eb, eexp) = e
                && eb == b
                && let Some(q) = rat_from_expr(eexp)?.checked_div(&ar).ok()
                && let Some(k) = q.is_integer().then(|| q.numer().to_i64()).flatten()
                && (1..=6).contains(&k)
            {
                return Some(Expr::pow(Expr::Symbol(sym.clone()), Expr::int(k)));
            }
            None
        }
        _ => None,
    }
}

fn rewrite_rad_via_multipoly(
    l: &Expr,
    r: &Expr,
    au: &Expr,
    av: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    let (Expr::Func(FuncKind::Sqrt, xu), Expr::Func(FuncKind::Sqrt, xv)) = (au, av) else {
        return None;
    };
    if xu.len() != 1 || xv.len() != 1 {
        return None;
    }
    let pu = MultiPoly::from_expr(&xu[0]).ok()??;
    let pv = MultiPoly::from_expr(&xv[0]).ok()??;
    let dp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let (scale, shift) = poly_affine_match(&dp, &pu.checked_mul(&pv).ok()?)?;
    let u2v2 = Expr::mul(vec![
        expr_from_rat(&scale),
        Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)),
        Expr::pow(Expr::Symbol(v.clone()), Expr::int(2)),
    ]);
    Some(Expr::rel(
        RelOp::Eq,
        Expr::add(vec![u2v2, expr_from_rat(&shift)]),
        Expr::int(0),
    ))
}

fn invert_rad_atom(atom: &Expr, val: &Expr) -> Option<Expr> {
    match atom {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => {
            if exact_cmp_real(val, &Expr::int(0)) == Some(Ordering::Less) {
                return None;
            }
            Some(Expr::rel(
                RelOp::Eq,
                xs[0].clone(),
                Expr::pow(val.clone(), Expr::int(2)),
            ))
        }
        Expr::Pow(b, exp) => {
            let er = rat_from_expr(exp)?;
            if er.is_integer() {
                let k = er.numer().to_i64()?;
                if !(2..=6).contains(&k) {
                    return None;
                }
                if k % 2 == 0 && exact_cmp_real(val, &Expr::int(0)) == Some(Ordering::Less) {
                    return None;
                }
                return Some(Expr::rel(RelOp::Eq, atom.clone(), val.clone()));
            }
            let d = er.denom().to_i64()?;
            if d % 2 == 0 && exact_cmp_real(val, &Expr::int(0)) == Some(Ordering::Less) {
                return None;
            }
            Some(Expr::rel(
                RelOp::Eq,
                b.as_ref().clone(),
                Expr::pow(val.clone(), Expr::int(d)),
            ))
        }
        Expr::Symbol(_) => Some(Expr::rel(RelOp::Eq, atom.clone(), val.clone())),
        _ => None,
    }
}
