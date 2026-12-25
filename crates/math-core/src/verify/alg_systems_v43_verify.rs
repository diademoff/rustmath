//! Independent TCB verifier for v4.3.0 algebraic systems:
//! 1. Geometric-means `chain_eq(x_1/a, x_2/x_1, ..., b/x_k)`.
//! 2. Reciprocal linear systems (`2x2` / `3x3`, numeric or parametric).
//! 3. Geometric-progression monomial systems (`a * r^p = c_1, a * r^q = c_2`).
//!
//! Zero solver imports: independently substitutes every tuple into every
//! original equation/ratio and independently certifies tuple completeness.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Expr, RelOp, Step, SymbolId};
use crate::num::Rat;
use crate::poly::MultiPoly;

use super::obligations::VerificationContext;

/// Verifies geometric `chain_eq`, reciprocal linear systems, or GP monomial pairs.
pub(super) fn check(ctx: &VerificationContext<'_>, _step: &Step) -> Option<()> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = ctx.original_problem
        && name.as_str() == "chain_eq"
        && args.len() >= 3
    {
        return check_geom_chain(ctx, args);
    }
    let Expr::System(eqs) = ctx.original_problem else {
        return None;
    };
    if !(2..=3).contains(&eqs.len()) || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    check_gp_pair(ctx, eqs)
        .or_else(|| super::formula_sys_verify::check_vieta_sym_2x2(ctx, eqs))
        .or_else(|| check_reciprocal_system(ctx, eqs))
}

fn check_geom_chain(ctx: &VerificationContext<'_>, args: &[Expr]) -> Option<()> {
    let k = args.len() - 1;
    let n = u32::try_from(args.len()).ok()?;
    let (v1, a_inv) = parse_var_times_rat_tcb(&args[0])?;
    if a_inv.is_zero() {
        return None;
    }
    let a = Rat::one().checked_div(&a_inv).ok()?;
    let mut vars = vec![v1];
    for item in &args[1..k] {
        let (nv, dv) = parse_var_ratio_tcb(item)?;
        if &dv != vars.last()? || vars.contains(&nv) {
            return None;
        }
        vars.push(nv);
    }
    let (last_v, b) = parse_rat_over_var_tcb(&args[k])?;
    if &last_v != vars.last()? || a.is_zero() || b.is_zero() {
        return None;
    }
    let ratio_pow = b.checked_div(&a).ok()?;
    let expected_count = if n.is_multiple_of(2) {
        usize::from(!ratio_pow.is_negative()) * 2
    } else {
        1
    };
    let eqs: Vec<Expr> = args
        .windows(2)
        .map(|w| Expr::rel(RelOp::Eq, w[0].clone(), w[1].clone()))
        .collect();
    verify_tuples_count_and_sat(ctx, &vars, &eqs, expected_count, true)
}

fn check_gp_pair(ctx: &VerificationContext<'_>, eqs: &[Expr]) -> Option<()> {
    if eqs.len() != 2 || ctx.target_vars.len() != 2 {
        return None;
    }
    let (v0, v1) = (&ctx.target_vars[0], &ctx.target_vars[1]);
    let mut parsed = None;
    for (bv, rv) in [(v0, v1), (v1, v0)] {
        if let (Some((p1, c1)), Some((p2, c2))) =
            (parse_gp_tcb(&eqs[0], bv, rv), parse_gp_tcb(&eqs[1], bv, rv))
            && p1 != p2
            && !c1.is_zero()
            && !c2.is_zero()
        {
            parsed = Some((p1, c1, p2, c2));
            break;
        }
    }
    let (p1, c1, p2, c2) = parsed?;
    let diff = p1.abs_diff(p2);
    let ratio = if p2 > p1 {
        c2.checked_div(&c1).ok()?
    } else {
        c1.checked_div(&c2).ok()?
    };
    let expected_count = if diff.is_multiple_of(2) {
        if ratio.is_negative() { 0 } else { 2 }
    } else {
        1
    };
    verify_tuples_count_and_sat(ctx, ctx.target_vars, eqs, expected_count, false)
}

fn check_reciprocal_system(ctx: &VerificationContext<'_>, eqs: &[Expr]) -> Option<()> {
    let vars = ctx.target_vars;
    if vars.len() != eqs.len() {
        return None;
    }
    let (matrix, rhs) = extract_recip_matrix_tcb(eqs, vars)?;
    let det = poly_det_tcb(&matrix)?;
    if det.is_zero() {
        return None;
    }
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => {
            let has_zero_u = (0..vars.len()).any(|col| {
                let mut repl = matrix.clone();
                for (r, rhs_r) in rhs.iter().enumerate() {
                    repl[r][col] = rhs_r.clone();
                }
                poly_det_tcb(&repl).is_some_and(|num| num.is_zero())
            });
            has_zero_u.then_some(())
        }
        Some(Answer::SolutionTuples {
            vars: ans_vars,
            tuples,
            completeness: Completeness::Complete,
        }) if ans_vars == vars && tuples.len() == 1 => {
            verify_single_recip_tuple(vars, eqs, &tuples[0])
        }
        _ => None,
    }
}

fn verify_single_recip_tuple(
    vars: &[SymbolId],
    eqs: &[Expr],
    tuple: &BTreeMap<SymbolId, Expr>,
) -> Option<()> {
    if tuple.len() != vars.len() || !vars.iter().all(|v| tuple.contains_key(v)) {
        return None;
    }
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let sl = sub_map_tcb(l, tuple);
        let sr = sub_map_tcb(r, tuple);
        if !super::eval::eval_diff_is_zero(&sl, &sr) && !super::trans_const_eq_holds(&sl, &sr) {
            return None;
        }
    }
    Some(())
}

fn extract_recip_matrix_tcb(
    eqs: &[Expr],
    vars: &[SymbolId],
) -> Option<(Vec<Vec<MultiPoly>>, Vec<MultiPoly>)> {
    let u_names: Vec<SymbolId> = (0..vars.len())
        .map(|i| SymbolId::new(format!("__tcb_u{i}")))
        .collect();
    let mut matrix = Vec::with_capacity(vars.len());
    let mut rhs = Vec::with_capacity(vars.len());
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let diff = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        let replaced = replace_recip_tcb(&diff, vars, &u_names)?;
        let (num, den) = crate::poly::rational::extract_multivar_rational(&replaced).ok()??;
        if !den
            .terms()
            .keys()
            .all(|m| m.keys().all(|s| !vars.contains(s) && !u_names.contains(s)))
        {
            return None;
        }
        let (row, c_poly) = extract_u_row_tcb(&num, vars, &u_names)?;
        matrix.push(row);
        rhs.push(c_poly.checked_neg().ok()?);
    }
    Some((matrix, rhs))
}

fn extract_u_row_tcb(
    num: &MultiPoly,
    vars: &[SymbolId],
    u_names: &[SymbolId],
) -> Option<(Vec<MultiPoly>, MultiPoly)> {
    let mut row = vec![MultiPoly::zero(); vars.len()];
    let mut constant = MultiPoly::zero();
    for (mono, c) in num.terms() {
        if mono.keys().any(|s| vars.contains(s)) {
            return None;
        }
        let mut found = None;
        for (idx, u) in u_names.iter().enumerate() {
            if let Some(&exp) = mono.get(u)
                && (exp != 1 || found.replace(idx).is_some())
            {
                return None;
            }
        }
        let mut red = mono.clone();
        if let Some(idx) = found {
            red.remove(&u_names[idx]);
            row[idx] = row[idx].checked_add(&poly_from_mono(&red, c)?).ok()?;
        } else {
            constant = constant.checked_add(&poly_from_mono(&red, c)?).ok()?;
        }
    }
    Some((row, constant))
}

fn verify_tuples_count_and_sat(
    ctx: &VerificationContext<'_>,
    vars: &[SymbolId],
    eqs: &[Expr],
    expected_count: usize,
    require_nonzero_vals: bool,
) -> Option<()> {
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) if expected_count == 0 => Some(()),
        Some(Answer::SolutionTuples {
            vars: ans_vars,
            tuples,
            completeness: Completeness::Complete,
        }) if ans_vars == vars && tuples.len() == expected_count => {
            let mut seen: Vec<&BTreeMap<SymbolId, Expr>> = Vec::new();
            for tuple in tuples {
                if tuple.len() != vars.len()
                    || !vars.iter().all(|v| tuple.contains_key(v))
                    || tuple.values().any(|v| !v.free_symbols().is_empty())
                {
                    return None;
                }
                if require_nonzero_vals
                    && tuple
                        .values()
                        .any(|v| super::trans_const_eq_holds(v, &Expr::int(0)))
                {
                    return None;
                }
                if seen.iter().any(|prev| {
                    vars.iter()
                        .all(|v| super::trans_const_eq_holds(&prev[v], &tuple[v]))
                }) {
                    return None;
                }
                seen.push(tuple);
                for eq in eqs {
                    let Expr::Rel(RelOp::Eq, l, r) = eq else {
                        return None;
                    };
                    if !super::trans_const_eq_holds(&sub_map_tcb(l, tuple), &sub_map_tcb(r, tuple))
                    {
                        return None;
                    }
                }
            }
            Some(())
        }
        _ => None,
    }
}

fn sub_map_tcb(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| sub_map_tcb(e, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| sub_map_tcb(e, map)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_map_tcb(b, map), sub_map_tcb(e, map)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(|a| sub_map_tcb(a, map)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_map_tcb(l, map), sub_map_tcb(r, map)),
        other => other.clone(),
    }
}

fn parse_var_times_rat_tcb(expr: &Expr) -> Option<(SymbolId, Rat)> {
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let v = syms.into_iter().next()?;
    let (num, den) = crate::poly::rational::extract_multivar_rational(expr).ok()??;
    let dc = den.as_constant()?;
    if dc.is_zero() || num.terms().len() != 1 {
        return None;
    }
    let (mono, c) = num.terms().iter().next()?;
    (mono.len() == 1 && mono.get(&v) == Some(&1))
        .then(|| c.checked_div(dc).ok())
        .flatten()
        .map(|r| (v, r))
}

fn parse_var_ratio_tcb(expr: &Expr) -> Option<(SymbolId, SymbolId)> {
    let (num, den) = crate::poly::rational::extract_multivar_rational(expr).ok()??;
    if num.terms().len() != 1 || den.terms().len() != 1 {
        return None;
    }
    let ((nm, nc), (dm, dc)) = (num.terms().iter().next()?, den.terms().iter().next()?);
    if *nc != *dc || nm.len() != 1 || dm.len() != 1 {
        return None;
    }
    let ((nv, &ne), (dv, &de)) = (nm.iter().next()?, dm.iter().next()?);
    (ne == 1 && de == 1 && nv != dv).then(|| (nv.clone(), dv.clone()))
}

fn parse_rat_over_var_tcb(expr: &Expr) -> Option<(SymbolId, Rat)> {
    let (num, den) = crate::poly::rational::extract_multivar_rational(expr).ok()??;
    let nc = num.as_constant()?;
    if den.terms().len() != 1 {
        return None;
    }
    let (dm, dc) = den.terms().iter().next()?;
    if dm.len() != 1 || dc.is_zero() {
        return None;
    }
    let (v, &e) = dm.iter().next()?;
    (e == 1)
        .then(|| nc.checked_div(dc).ok())
        .flatten()
        .map(|r| (v.clone(), r))
}

fn fold_const_exps_tcb(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(fold_const_exps_tcb).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(fold_const_exps_tcb).collect()),
        Expr::Pow(b, e) => {
            let fb = fold_const_exps_tcb(b);
            let fe = super::exact_eval::constant_rational(e)
                .filter(Rat::is_integer)
                .map(|r| Expr::Int(r.numer()))
                .unwrap_or_else(|| fold_const_exps_tcb(e));
            Expr::pow(fb, fe)
        }
        other => other.clone(),
    }
}

fn parse_gp_tcb(eq: &Expr, bv: &SymbolId, rv: &SymbolId) -> Option<(u32, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let lc = fold_const_exps_tcb(l);
    let rc = fold_const_exps_tcb(r);
    let (nl, dl) = crate::poly::rational::extract_multivar_rational(&lc).ok()??;
    let (nr, dr) = crate::poly::rational::extract_multivar_rational(&rc).ok()??;
    let l_rat = nl
        .as_constant()
        .zip(dl.as_constant())
        .and_then(|(a, b)| a.checked_div(b).ok());
    let r_rat = nr
        .as_constant()
        .zip(dr.as_constant())
        .and_then(|(a, b)| a.checked_div(b).ok());
    let (poly, den_c, val) = match (l_rat, r_rat) {
        (None, Some(c)) => (nl, dl.as_constant()?, c),
        (Some(c), None) => (nr, dr.as_constant()?, c),
        _ => return None,
    };
    if den_c.is_zero() || poly.terms().len() != 1 {
        return None;
    }
    let (mono, k) = poly.terms().iter().next()?;
    let coeff = k.checked_div(den_c).ok()?;
    if coeff.is_zero() || mono.get(bv) != Some(&1) {
        return None;
    }
    let p = mono.get(rv).copied().unwrap_or(0);
    (mono.keys().all(|s| s == bv || s == rv) && p >= 1)
        .then(|| val.checked_div(&coeff).ok())
        .flatten()
        .map(|c| (p, c))
}

fn replace_recip_tcb(expr: &Expr, vars: &[SymbolId], us: &[SymbolId]) -> Option<Expr> {
    match expr {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Pow(b, e)
            if matches!(b.as_ref(), Expr::Symbol(s) if vars.contains(s))
                && super::exact_eval::constant_rational(e)
                    .is_some_and(|r| r == Rat::from_i64(-1)) =>
        {
            let Expr::Symbol(s) = b.as_ref() else {
                return None;
            };
            let idx = vars.iter().position(|v| v == s)?;
            Some(Expr::Symbol(us[idx].clone()))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| replace_recip_tcb(x, vars, us))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| replace_recip_tcb(x, vars, us))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            replace_recip_tcb(b, vars, us)?,
            replace_recip_tcb(e, vars, us)?,
        )),
        other => Some(other.clone()),
    }
}

fn poly_from_mono(mono: &BTreeMap<SymbolId, u32>, c: &Rat) -> Option<MultiPoly> {
    let mut e = if c.is_integer() {
        Expr::Int(c.numer())
    } else {
        Expr::Rat(c.clone())
    };
    for (s, &p) in mono {
        let f = if p == 1 {
            Expr::Symbol(s.clone())
        } else {
            Expr::pow(Expr::Symbol(s.clone()), Expr::int(i64::from(p)))
        };
        e = Expr::mul(vec![e, f]);
    }
    MultiPoly::from_expr(&e).ok().flatten()
}

fn poly_det_tcb(m: &[Vec<MultiPoly>]) -> Option<MultiPoly> {
    let d2 = |a: &MultiPoly, b: &MultiPoly, c: &MultiPoly, d: &MultiPoly| {
        a.checked_mul(d)
            .ok()?
            .checked_sub(&b.checked_mul(c).ok()?)
            .ok()
    };
    match m.len() {
        2 => d2(&m[0][0], &m[0][1], &m[1][0], &m[1][1]),
        3 => {
            let t0 = m[0][0]
                .checked_mul(&d2(&m[1][1], &m[1][2], &m[2][1], &m[2][2])?)
                .ok()?;
            let t1 = m[0][1]
                .checked_mul(&d2(&m[1][0], &m[1][2], &m[2][0], &m[2][2])?)
                .ok()?;
            let t2 = m[0][2]
                .checked_mul(&d2(&m[1][0], &m[1][1], &m[2][0], &m[2][1])?)
                .ok()?;
            t0.checked_sub(&t1).ok()?.checked_add(&t2).ok()
        }
        _ => None,
    }
}
