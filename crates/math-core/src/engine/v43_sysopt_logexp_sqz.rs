//! Abs-exponential boundary squeeze systems (LE4a: `[16]`, `[111]`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Bound, Endpoint, Expr, FuncKind, Interval, Opts, RelOp, Report, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::build_tuple_sol;
use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, exact_eq, intersect_intervals, rat_expr,
    solve_poly_ineq, sub_one, tuple_ok,
};

/// LE4a: `{a^(|P(x)| - log_a(b)) = b^(-y - d), ineq(y)}` (`[16]`, `[111]`).
pub(super) fn try_solve_exp_abs_squeeze(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((vars, vx, vy, eq, ineq)) = parse_squeeze_pair(items, opts) else {
        return Ok(None);
    };
    let Some((p_poly, y_bound_op, y0)) = extract_exp_abs_y_bound(eq, &vx, &vy)? else {
        return Ok(None);
    };
    let Some(y_ivs) = solve_piecewise_abs_quad_ineq(ineq, &vy)? else {
        return Ok(None);
    };
    if !is_singleton_inter(&y_ivs, y_bound_op, &y0) {
        return Ok(None);
    }
    let ext = real_roots(&p_poly)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut tuples = Vec::new();
    for (x_rt, _) in ext.roots {
        let t = BTreeMap::from([(vx.clone(), clean(&x_rt)), (vy.clone(), rat_expr(&y0))]);
        if tuple_ok(items, &t) {
            tuples.push(t);
        }
    }
    Ok(build_tuple_sol(
        input,
        vars.clone(),
        dedup_tuples(&vars, tuples),
        "sys_v43_side_ineq",
        Vec::new(),
    ))
}

fn parse_squeeze_pair<'a>(
    items: &'a [Expr],
    opts: &Opts,
) -> Option<(Vec<SymbolId>, SymbolId, SymbolId, &'a Expr, &'a Expr)> {
    if items.len() != 2 || opts.target_var().is_some() {
        return None;
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return None;
    }
    let (eq, ineq) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(RelOp::Le | RelOp::Ge, _, _)) => {
            (&items[0], &items[1])
        }
        (Expr::Rel(RelOp::Le | RelOp::Ge, _, _), Expr::Rel(RelOp::Eq, _, _)) => {
            (&items[1], &items[0])
        }
        _ => return None,
    };
    let ineq_syms = ineq.free_symbols();
    let (1, Some(vy)) = (ineq_syms.len(), ineq_syms.into_iter().next()) else {
        return None;
    };
    let vx = vars.iter().find(|s| *s != &vy)?.clone();
    Some((vars, vx, vy, eq, ineq))
}

fn is_singleton_inter(y_ivs: &[Interval], op: RelOp, y0: &Rat) -> bool {
    let b_iv = match op {
        RelOp::Le => Interval::new(Bound::neg_inf(), Bound::closed(rat_expr(y0))).ok(),
        RelOp::Ge => Interval::new(Bound::closed(rat_expr(y0)), Bound::pos_inf()).ok(),
        _ => None,
    };
    let Some(b_iv) = b_iv else { return false };
    let Some(inter) = intersect_intervals(y_ivs, &[b_iv]) else {
        return false;
    };
    let [pt_iv] = inter.as_slice() else {
        return false;
    };
    matches!(
        (pt_iv.lower().endpoint(), pt_iv.upper().endpoint()),
        (Endpoint::Finite(lo), Endpoint::Finite(hi)) if exact_eq(lo, hi) && exact_eq(lo, &rat_expr(y0))
    )
}

fn extract_exp_abs_y_bound(
    eq: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Result<Option<(UniPoly, RelOp, Rat)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let (Expr::Pow(ba, ea), Expr::Pow(bb, eb)) = (l.as_ref(), r.as_ref()) else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (const_rat(ba), const_rat(bb)) else {
        return Ok(None);
    };
    if a <= Rat::one() || b <= Rat::one() {
        return Ok(None);
    }
    let Some(inner_p) = match_abs_minus_log(ea, &a, &b) else {
        return Ok(None);
    };
    let (Some(p_poly), Some(y_lin)) = (
        UniPoly::from_expr(inner_p, vx)?,
        UniPoly::from_expr(eb, vy)?,
    ) else {
        return Ok(None);
    };
    if y_lin.degree() != Some(1) {
        return Ok(None);
    }
    let y_plus1 = y_lin.checked_add(&UniPoly::one())?;
    let (c1, c0) = (y_plus1.coeff(1), y_plus1.coeff(0));
    let Ok(y0) = c0.neg_val().checked_div(&c1) else {
        return Ok(None);
    };
    let op = if c1.is_positive() {
        RelOp::Ge
    } else {
        RelOp::Le
    };
    Ok(Some((p_poly, op, y0)))
}

fn match_abs_minus_log<'a>(ea: &'a Expr, a: &Rat, b: &Rat) -> Option<&'a Expr> {
    let Expr::Add(terms) = ea else { return None };
    let [t0, t1] = terms.as_slice() else {
        return None;
    };
    let neg_log_ab = Expr::mul(vec![Expr::int(-1), Expr::log(rat_expr(b), rat_expr(a))]);
    let abs_e = if exact_eq(t1, &neg_log_ab) {
        t0
    } else if exact_eq(t0, &neg_log_ab) {
        t1
    } else {
        return None;
    };
    let Expr::Func(FuncKind::Abs, aa) = abs_e else {
        return None;
    };
    let [inner_p] = aa.as_slice() else {
        return None;
    };
    Some(inner_p)
}

fn solve_piecewise_abs_quad_ineq(
    ineq: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Expr::Rel(op, l, r) = ineq else {
        return Ok(None);
    };
    let le_expr = match op {
        RelOp::Le => diff_expr(l, r),
        RelOp::Ge => diff_expr(r, l),
        _ => return Ok(None),
    };
    let Some(breaks) = collect_abs_breaks(&le_expr, var)? else {
        return Ok(None);
    };
    let mut out = Vec::new();
    for idx in 0..=breaks.len() {
        let lo = (idx > 0).then(|| breaks[idx - 1].clone());
        let hi = (idx < breaks.len()).then(|| breaks[idx].clone());
        let Some(sample) = mid_sample(&lo, &hi) else {
            return Ok(None);
        };
        let branch_e = resolve_abs_at_sample(&le_expr, var, &sample)?;
        let Some(poly) = UniPoly::from_expr(&branch_e, var)? else {
            return Ok(None);
        };
        let Some(b_ivs) = solve_poly_ineq(&poly, RelOp::Le) else {
            return Ok(None);
        };
        let seg = Interval::new(
            lo.map_or_else(Bound::neg_inf, |a| Bound::closed(rat_expr(&a))),
            hi.map_or_else(Bound::pos_inf, |b| Bound::closed(rat_expr(&b))),
        )?;
        if let Some(cut) = intersect_intervals(&b_ivs, &[seg]) {
            out.extend(cut);
        }
    }
    Ok(super::common::union_intervals(out))
}

fn collect_abs_breaks(le_expr: &Expr, var: &SymbolId) -> Result<Option<Vec<Rat>>, Unsupported> {
    let mut abs_inners = Vec::new();
    collect_abs_exprs(le_expr, &mut abs_inners);
    if abs_inners.is_empty() || abs_inners.len() > 3 {
        return Ok(None);
    }
    let mut breaks = Vec::new();
    for inn in &abs_inners {
        let Some(p) = UniPoly::from_expr(inn, var)? else {
            return Ok(None);
        };
        if p.degree() != Some(1) {
            return Ok(None);
        }
        let Ok(rt) = p.coeff(0).neg_val().checked_div(&p.coeff(1)) else {
            return Ok(None);
        };
        if !breaks.contains(&rt) {
            breaks.push(rt);
        }
    }
    breaks.sort();
    Ok(Some(breaks))
}

fn mid_sample(lo: &Option<Rat>, hi: &Option<Rat>) -> Option<Rat> {
    match (lo, hi) {
        (Some(a), Some(b)) => a.checked_add(b).ok()?.checked_div(&Rat::from_i64(2)).ok(),
        (Some(a), None) => a.checked_add(&Rat::one()).ok(),
        (None, Some(b)) => b.checked_sub(&Rat::one()).ok(),
        (None, None) => Some(Rat::zero()),
    }
}

fn collect_abs_exprs(e: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Func(FuncKind::Abs, a) = e
        && a.len() == 1
    {
        out.push(a[0].clone());
    }
    let _ = e.any_child(|c| {
        collect_abs_exprs(c, out);
        false
    });
}

fn resolve_abs_at_sample(e: &Expr, var: &SymbolId, s: &Rat) -> Result<Expr, Unsupported> {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            let inn = resolve_abs_at_sample(&a[0], var, s)?;
            let v = clean(&sub_one(&inn, var, &rat_expr(s)));
            let neg = const_rat(&v).is_some_and(|r| r.is_negative());
            Ok(if neg {
                Expr::mul(vec![Expr::int(-1), inn])
            } else {
                inn
            })
        }
        Expr::Add(xs) => Ok(Expr::add(
            xs.iter()
                .map(|x| resolve_abs_at_sample(x, var, s))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Mul(xs) => Ok(Expr::mul(
            xs.iter()
                .map(|x| resolve_abs_at_sample(x, var, s))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Pow(b, ex) => Ok(Expr::pow(
            resolve_abs_at_sample(b, var, s)?,
            resolve_abs_at_sample(ex, var, s)?,
        )),
        _ => Ok(e.clone()),
    }
}
