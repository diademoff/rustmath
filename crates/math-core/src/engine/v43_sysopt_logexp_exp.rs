//! Linear exponential (LE2a) and symmetric-product exponential (LE2b) 2-var systems.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build_tuple_sol;
use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, rat_expr, solve_quad_rat, tuple_ok,
};

/// LE2a: Shifted/reciprocal 2x2 linear exponential system (`[164]`).
pub(super) fn try_solve_linear_exp_2var(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    let Some((rows, b1, b2)) = parse_exp_2x2_rows(items, vx, vy) else {
        return Ok(None);
    };
    let Some((u, v)) = cramer_2x2_rat(&rows) else {
        return Ok(None);
    };
    let tuples = if u.is_positive() && v.is_positive() {
        let t = BTreeMap::from([
            (vx.clone(), exact_log_expr(&u, &b1)),
            (vy.clone(), exact_log_expr(&v, &b2)),
        ]);
        if tuple_ok(items, &t) {
            vec![t]
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    };
    Ok(build_tuple_sol(
        input,
        vars,
        tuples,
        "sys_v43_log_exp_elim",
        Vec::new(),
    ))
}

type ExpLinRow = (Rat, Rat, Rat);
type ExpLinSystem = ([ExpLinRow; 2], Rat, Rat);

fn parse_exp_2x2_rows(items: &[Expr], vx: &SymbolId, vy: &SymbolId) -> Option<ExpLinSystem> {
    let mut rows = Vec::with_capacity(2);
    let (mut bx, mut by): (Option<Rat>, Option<Rat>) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let (ax, ay, rhs, rbx, rby) = extract_exp_lin_row(&diff_expr(l, r), vx, vy)?;
        if let Some(b) = rbx {
            if bx.as_ref().is_some_and(|p| p != &b) {
                return None;
            }
            bx = Some(b);
        }
        if let Some(b) = rby {
            if by.as_ref().is_some_and(|p| p != &b) {
                return None;
            }
            by = Some(b);
        }
        rows.push((ax, ay, rhs));
    }
    Some((rows.try_into().ok()?, bx?, by?))
}

fn cramer_2x2_rat(rows: &[(Rat, Rat, Rat); 2]) -> Option<(Rat, Rat)> {
    let det = rows[0]
        .0
        .checked_mul(&rows[1].1)
        .ok()?
        .checked_sub(&rows[0].1.checked_mul(&rows[1].0).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let u = rows[0]
        .2
        .checked_mul(&rows[1].1)
        .ok()?
        .checked_sub(&rows[0].1.checked_mul(&rows[1].2).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let v = rows[0]
        .0
        .checked_mul(&rows[1].2)
        .ok()?
        .checked_sub(&rows[0].2.checked_mul(&rows[1].0).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    Some((u, v))
}

pub(super) fn exact_log_expr(val: &Rat, base: &Rat) -> Expr {
    if val.is_one() {
        return Expr::int(0);
    }
    for k in -6i64..=6i64 {
        if let Ok(pw) = base.checked_pow(i32::try_from(k).unwrap_or(0))
            && pw == *val
        {
            return Expr::int(k);
        }
    }
    Expr::log(rat_expr(val), rat_expr(base))
}

type ExpLinRowParsed = (Rat, Rat, Rat, Option<Rat>, Option<Rat>);

fn extract_exp_lin_row(diff: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<ExpLinRowParsed> {
    let mut terms = Vec::new();
    super::logexp::flatten_add_terms(diff, &mut terms);
    let (mut ax, mut ay, mut c0) = (Rat::zero(), Rat::zero(), Rat::zero());
    let (mut bx, mut by): (Option<Rat>, Option<Rat>) = (None, None);
    for t in terms {
        if let Some(c) = const_rat(&t) {
            c0 = c0.checked_add(&c).ok()?;
            continue;
        }
        let (coeff, var, base) = match_single_exp_term(&t, vx, vy)?;
        if &var == vx {
            if bx.as_ref().is_some_and(|p| p != &base) {
                return None;
            }
            bx = Some(base);
            ax = ax.checked_add(&coeff).ok()?;
        } else {
            if by.as_ref().is_some_and(|p| p != &base) {
                return None;
            }
            by = Some(base);
            ay = ay.checked_add(&coeff).ok()?;
        }
    }
    Some((ax, ay, c0.neg_val(), bx, by))
}

fn match_single_exp_term(t: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, SymbolId, Rat)> {
    let factors = match t {
        Expr::Mul(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(c) = const_rat(f) {
            coeff = coeff.checked_mul(&c).ok()?;
            continue;
        }
        let (is_inv, pow_node) = match f {
            Expr::Pow(inner, ex) if const_rat(ex) == Some(Rat::from_i64(-1)) => {
                (true, inner.as_ref())
            }
            other => (false, other),
        };
        let Expr::Pow(base_e, exp_e) = pow_node else {
            return None;
        };
        let base = const_rat(base_e).filter(|b| b.is_positive() && !b.is_one())?;
        let eff_exp = if is_inv {
            Expr::mul(vec![Expr::int(-1), exp_e.as_ref().clone()])
        } else {
            exp_e.as_ref().clone()
        };
        let syms = eff_exp.free_symbols();
        if syms.len() != 1 || found.is_some() {
            return None;
        }
        let v = syms.into_iter().next()?;
        if &v != vx && &v != vy {
            return None;
        }
        let lp = UniPoly::from_expr(&eff_exp, &v).ok()??;
        if lp.degree() != Some(1) || lp.coeff(1) != Rat::one() {
            return None;
        }
        let shift = lp.coeff(0);
        if !shift.is_integer() {
            return None;
        }
        let scale = base
            .checked_pow(i32::try_from(shift.numer().to_i64()?).ok()?)
            .ok()?;
        coeff = coeff.checked_mul(&scale).ok()?;
        found = Some((v, base));
    }
    let (v, b) = found?;
    Some((coeff, v, b))
}

/// LE2b: `{b^((x-y)/2) + b^x * b^(-y) = c1, b^x + b^(-y) = c2}` (`[83]`).
pub(super) fn try_solve_sym_prod_exp(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    for (eq_sum, eq_prod) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let Some((base, sx, sy, c_sum)) = match_exp_sum_eq(eq_sum, vx, vy) else {
            continue;
        };
        let Some(c_prod) = match_exp_sqrt_prod_eq(eq_prod, vx, vy, &base, sx, sy) else {
            continue;
        };
        let Some(w_rts) = solve_quad_rat(&Rat::one(), &Rat::one(), &c_prod.neg_val()) else {
            continue;
        };
        let tuples = lift_sym_prod_exp(items, vx, vy, &base, sx, sy, &c_sum, w_rts);
        return Ok(build_tuple_sol(
            input,
            vars.clone(),
            dedup_tuples(&vars, tuples),
            "sys_v43_log_exp_elim",
            Vec::new(),
        ));
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn lift_sym_prod_exp(
    items: &[Expr],
    vx: &SymbolId,
    vy: &SymbolId,
    base: &Rat,
    sx: i64,
    sy: i64,
    c_sum: &Rat,
    w_rts: Vec<Expr>,
) -> Vec<BTreeMap<SymbolId, Expr>> {
    let mut tuples = Vec::new();
    for w_e in w_rts {
        let Some(w) = const_rat(&w_e).filter(Rat::is_positive) else {
            continue;
        };
        let Ok(p) = w.checked_mul(&w) else {
            continue;
        };
        let Some(u_rts) = solve_quad_rat(&Rat::one(), &c_sum.neg_val(), &p) else {
            continue;
        };
        for u_e in u_rts {
            let Some(u) = const_rat(&u_e).filter(Rat::is_positive) else {
                continue;
            };
            let Ok(v) = c_sum.checked_sub(&u) else {
                continue;
            };
            if !v.is_positive() {
                continue;
            }
            let xe = clean(&Expr::mul(vec![Expr::int(sx), exact_log_expr(&u, base)]));
            let ye = clean(&Expr::mul(vec![Expr::int(sy), exact_log_expr(&v, base)]));
            let t = BTreeMap::from([(vx.clone(), xe), (vy.clone(), ye)]);
            if tuple_ok(items, &t) {
                tuples.push(t);
            }
        }
    }
    tuples
}

fn match_exp_sum_eq(eq: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, i64, i64, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (sum_e, c) = match (const_rat(r), const_rat(l)) {
        (Some(v), None) => (l.as_ref(), v),
        (None, Some(v)) => (r.as_ref(), v),
        _ => return None,
    };
    let Expr::Add(xs) = sum_e else {
        return None;
    };
    let [a, b] = xs.as_slice() else {
        return None;
    };
    let parse_p = |e: &Expr| -> Option<(Rat, SymbolId, i64)> {
        let Expr::Pow(be, ee) = e else {
            return None;
        };
        let bv = const_rat(be).filter(|v| v.is_positive() && !v.is_one())?;
        let syms = ee.free_symbols();
        if syms.len() != 1 {
            return None;
        }
        let s = syms.into_iter().next()?;
        let lp = UniPoly::from_expr(ee, &s).ok()??;
        if lp.degree() != Some(1) || !lp.coeff(0).is_zero() {
            return None;
        }
        let k = lp.coeff(1);
        if k == Rat::one() {
            Some((bv, s, 1))
        } else if k == Rat::from_i64(-1) {
            Some((bv, s, -1))
        } else {
            None
        }
    };
    let ((b1, v1, s1), (b2, v2, s2)) = (parse_p(a)?, parse_p(b)?);
    if b1 != b2 {
        return None;
    }
    if &v1 == vx && &v2 == vy {
        Some((b1, s1, s2, c))
    } else if &v1 == vy && &v2 == vx {
        Some((b1, s2, s1, c))
    } else {
        None
    }
}

fn match_exp_sqrt_prod_eq(
    eq: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    base: &Rat,
    sx: i64,
    sy: i64,
) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, c) = match (const_rat(r), const_rat(l)) {
        (Some(v), None) => (l.as_ref(), v),
        (None, Some(v)) => (r.as_ref(), v),
        _ => return None,
    };
    let Expr::Add(xs) = lhs else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    let want_full = MultiPoly::var(vx.clone())
        .checked_scale(&Rat::from_i64(sx))
        .ok()?
        .checked_add(
            &MultiPoly::var(vy.clone())
                .checked_scale(&Rat::from_i64(sy))
                .ok()?,
        )
        .ok()?;
    let want_half = want_full
        .checked_scale(&Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        .ok()?;
    let (e0, e1) = (sum_base_exps(&xs[0], base)?, sum_base_exps(&xs[1], base)?);
    ((e0 == want_half && e1 == want_full) || (e1 == want_half && e0 == want_full)).then_some(c)
}

fn sum_base_exps(e: &Expr, base: &Rat) -> Option<MultiPoly> {
    match e {
        Expr::Pow(be, ee) if const_rat(be) == Some(base.clone()) => {
            MultiPoly::from_expr(ee).ok()?
        }
        Expr::Mul(fs) => {
            let mut total = MultiPoly::zero();
            for f in fs {
                let Expr::Pow(be, ee) = f else { return None };
                if const_rat(be) != Some(base.clone()) {
                    return None;
                }
                total = total.checked_add(&MultiPoly::from_expr(ee).ok()??).ok()?;
            }
            Some(total)
        }
        _ => None,
    }
}
