//! Parametric Vieta root-condition solvers (V1 equality & inequality conditions).
#![forbid(unsafe_code)]

use crate::ast::{
    Expr, FuncKind, Interval, MethodId, RelOp, Report, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build_root_sol;
use super::common::{
    const_rat, dedup_exprs, diff_expr, flip_rel, intersect_intervals, point_in_intervals,
    poly_coeff_1, poly_coeff_2, poly_const, solve_poly_ineq,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn solve_vieta_eq_cond(
    input: &Expr,
    param: &SymbolId,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    base_dom: &[Interval],
    cond: &Expr,
    x1: &SymbolId,
    x2: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = cond else {
        return Ok(None);
    };
    if let Some(k) = match_abs_sum_eq(l, r, x1, x2) {
        return solve_abs_sum_vieta_eq(input, param, pa, pb, pc, base_dom, &k);
    }
    let Some((num, _den)) = sym_poly_to_param_rat(&diff_expr(l, r), pa, pb, pc, x1, x2)? else {
        return Ok(None);
    };
    if num.is_zero() {
        return Ok(None);
    }
    let ext = super::super::alg_eq::real_roots(&num)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let out: Vec<Expr> = ext
        .roots
        .into_iter()
        .map(|(rt, _)| rt)
        .filter(|rt| point_in_intervals(rt, base_dom) == Some(true))
        .collect();
    Ok(build_root_sol(
        input,
        param.clone(),
        dedup_exprs(out),
        "sys_v43_side_ineq",
        MethodId::InequalityParametric,
    ))
}

fn solve_abs_sum_vieta_eq(
    input: &Expr,
    param: &SymbolId,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    base_dom: &[Interval],
    k: &Rat,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if k.is_negative() {
        return Ok(build_root_sol(
            input,
            param.clone(),
            Vec::new(),
            "sys_v43_side_ineq",
            MethodId::InequalityParametric,
        ));
    }
    let Ok(k2) = k.checked_mul(k) else {
        return Ok(None);
    };
    let (a2, b2, ac) = (
        pa.checked_mul(pa)?,
        pb.checked_mul(pb)?,
        pa.checked_mul(pc)?,
    );
    let (Some(iv_ge), Some(iv_lt)) = (
        solve_poly_ineq(&ac, RelOp::Ge),
        solve_poly_ineq(&ac, RelOp::Lt),
    ) else {
        return Ok(None);
    };
    let eq_ge = b2.checked_sub(&a2.checked_scale(&k2)?)?;
    let eq_lt = b2
        .checked_sub(&ac.checked_scale(&Rat::from_i64(4))?)?
        .checked_sub(&a2.checked_scale(&k2)?)?;
    let mut rts = Vec::new();
    for (eq_p, branch_iv) in [(&eq_ge, &iv_ge), (&eq_lt, &iv_lt)] {
        if !collect_branch_roots(eq_p, base_dom, branch_iv, &mut rts)? {
            return Ok(None);
        }
    }
    Ok(build_root_sol(
        input,
        param.clone(),
        dedup_exprs(rts),
        "sys_v43_side_ineq",
        MethodId::InequalityParametric,
    ))
}

fn collect_branch_roots(
    eq_p: &UniPoly,
    base_dom: &[Interval],
    branch_iv: &[Interval],
    rts: &mut Vec<Expr>,
) -> Result<bool, Unsupported> {
    if eq_p.is_zero() {
        return Ok(false);
    }
    let ext = super::super::alg_eq::real_roots(eq_p)?;
    if ext.unresolved_real {
        return Ok(false);
    }
    for (rt, _) in ext.roots {
        if point_in_intervals(&rt, base_dom) == Some(true)
            && point_in_intervals(&rt, branch_iv) == Some(true)
        {
            rts.push(rt);
        }
    }
    Ok(true)
}

fn match_abs_sum_eq(l: &Expr, r: &Expr, x1: &SymbolId, x2: &SymbolId) -> Option<Rat> {
    let (sum_e, c) = match (const_rat(r), const_rat(l)) {
        (Some(v), None) => (l, v),
        (None, Some(v)) => (r, v),
        _ => return None,
    };
    let Expr::Add(xs) = sum_e else {
        return None;
    };
    let [a, b] = xs.as_slice() else {
        return None;
    };
    let is_abs = |e: &Expr, s: &SymbolId| matches!(e, Expr::Func(FuncKind::Abs, args) if args.len() == 1 && args[0] == Expr::Symbol(s.clone()));
    ((is_abs(a, x1) && is_abs(b, x2)) || (is_abs(a, x2) && is_abs(b, x1))).then_some(c)
}

pub(super) fn solve_vieta_ineq_conds(
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    conds: &[&Expr],
    x1: &SymbolId,
    x2: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    if conds.len() == 1 {
        let Expr::Rel(op, l, r) = conds[0] else {
            return Ok(None);
        };
        if let Some((num, den)) = sym_poly_to_param_rat(&diff_expr(l, r), pa, pb, pc, x1, x2)? {
            return Ok(solve_rat_ineq_polys(&num, &den, *op));
        }
        return Ok(None);
    }
    if conds.len() == 2 {
        if let Some((strict, c)) = match_both_abs_lt(conds, x1, x2) {
            return Ok(solve_roots_in_open_sym(pa, pb, pc, &c, strict));
        }
        if let Some((is_gt, strict, c)) = match_both_bound(conds, x1, x2) {
            return Ok(solve_roots_one_sided(pa, pb, pc, &c, is_gt, strict));
        }
    }
    Ok(None)
}

fn solve_rat_ineq_polys(num: &UniPoly, den: &UniPoly, op: RelOp) -> Option<Vec<Interval>> {
    let prod = num.checked_mul(den).ok()?;
    let iv_prod = solve_poly_ineq(&prod, op)?;
    let iv_nz = solve_poly_ineq(den, RelOp::Neq)?;
    intersect_intervals(&iv_prod, &iv_nz)
}

/// Converts symmetric polynomials `x1^2+x2^2 - K`, `x1^3+x2^3 - K`, `(x1-c)(x2-c) - K`
/// into `(numer(a), denom(a))` where `denom(a) = A(a)^d`.
fn sym_poly_to_param_rat(
    expr: &Expr,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    x1: &SymbolId,
    x2: &SymbolId,
) -> Result<Option<(UniPoly, UniPoly)>, Unsupported> {
    let Some(mp) = MultiPoly::from_expr(expr)? else {
        return Ok(None);
    };
    let c0 = poly_const(&mp);
    let no_const = mp.checked_sub(&MultiPoly::constant(c0.clone()))?;
    if let Some(res) = sym_power_sum_rat(&no_const, &c0, pa, pb, pc, x1, x2)? {
        return Ok(Some(res));
    }
    let s1 = MultiPoly::var(x1.clone()).checked_add(&MultiPoly::var(x2.clone()))?;
    let p1 = MultiPoly::var(x1.clone()).checked_mul(&MultiPoly::var(x2.clone()))?;
    let (cp, cs1, cs2) = (
        poly_coeff_2(&mp, x1, x2),
        poly_coeff_1(&mp, x1, 1),
        poly_coeff_1(&mp, x2, 1),
    );
    if cs1 == cs2 {
        let rebuilt = MultiPoly::constant(c0.clone())
            .checked_add(&s1.checked_scale(&cs1)?)?
            .checked_add(&p1.checked_scale(&cp)?)?;
        if rebuilt == mp {
            let num = pa
                .checked_scale(&c0)?
                .checked_sub(&pb.checked_scale(&cs1)?)?
                .checked_add(&pc.checked_scale(&cp)?)?;
            return Ok(Some((num, pa.clone())));
        }
    }
    Ok(None)
}

fn sym_power_sum_rat(
    no_const: &MultiPoly,
    c0: &Rat,
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    x1: &SymbolId,
    x2: &SymbolId,
) -> Result<Option<(UniPoly, UniPoly)>, Unsupported> {
    let p2 = MultiPoly::var(x1.clone())
        .checked_pow(2)?
        .checked_add(&MultiPoly::var(x2.clone()).checked_pow(2)?)?;
    if *no_const == p2 {
        let a2 = pa.checked_mul(pa)?;
        let num = pb
            .checked_mul(pb)?
            .checked_sub(&pa.checked_mul(pc)?.checked_scale(&Rat::from_i64(2))?)?
            .checked_add(&a2.checked_scale(c0)?)?;
        return Ok(Some((num, a2)));
    }
    let p3 = MultiPoly::var(x1.clone())
        .checked_pow(3)?
        .checked_add(&MultiPoly::var(x2.clone()).checked_pow(3)?)?;
    if *no_const == p3 {
        let a3 = pa.checked_mul(pa)?.checked_mul(pa)?;
        let b3 = pb.checked_mul(pb)?.checked_mul(pb)?;
        let num = b3
            .checked_neg()?
            .checked_add(
                &pa.checked_mul(pb)?
                    .checked_mul(pc)?
                    .checked_scale(&Rat::from_i64(3))?,
            )?
            .checked_add(&a3.checked_scale(c0)?)?;
        return Ok(Some((num, a3)));
    }
    Ok(None)
}

fn match_both_abs_lt(conds: &[&Expr], x1: &SymbolId, x2: &SymbolId) -> Option<(bool, Rat)> {
    let parse_one = |e: &Expr| -> Option<(SymbolId, bool, Rat)> {
        let Expr::Rel(op, l, r) = e else {
            return None;
        };
        let (eff, abs_e, c) = match (l.as_ref(), r.as_ref()) {
            (Expr::Func(FuncKind::Abs, a), rhs) if a.len() == 1 => (*op, &a[0], const_rat(rhs)?),
            (lhs, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => {
                (flip_rel(*op), &a[0], const_rat(lhs)?)
            }
            _ => return None,
        };
        let Expr::Symbol(s) = abs_e else {
            return None;
        };
        matches!(eff, RelOp::Lt | RelOp::Le).then_some((s.clone(), eff == RelOp::Lt, c))
    };
    let (s1, st1, c1) = parse_one(conds[0])?;
    let (s2, st2, c2) = parse_one(conds[1])?;
    let pair = (s1 == *x1 && s2 == *x2) || (s1 == *x2 && s2 == *x1);
    (pair && st1 == st2 && c1 == c2 && c1.is_positive()).then_some((st1, c1))
}

fn match_both_bound(conds: &[&Expr], x1: &SymbolId, x2: &SymbolId) -> Option<(bool, bool, Rat)> {
    let parse_one = |e: &Expr| -> Option<(SymbolId, bool, bool, Rat)> {
        let Expr::Rel(op, l, r) = e else {
            return None;
        };
        let (s, eff, c) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), rhs) => (s, *op, const_rat(rhs)?),
            (lhs, Expr::Symbol(s)) => (s, flip_rel(*op), const_rat(lhs)?),
            _ => return None,
        };
        match eff {
            RelOp::Gt => Some((s.clone(), true, true, c)),
            RelOp::Ge => Some((s.clone(), true, false, c)),
            RelOp::Lt => Some((s.clone(), false, true, c)),
            RelOp::Le => Some((s.clone(), false, false, c)),
            _ => None,
        }
    };
    let (s1, g1, st1, c1) = parse_one(conds[0])?;
    let (s2, g2, st2, c2) = parse_one(conds[1])?;
    let pair = (s1 == *x1 && s2 == *x2) || (s1 == *x2 && s2 == *x1);
    (pair && g1 == g2 && st1 == st2 && c1 == c2).then_some((g1, st1, c1))
}

fn eval_quad_at_rat(pa: &UniPoly, pb: &UniPoly, pc: &UniPoly, c: &Rat) -> Option<UniPoly> {
    let c2 = c.checked_mul(c).ok()?;
    pa.checked_scale(&c2)
        .ok()?
        .checked_add(&pb.checked_scale(c).ok()?)
        .ok()?
        .checked_add(pc)
        .ok()
}

fn solve_roots_in_open_sym(
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    c: &Rat,
    strict: bool,
) -> Option<Vec<Interval>> {
    let op = if strict { RelOp::Gt } else { RelOp::Ge };
    let af_pos = pa.checked_mul(&eval_quad_at_rat(pa, pb, pc, c)?).ok()?;
    let af_neg = pa
        .checked_mul(&eval_quad_at_rat(pa, pb, pc, &c.neg_val())?)
        .ok()?;
    let two_c = c.checked_mul(&Rat::from_i64(2)).ok()?;
    let v1 = pa
        .checked_scale(&two_c)
        .ok()?
        .checked_add(pb)
        .ok()?
        .checked_mul(pa)
        .ok()?;
    let v2 = pa
        .checked_scale(&two_c)
        .ok()?
        .checked_sub(pb)
        .ok()?
        .checked_mul(pa)
        .ok()?;
    let i1 = solve_poly_ineq(&af_pos, op)?;
    let i2 = solve_poly_ineq(&af_neg, op)?;
    let i3 = solve_poly_ineq(&v1, op)?;
    let i4 = solve_poly_ineq(&v2, op)?;
    let a = intersect_intervals(&i1, &i2)?;
    let b = intersect_intervals(&i3, &i4)?;
    intersect_intervals(&a, &b)
}

fn solve_roots_one_sided(
    pa: &UniPoly,
    pb: &UniPoly,
    pc: &UniPoly,
    c: &Rat,
    is_gt: bool,
    strict: bool,
) -> Option<Vec<Interval>> {
    let op = if strict { RelOp::Gt } else { RelOp::Ge };
    let af = pa.checked_mul(&eval_quad_at_rat(pa, pb, pc, c)?).ok()?;
    let two_c = c.checked_mul(&Rat::from_i64(2)).ok()?;
    let v_num = if is_gt {
        pb.checked_neg()
            .ok()?
            .checked_sub(&pa.checked_scale(&two_c).ok()?)
            .ok()?
    } else {
        pa.checked_scale(&two_c).ok()?.checked_add(pb).ok()?
    };
    let v_prod = v_num.checked_mul(pa).ok()?;
    let i1 = solve_poly_ineq(&af, op)?;
    let i2 = solve_poly_ineq(&v_prod, op)?;
    intersect_intervals(&i1, &i2)
}
