//! Homogeneous `abs`-log 2-atom systems (LE2c: `[121]`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::build_tuple_sol;
use super::common::{
    Tuple, const_rat, dedup_tuples, diff_expr, poly_coeff_1, poly_coeff_2, poly_const, rat_expr,
    solve_quad_rat, tuple_ok,
};
use super::logexp_comp::{find_first_log_node, replace_exact_expr};
use super::logexp_poly::solve_2var_linear_elim;

/// LE2c (`[121]`): homogeneous quadratic in `(u, log_b(arg))` + `c*|u| + d*log_b(arg)^2 + e = 0`.
pub(super) fn try_solve_homog_abs_log(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (vx, vy) = (&vars[0], &vars[1]);
    let (u, v) = (SymbolId::new("__u_hl"), SymbolId::new("__v_hl"));
    for (eq_abs, eq_hom) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let Some((base, log_arg, abs_arg, ratios, (cu, cv2, cc))) =
            parse_homog_abs_log(eq_abs, eq_hom, vx, vy, &u, &v)?
        else {
            continue;
        };
        let tuples = lift_homog_abs_tuples(
            items,
            vx,
            vy,
            &base,
            &log_arg,
            &abs_arg,
            ratios,
            (&cu, &cv2, &cc),
        )?;
        return Ok(build_tuple_sol(
            input,
            vars.to_vec(),
            dedup_tuples(vars, tuples),
            "sys_v43_log_exp_elim",
            Vec::new(),
        ));
    }
    Ok(None)
}

type HomogAbsParsed = (Rat, Expr, Expr, Vec<Expr>, (Rat, Rat, Rat));

fn parse_homog_abs_log(
    eq_abs: &Expr,
    eq_hom: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<HomogAbsParsed>, Unsupported> {
    let Some(log_atom) = find_first_log_node(eq_abs) else {
        return Ok(None);
    };
    let Expr::Func(FuncKind::Log, largs) = &log_atom else {
        return Ok(None);
    };
    let Some(base) = const_rat(&largs[1]).filter(|b| b.is_positive() && !b.is_one()) else {
        return Ok(None);
    };
    let Some(abs_arg) = find_outer_abs_arg(eq_abs, &log_atom) else {
        return Ok(None);
    };
    let Some(ratios) = parse_homog_ratios(eq_hom, &log_atom, &abs_arg, vx, vy, u, v)? else {
        return Ok(None);
    };
    let Some(coeffs) = parse_abs_quad_coeffs(eq_abs, &log_atom, &abs_arg, vx, vy, u, v)? else {
        return Ok(None);
    };
    Ok(Some((base, largs[0].clone(), abs_arg, ratios, coeffs)))
}

fn parse_homog_ratios(
    eq_hom: &Expr,
    log_atom: &Expr,
    abs_arg: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l2, r2) = eq_hom else {
        return Ok(None);
    };
    let rw_hom = replace_exact_expr(
        &replace_exact_expr(&diff_expr(l2, r2), log_atom, &Expr::Symbol(v.clone())),
        abs_arg,
        &Expr::Symbol(u.clone()),
    );
    let Some(m_hom) = MultiPoly::from_expr(&rw_hom)? else {
        return Ok(None);
    };
    let (a, b, c) = (
        poly_coeff_1(&m_hom, u, 2),
        poly_coeff_2(&m_hom, u, v),
        poly_coeff_1(&m_hom, v, 2),
    );
    if m_hom.degree_in(vx) > 0
        || m_hom.degree_in(vy) > 0
        || a.is_zero()
        || !m_hom.terms().keys().all(|m| m.values().sum::<u32>() == 2)
    {
        return Ok(None);
    }
    Ok(solve_quad_rat(&a, &b, &c))
}

fn parse_abs_quad_coeffs(
    eq_abs: &Expr,
    log_atom: &Expr,
    abs_arg: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<(Rat, Rat, Rat)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l1, r1) = eq_abs else {
        return Ok(None);
    };
    let abs_u = Expr::func(FuncKind::Abs, vec![abs_arg.clone()]);
    let rw_abs = replace_exact_expr(
        &replace_exact_expr(&diff_expr(l1, r1), &abs_u, &Expr::Symbol(u.clone())),
        log_atom,
        &Expr::Symbol(v.clone()),
    );
    let Some(m_abs) = MultiPoly::from_expr(&rw_abs)? else {
        return Ok(None);
    };
    if m_abs.degree_in(vx) > 0 || m_abs.degree_in(vy) > 0 {
        return Ok(None);
    }
    let (cu, cv2, cc) = (
        poly_coeff_1(&m_abs, u, 1),
        poly_coeff_1(&m_abs, v, 2),
        poly_const(&m_abs),
    );
    Ok((!cu.is_zero() && !cv2.is_zero()).then_some((cu, cv2, cc)))
}

#[allow(clippy::too_many_arguments)]
fn lift_homog_abs_tuples(
    items: &[Expr],
    vx: &SymbolId,
    vy: &SymbolId,
    base: &Rat,
    log_arg: &Expr,
    abs_arg: &Expr,
    ratios: Vec<Expr>,
    coeffs: (&Rat, &Rat, &Rat),
) -> Result<Vec<Tuple>, Unsupported> {
    let (cu, cv2, cc) = coeffs;
    let mut tuples = Vec::new();
    for r_e in ratios {
        let Some(ratio) = const_rat(&r_e) else {
            continue;
        };
        let Some(v_abs_rts) = solve_quad_rat(
            cv2,
            &cu.checked_mul(&ratio.abs()).ok().unwrap_or_else(Rat::zero),
            cc,
        ) else {
            continue;
        };
        for va_e in v_abs_rts {
            let Some(va) = const_rat(&va_e).filter(|r| !r.is_negative()) else {
                continue;
            };
            for sgn in [-1i64, 1i64] {
                let v_val = va
                    .checked_mul(&Rat::from_i64(sgn))
                    .ok()
                    .unwrap_or_else(Rat::zero);
                let u_val = ratio.checked_mul(&v_val).ok().unwrap_or_else(Rat::zero);
                if !v_val.is_integer() {
                    continue;
                }
                let Ok(bv) = base
                    .checked_pow(i32::try_from(v_val.numer().to_i64().unwrap_or(0)).unwrap_or(0))
                else {
                    continue;
                };
                for cand in solve_abs_lin_2var(abs_arg, log_arg, &u_val, &bv, vx, vy)? {
                    if tuple_ok(items, &cand) {
                        tuples.push(cand);
                    }
                }
            }
        }
    }
    Ok(tuples)
}

fn find_outer_abs_arg(e: &Expr, skip: &Expr) -> Option<Expr> {
    if e == skip {
        return None;
    }
    if let Expr::Func(FuncKind::Abs, a) = e
        && a.len() == 1
    {
        return Some(a[0].clone());
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_outer_abs_arg(x, skip))
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            find_outer_abs_arg(b, skip).or_else(|| find_outer_abs_arg(ex, skip))
        }
        _ => None,
    }
}

fn solve_abs_lin_2var(
    u_expr: &Expr,
    arg_expr: &Expr,
    u_val: &Rat,
    arg_val: &Rat,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Result<Vec<Tuple>, Unsupported> {
    let mut out = Vec::new();
    for x_sign in [1i64, -1i64] {
        let abs_x = Expr::func(FuncKind::Abs, vec![Expr::Symbol(vx.clone())]);
        let repl_x = if x_sign == 1 {
            Expr::Symbol(vx.clone())
        } else {
            Expr::mul(vec![Expr::int(-1), Expr::Symbol(vx.clone())])
        };
        let a_lin = replace_exact_expr(arg_expr, &abs_x, &repl_x);
        let (Some(m1), Some(m2)) = (
            MultiPoly::from_expr(&diff_expr(u_expr, &rat_expr(u_val)))?,
            MultiPoly::from_expr(&diff_expr(&a_lin, &rat_expr(arg_val)))?,
        ) else {
            continue;
        };
        if let Some(ts) = solve_2var_linear_elim(&m1, &m2, vx, vy)? {
            for t in ts {
                if let Some(xv) = t.get(vx).and_then(const_rat)
                    && ((x_sign == 1 && !xv.is_negative()) || (x_sign == -1 && !xv.is_positive()))
                {
                    out.push(t);
                }
            }
        }
    }
    Ok(out)
}
