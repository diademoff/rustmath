//! Variable-base logarithmic systems (LE2d: `[82]`, `[99]`, `[170]`, `[225]`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::build_tuple_sol;
use super::common::{
    Tuple, clean, const_rat, dedup_tuples, diff_expr, rat_expr, sub_one, tuple_ok,
};
use super::logexp::{extract_var_monomial, prime_base_power};
use super::logexp_comp::{find_first_log_node, replace_exact_expr};
use super::logexp_poly::solve_2var_linear_elim;

/// LE2d: Variable-base log systems (`[82]`, `[99]`, `[170]`, `[225]`).
pub(super) fn try_solve_varbase_log_sys(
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
    if let Some(res) = try_solve_sqrt_varbase_log(input, items, &vars)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_recip_sq_varbase(input, items, &vars)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_prod_varbase_log(input, items, &vars)? {
        return Ok(Some(res));
    }
    try_solve_pow_div_log(input, items, &vars)
}

fn try_solve_sqrt_varbase_log(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (vx, vy) = (&vars[0], &vars[1]);
    for (eq_log, eq_alg) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let Some((bx, am, sq)) = parse_sqrt_varbase_eq(eq_log)? else {
            continue;
        };
        let ext = real_roots(&sq)?;
        if ext.unresolved_real {
            continue;
        }
        let Expr::Rel(RelOp::Eq, al, ar) = eq_alg else {
            continue;
        };
        let Some(alg_mp) = MultiPoly::from_expr(&diff_expr(al, ar))? else {
            continue;
        };
        let mut tuples = Vec::new();
        for (t_rt, _) in ext.roots {
            if const_rat(&t_rt) != Some(Rat::one()) {
                continue;
            }
            let lin_mp = am.checked_sub(&MultiPoly::var(bx.clone()))?;
            if let Some(ts) = solve_2var_linear_elim(&lin_mp, &alg_mp, vx, vy)? {
                tuples.extend(ts.into_iter().filter(|cand| tuple_ok(items, cand)));
            }
        }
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

fn parse_sqrt_varbase_eq(
    eq_log: &Expr,
) -> Result<Option<(SymbolId, MultiPoly, UniPoly)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq_log else {
        return Ok(None);
    };
    let (Expr::Func(FuncKind::Sqrt, sa), Expr::Func(FuncKind::Log, ra)) = (l.as_ref(), r.as_ref())
    else {
        return Ok(None);
    };
    if sa.len() != 1 || ra.len() != 2 {
        return Ok(None);
    }
    let Some(Expr::Func(FuncKind::Log, la)) = find_first_log_node(&sa[0]) else {
        return Ok(None);
    };
    let (arg, base) = (&la[0], &la[1]);
    let Expr::Symbol(bx) = base else {
        return Ok(None);
    };
    if &ra[1] != base {
        return Ok(None);
    }
    let t_sym = SymbolId::new("__t_sv");
    let log_t = Expr::log(arg.clone(), base.clone());
    let lhs_in = replace_exact_expr(&sa[0], &log_t, &Expr::Symbol(t_sym.clone()));
    let Some(lp) = UniPoly::from_expr(&lhs_in, &t_sym)? else {
        return Ok(None);
    };
    let (Some(am), Some(rm)) = (MultiPoly::from_expr(arg)?, MultiPoly::from_expr(&ra[0])?) else {
        return Ok(None);
    };
    if rm != MultiPoly::var(bx.clone()).checked_mul(&am)? {
        return Ok(None);
    }
    let rp = UniPoly::from_coeffs(vec![Rat::one(), Rat::one()])?;
    Ok(Some((
        bx.clone(),
        am,
        rp.checked_mul(&rp)?.checked_sub(&lp)?,
    )))
}

fn try_solve_recip_sq_varbase(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (vx, vy) = (&vars[0], &vars[1]);
    for (eq1, eq2) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let Some((eq_ab, eq_cd)) = parse_recip_sq_pair(eq1, eq2)? else {
            continue;
        };
        let Some(ts) = solve_2var_linear_elim(&eq_ab, &eq_cd, vx, vy)? else {
            continue;
        };
        let valid: Vec<Tuple> = ts.into_iter().filter(|t| tuple_ok(items, t)).collect();
        return Ok(build_tuple_sol(
            input,
            vars.to_vec(),
            dedup_tuples(vars, valid),
            "sys_v43_log_exp_elim",
            Vec::new(),
        ));
    }
    Ok(None)
}

fn parse_recip_sq_pair(
    eq1: &Expr,
    eq2: &Expr,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) = (eq1, eq2) else {
        return Ok(None);
    };
    if const_rat(r1) != Some(Rat::from_i64(4)) || const_rat(r2) != Some(Rat::from_i64(2)) {
        return Ok(None);
    }
    let (Expr::Add(a1), Expr::Add(a2)) = (l1.as_ref(), l2.as_ref()) else {
        return Ok(None);
    };
    let (
        [
            Expr::Func(FuncKind::Log, lg1),
            Expr::Func(FuncKind::Log, lg2),
        ],
        [
            Expr::Func(FuncKind::Log, lg3),
            Expr::Func(FuncKind::Log, lg4),
        ],
    ) = (a1.as_slice(), a2.as_slice())
    else {
        return Ok(None);
    };
    if lg1.len() != 2 || lg2.len() != 2 || lg3.len() != 2 || lg4.len() != 2 {
        return Ok(None);
    }
    if lg3[1] != lg1[1] || lg4[1] != lg2[1] {
        return Ok(None);
    }
    let (Some(b1), Some(b2), Some(arg1), Some(arg2), Some(c3), Some(c4)) = (
        MultiPoly::from_expr(&lg1[1])?,
        MultiPoly::from_expr(&lg2[1])?,
        MultiPoly::from_expr(&lg1[0])?,
        MultiPoly::from_expr(&lg2[0])?,
        MultiPoly::from_expr(&lg3[0])?,
        MultiPoly::from_expr(&lg4[0])?,
    ) else {
        return Ok(None);
    };
    if arg1 != b2.checked_pow(2)? || arg2 != b1.checked_pow(2)? {
        return Ok(None);
    }
    Ok(Some((
        b1.checked_sub(&b2)?,
        c3.checked_mul(&c4)?.checked_sub(&b1.checked_pow(2)?)?,
    )))
}

fn try_solve_prod_varbase_log(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (vx, vy) = (&vars[0], &vars[1]);
    for (eq_log, eq_lin) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) = (eq_log, eq_lin) else {
            continue;
        };
        let (Some(rhs_c), Expr::Mul(fs)) = (const_rat(r1), l1.as_ref()) else {
            continue;
        };
        let [Expr::Func(FuncKind::Log, g1), Expr::Func(FuncKind::Log, g2)] = fs.as_slice() else {
            continue;
        };
        if g1.len() != 2 || g2.len() != 2 {
            continue;
        }
        let Some(base) = const_rat(&g1[1]).filter(|b| b.is_positive() && !b.is_one()) else {
            continue;
        };
        let Some(m_lin) = MultiPoly::from_expr(&diff_expr(l2, r2))? else {
            continue;
        };
        if !m_lin.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            continue;
        }
        for (x, y) in [(vx, vy), (vy, vx)] {
            if let Some(tuples) =
                solve_prod_varbase_order(items, g1, g2, &base, &rhs_c, &m_lin, x, y)?
            {
                return Ok(build_tuple_sol(
                    input,
                    vars.to_vec(),
                    dedup_tuples(vars, tuples),
                    "sys_v43_log_exp_elim",
                    Vec::new(),
                ));
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn solve_prod_varbase_order(
    items: &[Expr],
    g1: &[Expr],
    g2: &[Expr],
    base: &Rat,
    rhs_c: &Rat,
    m_lin: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let Some(m_xy) = MultiPoly::from_expr(&g1[0])? else {
        return Ok(None);
    };
    let want_xy = MultiPoly::var(x.clone()).checked_mul(&MultiPoly::var(y.clone()))?;
    if m_xy != want_xy || g2[0] != Expr::Symbol(y.clone()) {
        return Ok(None);
    }
    let Some((k, 1)) = extract_var_monomial(&g2[1], x) else {
        return Ok(None);
    };
    let Some((pk, ek)) = prime_base_power(&k) else {
        return Ok(None);
    };
    if pk != *base || *rhs_c != Rat::from_i64(ek) {
        return Ok(None);
    }
    let Ok(b_pow) = base.checked_pow(i32::try_from(ek).unwrap_or(0)) else {
        return Ok(None);
    };
    let Ok(b_inv) = b_pow.checked_recip() else {
        return Ok(None);
    };
    let mut tuples = Vec::new();
    let br1 = MultiPoly::var(y.clone()).checked_sub(&MultiPoly::constant(b_pow))?;
    let br2 = want_xy.checked_sub(&MultiPoly::constant(b_inv))?;
    for br in [br1, br2] {
        if let Some(ts) = solve_2var_linear_elim(m_lin, &br, x, y)? {
            tuples.extend(ts.into_iter().filter(|cand| tuple_ok(items, cand)));
        }
    }
    Ok(Some(tuples))
}

fn try_solve_pow_div_log(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (vx, vy) = (&vars[0], &vars[1]);
    for (eq_exp, eq_y) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        for (x, y) in [(vx, vy), (vy, vx)] {
            if let Some(tuples) = solve_pow_div_order(items, eq_exp, eq_y, x, y)? {
                return Ok(build_tuple_sol(
                    input,
                    vars.to_vec(),
                    dedup_tuples(vars, tuples),
                    "sys_v43_log_exp_elim",
                    Vec::new(),
                ));
            }
        }
    }
    Ok(None)
}

fn solve_pow_div_order(
    items: &[Expr],
    eq_exp: &Expr,
    eq_y: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, ly, ry) = eq_y else {
        return Ok(None);
    };
    if ly.as_ref() != &Expr::Symbol(y.clone()) {
        return Ok(None);
    }
    let Some((num_e, base)) = match_expr_div_log(ry, x) else {
        return Ok(None);
    };
    let Some(np) = UniPoly::from_expr(&num_e, x)? else {
        return Ok(None);
    };
    if np.degree() != Some(1) || np.coeff(1) != Rat::one() || !np.coeff(0).is_integer() {
        return Ok(None);
    }
    let shift = np.coeff(0).numer().to_i64().unwrap_or(0);
    let Some(poly) = build_pow_div_poly(eq_exp, x, y, &base, shift)? else {
        return Ok(None);
    };
    let ext = real_roots(&poly)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut tuples = Vec::new();
    for (t_rt, _) in ext.roots {
        let Some(tr) = const_rat(&t_rt).filter(Rat::is_positive) else {
            continue;
        };
        let xv = super::logexp_exp::exact_log_expr(&tr, &base);
        let cand = BTreeMap::from([
            (x.clone(), xv.clone()),
            (y.clone(), clean(&sub_one(ry, x, &xv))),
        ]);
        if tuple_ok(items, &cand) {
            tuples.push(cand);
        }
    }
    Ok(Some(tuples))
}

fn build_pow_div_poly(
    eq_exp: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
    shift: i64,
) -> Result<Option<UniPoly>, Unsupported> {
    let Expr::Rel(RelOp::Eq, le, re) = eq_exp else {
        return Ok(None);
    };
    let t = SymbolId::new("__t_pdl");
    let Ok(sh_scale) = base.checked_pow(i32::try_from(shift).unwrap_or(0)) else {
        return Ok(None);
    };
    let repl_xy = Expr::mul(vec![rat_expr(&sh_scale), Expr::Symbol(t.clone())]);
    let b2_x = Expr::pow(
        rat_expr(&base.checked_mul(base).unwrap_or_else(|_| Rat::one())),
        Expr::Symbol(x.clone()),
    );
    let d = replace_exact_expr(
        &replace_exact_expr(
            &diff_expr(le, re),
            &Expr::pow(Expr::Symbol(x.clone()), Expr::Symbol(y.clone())),
            &repl_xy,
        ),
        &b2_x,
        &Expr::pow(Expr::Symbol(t.clone()), Expr::int(2)),
    );
    let Some(poly) = UniPoly::from_expr(&d, &t)? else {
        return Ok(None);
    };
    Ok((!poly.is_zero() && poly.degree().is_some_and(|deg| deg > 0)).then_some(poly))
}

fn match_expr_div_log(e: &Expr, var: &SymbolId) -> Option<(Expr, Rat)> {
    let Expr::Mul(xs) = e else { return None };
    let (mut num_fs, mut base) = (Vec::new(), None);
    for x in xs {
        if let Expr::Pow(inn, ex) = x
            && const_rat(ex) == Some(Rat::from_i64(-1))
            && let Expr::Func(FuncKind::Log, a) = inn.as_ref()
            && a.len() == 2
            && a[0] == Expr::Symbol(var.clone())
            && base.is_none()
        {
            base = Some(const_rat(&a[1]).filter(|b| b.is_positive() && !b.is_one())?);
        } else {
            num_fs.push(x.clone());
        }
    }
    let b = base?;
    let num = if num_fs.len() == 1 {
        num_fs.remove(0)
    } else {
        Expr::mul(num_fs)
    };
    Some((num, b))
}
