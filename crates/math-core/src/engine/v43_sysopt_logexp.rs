//! Family C2-logexp (part 1): Prime-power log-lift algebraic reduction (linear,
//! biquadratic, homogeneous) and 2-atom exp/log substitution routes (`[15]`,
//! `[82]`, `[83]`, `[99]`, `[121]`, `[139]`, `[154]`, `[164]`, `[170]`, `[187]`,
//! `[202]`, `[216]`, `[225]`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported};

use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::{
    Tuple, clean, const_rat, dedup_exprs, dedup_tuples, diff_expr, rat_expr, tuple_ok,
};
use super::logexp_ext;
use super::{build_root_sol, build_tuple_sol};

/// Attempts extended log/exp system routes.
pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::System(items) = input else {
        return Ok(None);
    };
    if !(2..=5).contains(&items.len()) {
        return Ok(None);
    }
    if let Some(res) = try_solve_1var_log_poly_side(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_log_lift_2var(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_exp::try_solve_linear_exp_2var(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_exp::try_solve_sym_prod_exp(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_comp::try_solve_composite_2atom(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_vbase::try_solve_varbase_log_sys(input, items, opts)? {
        return Ok(Some(res));
    }
    logexp_ext::try_solve_ext(input, items, opts)
}

/// Normalizes `log_{p^k}(A)` -> `(1/k) * log_p(A)` for exact rational base `B = p^k`.
pub(super) fn prime_base_power(b: &Rat) -> Option<(Rat, i64)> {
    let bases: [i64; 7] = [2, 3, 5, 7, 10, 6, 11];
    for p in bases {
        let pr = Rat::from_i64(p);
        for k in -6i64..=6i64 {
            if k == 0 {
                continue;
            }
            if let Ok(pw) = pr.checked_pow(i32::try_from(k).ok()?)
                && pw == *b
            {
                return Some((pr, k));
            }
        }
    }
    None
}

/// LE1a: 1-var log polynomial equation + side inequality (`[216]`).
fn try_solve_1var_log_poly_side(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, eq, side)) = split_1var_eq_side(items, opts) else {
        return Ok(None);
    };
    let Some(base) = find_first_const_log_base(eq) else {
        return Ok(None);
    };
    let (prim_b, _) = prime_base_power(&base).unwrap_or((base, 1));
    let t_sym = SymbolId::new("__t_log");
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let Some(rw) = rewrite_log_monomial_var(&diff_expr(l, r), &var, &prim_b, &t_sym) else {
        return Ok(None);
    };
    let Some(poly) = UniPoly::from_expr(&rw, &t_sym)? else {
        return Ok(None);
    };
    if poly.is_zero() || poly.degree().is_none_or(|d| d == 0) {
        return Ok(None);
    }
    let ext = real_roots(&poly)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut roots = Vec::new();
    for (t_rt, _) in ext.roots {
        let x_val = clean(&Expr::pow(rat_expr(&prim_b), t_rt));
        let env = BTreeMap::from([(var.clone(), x_val.clone())]);
        if super::common::eval_rel_at(side, &env) == Some(true)
            && super::common::eval_rel_at(eq, &env) == Some(true)
        {
            roots.push(x_val);
        }
    }
    Ok(build_root_sol(
        input,
        var,
        dedup_exprs(roots),
        "sys_v43_side_ineq",
        MethodId::LogarithmicEqStandard,
    ))
}

fn split_1var_eq_side<'a>(
    items: &'a [Expr],
    opts: &Opts,
) -> Option<(SymbolId, &'a Expr, &'a Expr)> {
    if items.len() != 2 {
        return None;
    }
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return None;
    }
    match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(op, _, _)) if *op != RelOp::Eq => {
            Some((var, &items[0], &items[1]))
        }
        (Expr::Rel(op, _, _), Expr::Rel(RelOp::Eq, _, _)) if *op != RelOp::Eq => {
            Some((var, &items[1], &items[0]))
        }
        _ => None,
    }
}

pub(super) fn find_first_const_log_base(e: &Expr) -> Option<Rat> {
    if let Expr::Func(FuncKind::Log, args) = e
        && args.len() == 2
        && let Some(b) = const_rat(&args[1])
        && b.is_positive()
        && !b.is_one()
    {
        return Some(b);
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(find_first_const_log_base)
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            find_first_const_log_base(b).or_else(|| find_first_const_log_base(ex))
        }
        _ => None,
    }
}

fn rewrite_log_monomial_var(e: &Expr, var: &SymbolId, base: &Rat, t: &SymbolId) -> Option<Expr> {
    if let Expr::Func(FuncKind::Log, args) = e
        && args.len() == 2
    {
        let b = const_rat(&args[1])?;
        let (pb, bk) = prime_base_power(&b)?;
        if pb != *base {
            return None;
        }
        let inv_k = Rat::new(Int::one(), Int::from_i64(bk)).ok()?;
        let (c, deg) = extract_var_monomial(&args[0], var)?;
        if deg <= 0 || !c.is_positive() {
            return None;
        }
        let log_c = if c.is_one() {
            Rat::zero()
        } else {
            let (pc, ck) = prime_base_power(&c)?;
            if pc != *base {
                return None;
            }
            Rat::from_i64(ck)
        };
        let inner = Expr::add(vec![
            rat_expr(&log_c),
            Expr::mul(vec![Expr::int(deg), Expr::Symbol(t.clone())]),
        ]);
        return Some(Expr::mul(vec![rat_expr(&inv_k), inner]));
    }
    match e {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_log_monomial_var(x, var, base, t))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_log_monomial_var(x, var, base, t))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rewrite_log_monomial_var(b, var, base, t)?,
            rewrite_log_monomial_var(ex, var, base, t)?,
        )),
        _ => Some(e.clone()),
    }
}

pub(super) fn extract_var_monomial(e: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    match e {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Int(_) | Expr::Rat(_) => Some((const_rat(e)?, 0)),
        Expr::Mul(xs) => {
            let (mut c, mut d) = (Rat::one(), 0i64);
            for x in xs {
                let (cx, dx) = extract_var_monomial(x, var)?;
                c = c.checked_mul(&cx).ok()?;
                d = d.checked_add(dx)?;
            }
            Some((c, d))
        }
        Expr::Pow(b, ex) => {
            let k = const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?;
            let (cb, db) = extract_var_monomial(b, var)?;
            Some((
                cb.checked_pow(i32::try_from(k).ok()?).ok()?,
                db.checked_mul(k)?,
            ))
        }
        _ => None,
    }
}

/// LE1b: 2-var prime-power log-lift to algebraic system (`[15]`, `[154]`, `[187]`).
fn try_solve_log_lift_2var(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2
        || opts.target_var().is_some()
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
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
    let Some(lifted) = lift_2var_log_items(items)? else {
        return Ok(None);
    };
    let Some(cands) =
        super::logexp_poly::solve_2var_poly_pair(&lifted[0], &lifted[1], &vars[0], &vars[1])?
    else {
        return Ok(None);
    };
    let valid: Vec<Tuple> = cands.into_iter().filter(|t| tuple_ok(items, t)).collect();
    Ok(build_tuple_sol(
        input,
        vars.clone(),
        dedup_tuples(&vars, valid),
        "sys_v43_log_exp_elim",
        Vec::new(),
    ))
}

fn lift_2var_log_items(items: &[Expr]) -> Result<Option<Vec<MultiPoly>>, Unsupported> {
    let mut lifted = Vec::with_capacity(2);
    let mut any_log = false;
    for eq in items {
        if find_first_const_log_base(eq).is_some() {
            any_log = true;
            let Some(alg_mp) = lift_log_eq_to_poly(eq)? else {
                return Ok(None);
            };
            lifted.push(alg_mp);
        } else {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return Ok(None);
            };
            let Some(mp) = MultiPoly::from_expr(&diff_expr(l, r))? else {
                return Ok(None);
            };
            lifted.push(mp);
        }
    }
    Ok(any_log.then_some(lifted))
}

/// Lifts a commensurable-base log equation `sum c_i log_{p^k}(A_i) = const` into `MultiPoly = 0`.
pub(super) fn lift_log_eq_to_poly(eq: &Expr) -> Result<Option<MultiPoly>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let Some((b, const_sum, log_items)) = parse_log_eq_terms(&diff_expr(l, r)) else {
        return Ok(None);
    };
    let mut scale = 1i64;
    for (c, _) in &log_items {
        let Some(d) = c.denom().to_i64() else {
            return Ok(None);
        };
        scale = lcm_i64(scale, d)?;
    }
    if scale > 6 {
        return Ok(None);
    }
    let Ok(rhs_exp_r) = const_sum.neg_val().checked_mul(&Rat::from_i64(scale)) else {
        return Ok(None);
    };
    let Some(rhs_exp) = rhs_exp_r
        .is_integer()
        .then(|| rhs_exp_r.numer().to_i64())
        .flatten()
        .filter(|e| e.unsigned_abs() <= 8)
    else {
        return Ok(None);
    };
    let Ok(rhs_val) = b.checked_pow(i32::try_from(rhs_exp).unwrap_or(0)) else {
        return Ok(None);
    };
    let (mut num, mut den) = (MultiPoly::one(), MultiPoly::constant(rhs_val));
    for (c, arg) in log_items {
        let Some(ei) = c
            .checked_mul(&Rat::from_i64(scale))
            .ok()
            .and_then(|er| er.numer().to_i64())
            .filter(|e| e.unsigned_abs() <= 4)
        else {
            return Ok(None);
        };
        let Some(amp) = MultiPoly::from_expr(&arg)? else {
            return Ok(None);
        };
        let p = u32::try_from(ei.unsigned_abs()).unwrap_or(0);
        if ei > 0 {
            num = num.checked_mul(&amp.checked_pow(p)?)?;
        } else if ei < 0 {
            den = den.checked_mul(&amp.checked_pow(p)?)?;
        }
    }
    Ok(Some(num.checked_sub(&den)?))
}

type LogEqTerms = (Rat, Rat, Vec<(Rat, Expr)>);

fn parse_log_eq_terms(diff: &Expr) -> Option<LogEqTerms> {
    let mut terms = Vec::new();
    flatten_add_terms(diff, &mut terms);
    let (mut base, mut log_items, mut const_sum) = (None, Vec::new(), Rat::zero());
    for t in terms {
        if let Some(c) = const_rat(&t) {
            const_sum = const_sum.checked_add(&c).ok()?;
            continue;
        }
        let (coeff, arg, b) = peel_scaled_log(&t)?;
        let (pb, bk) = prime_base_power(&b)?;
        if let Some(prev) = &base {
            if prev != &pb {
                return None;
            }
        } else {
            base = Some(pb);
        }
        log_items.push((coeff.checked_div(&Rat::from_i64(bk)).ok()?, arg));
    }
    (!log_items.is_empty()).then(|| Some((base?, const_sum, log_items)))?
}

pub(super) fn flatten_add_terms(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(xs) => {
            for x in xs {
                flatten_add_terms(x, out);
            }
        }
        _ => out.push(e.clone()),
    }
}

fn peel_scaled_log(t: &Expr) -> Option<(Rat, Expr, Rat)> {
    match t {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((Rat::one(), args[0].clone(), const_rat(&args[1])?))
        }
        Expr::Mul(xs) => {
            let (mut c, mut found) = (Rat::one(), None);
            for x in xs {
                if let Expr::Func(FuncKind::Log, args) = x
                    && args.len() == 2
                    && found.is_none()
                {
                    found = Some((args[0].clone(), const_rat(&args[1])?));
                } else {
                    c = c.checked_mul(&const_rat(x)?).ok()?;
                }
            }
            let (arg, b) = found?;
            Some((c, arg, b))
        }
        _ => None,
    }
}

fn lcm_i64(a: i64, b: i64) -> Result<i64, Unsupported> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    if x == 0 {
        return Ok(1);
    }
    (a / x)
        .checked_mul(b)
        .map(i64::abs)
        .ok_or(Unsupported::OutOfScope("overflow"))
}
