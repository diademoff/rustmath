//! Family C1 (part 2): Tangent-derivative / elimination / linear-`y` extrema,
//! two-circle Cauchy-Schwarz optimization, convex quadratic on bounded polygon,
//! and Vieta optimization.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported};

use crate::num::Rat;

use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::super::deriv_rules::differentiate;

use super::build_expr_sol;
use super::common::{
    clean, const_rat, diff_expr, exact_cmp, flatten_items, flip_rel, func_args, neg_expr, rat_expr,
    sub_one,
};
use super::opt::OptKind;

/// Dispatches extended multivariable, elimination, polygon, and Vieta optimization.
pub(super) fn try_solve_ext(
    input: &Expr,
    _opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = super::opt_cs::try_solve_two_circle_cs(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_poly::try_solve_polygon_quad(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_vieta::try_solve_vieta_opt(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_poly::try_solve_linear_y_opt(input) {
        return Ok(Some(res));
    }
    Ok(try_solve_elim_system_opt(input))
}

/// O5a/O5b: Tangent-derivative & factored-branch system optimization (`[25]`, `[28]`, `[29]`).
fn try_solve_elim_system_opt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() < 3 {
        return None;
    }
    let last = items.last()?;
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = last
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    if kind.is_arg() || args.len() != 2 {
        return None;
    }
    let body = &items[..items.len() - 1];
    let expanded: Vec<Expr> = body.iter().map(expand_eval_deriv).collect();
    let (mut eqs, mut bounds) = (Vec::new(), Vec::new());
    for item in flatten_items(&expanded) {
        if let Expr::Rel(RelOp::Eq, _, r) = &item {
            if func_args(r, "tuple_expr", 2).is_some() {
                continue;
            }
            eqs.push(item);
        } else if matches!(item, Expr::Rel(RelOp::Le | RelOp::Ge, _, _)) {
            bounds.push(item);
        }
    }
    let obj_sym = args[1].clone();
    if let Expr::Symbol(opt_var) = &args[0] {
        return solve_1d_tangent_opt(input, kind, opt_var, &obj_sym, &eqs, &bounds);
    }
    if let Some([Expr::Symbol(v1), Expr::Symbol(v2)]) = func_args(&args[0], "tuple_expr", 2) {
        return super::opt_poly::solve_2d_factored_opt(
            input, kind, v1, v2, &obj_sym, &eqs, &bounds,
        );
    }
    None
}

fn expand_eval_deriv(expr: &Expr) -> Expr {
    if let Some(
        [
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            Expr::Rel(RelOp::Eq, l, r),
        ],
    ) = func_args(expr, "eval_where", 2)
        && **l == Expr::Symbol(v.clone())
        && let Ok((df, _)) = differentiate(body, v)
    {
        return clean(&sub_one(&df, v, r));
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_eval_deriv).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_eval_deriv).collect()),
        Expr::Pow(b, e) => Expr::pow(expand_eval_deriv(b), expand_eval_deriv(e)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_eval_deriv).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, expand_eval_deriv(l), expand_eval_deriv(r)),
        Expr::System(xs) => Expr::system(xs.iter().map(expand_eval_deriv).collect()),
        other => other.clone(),
    }
}

fn solve_1d_tangent_opt(
    input: &Expr,
    kind: OptKind,
    opt_var: &SymbolId,
    obj_expr: &Expr,
    eqs: &[Expr],
    bounds: &[Expr],
) -> Option<(Solution, Report)> {
    let (lo, hi) = extract_rat_box(bounds, opt_var)?;
    let has_cuberoot = eqs.iter().any(has_cube_root_node);
    let (work_var, work_eqs, work_lo, work_hi) = if has_cuberoot {
        let u = SymbolId::new("__u_cb");
        let u3 = Expr::pow(Expr::Symbol(u.clone()), Expr::int(3));
        let mapped: Vec<Expr> = eqs
            .iter()
            .map(|e| simplify_cuberoot_u(&sub_one(e, opt_var, &u3), &u))
            .collect();
        (
            u,
            mapped,
            Expr::root(Expr::int(3), rat_expr(&lo)),
            Expr::root(Expr::int(3), rat_expr(&hi)),
        )
    } else {
        (opt_var.clone(), eqs.to_vec(), rat_expr(&lo), rat_expr(&hi))
    };
    let cur_obj = eliminate_aux_eqs(work_eqs, &work_var, obj_expr)?;
    let resolved = resolve_abs_on_interval(&cur_obj, &work_var, &work_lo, &work_hi)?;
    let (val, w) =
        optimize_rational_1d(kind, &resolved, &work_var, &work_lo, &work_hi, has_cuberoot)?;
    build_expr_sol(
        input,
        val,
        vec![w],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn eliminate_aux_eqs(mut rem_eqs: Vec<Expr>, work_var: &SymbolId, obj_expr: &Expr) -> Option<Expr> {
    let mut cur_obj = obj_expr.clone();
    for _ in 0..8 {
        let Some((idx, sym, repl)) = (0..rem_eqs.len())
            .find_map(|i| solve_eq_for_aux(&rem_eqs[i], work_var).map(|(s, r)| (i, s, r)))
        else {
            break;
        };
        rem_eqs.remove(idx);
        cur_obj = sub_one(&cur_obj, &sym, &repl);
        rem_eqs = rem_eqs
            .into_iter()
            .map(|e| sub_one(&e, &sym, &repl))
            .collect();
    }
    (rem_eqs.is_empty() && cur_obj.free_symbols().iter().all(|s| s == work_var)).then_some(cur_obj)
}

fn optimize_rational_1d(
    kind: OptKind,
    resolved: &Expr,
    work_var: &SymbolId,
    work_lo: &Expr,
    work_hi: &Expr,
    has_cuberoot: bool,
) -> Option<(Expr, Expr)> {
    let form = extract_rational(resolved, work_var).ok()??;
    let crit = form
        .numer
        .derivative()
        .ok()?
        .checked_mul(&form.denom)
        .ok()?
        .checked_sub(
            &form
                .numer
                .checked_mul(&form.denom.derivative().ok()?)
                .ok()?,
        )
        .ok()?;
    let mut cands = vec![work_lo.clone(), work_hi.clone()];
    if !crit.is_zero() {
        let ext = real_roots(&crit).ok()?;
        if ext.unresolved_real {
            return None;
        }
        for (rt, _) in ext.roots {
            if exact_cmp(&rt, work_lo)? != Ordering::Less
                && exact_cmp(&rt, work_hi)? != Ordering::Greater
            {
                cands.push(rt);
            }
        }
    }
    let mut best: Option<(Expr, Expr)> = None;
    for c in cands {
        let val = clean(&sub_one(resolved, work_var, &c));
        let better = best.as_ref().is_none_or(|(bv, _)| {
            exact_cmp(&val, bv).is_some_and(|o| {
                (kind.is_min() && o == Ordering::Less) || (!kind.is_min() && o == Ordering::Greater)
            })
        });
        if better {
            let a_w = if has_cuberoot {
                clean(&Expr::pow(c, Expr::int(3)))
            } else {
                c
            };
            best = Some((val, a_w));
        }
    }
    best
}

fn has_cube_root_node(e: &Expr) -> bool {
    match e {
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2 && const_rat(&args[0]) == Some(Rat::from_i64(3)) =>
        {
            true
        }
        Expr::Pow(_, exp) => const_rat(exp).is_some_and(|r| r.denom().to_i64() == Some(3)),
        _ => e.any_child(has_cube_root_node),
    }
}

fn simplify_cuberoot_u(e: &Expr, u: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2 && const_rat(&args[0]) == Some(Rat::from_i64(3)) =>
        {
            let inner = simplify_cuberoot_u(&args[1], u);
            if let Ok(Some(p)) = UniPoly::from_expr(&inner, u)
                && p.degree().is_some_and(|d| d % 3 == 0 && d > 0)
                && p.coeffs()
                    .iter()
                    .take(p.degree().unwrap_or(0))
                    .all(Rat::is_zero)
                && p.leading_coeff() == Some(&Rat::one())
            {
                let d3 = i64::try_from(p.degree().unwrap_or(0) / 3).unwrap_or(1);
                return if d3 == 1 {
                    Expr::Symbol(u.clone())
                } else {
                    Expr::pow(Expr::Symbol(u.clone()), Expr::int(d3))
                };
            }
            Expr::root(args[0].clone(), inner)
        }
        Expr::Pow(b, ex) => {
            let sb = simplify_cuberoot_u(b, u);
            if let Some(r) = const_rat(ex)
                && r.denom().to_i64() == Some(3)
                && let Ok(Some(p)) = UniPoly::from_expr(&sb, u)
                && p.degree().is_some_and(|d| d % 3 == 0 && d > 0)
                && p.coeffs()
                    .iter()
                    .take(p.degree().unwrap_or(0))
                    .all(Rat::is_zero)
                && p.leading_coeff() == Some(&Rat::one())
            {
                let exp_i = (i64::try_from(p.degree().unwrap_or(0) / 3).unwrap_or(1))
                    .saturating_mul(r.numer().to_i64().unwrap_or(0));
                return Expr::pow(Expr::Symbol(u.clone()), Expr::int(exp_i));
            }
            Expr::pow(sb, simplify_cuberoot_u(ex, u))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| simplify_cuberoot_u(x, u)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| simplify_cuberoot_u(x, u)).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| simplify_cuberoot_u(x, u)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, simplify_cuberoot_u(l, u), simplify_cuberoot_u(r, u)),
        _ => e.clone(),
    }
}

fn solve_eq_for_aux(eq: &Expr, keep: &SymbolId) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && s != keep
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && s != keep
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    let res = diff_expr(l, r);
    for sym in res.free_symbols() {
        if &sym == keep {
            continue;
        }
        let f0 = sub_one(&res, &sym, &Expr::int(0));
        let f1 = sub_one(&res, &sym, &Expr::int(1));
        let slope = diff_expr(&f1, &f0);
        if f0.free_symbols().contains(&sym) || slope.free_symbols().contains(&sym) {
            continue;
        }
        let check2 = sub_one(&res, &sym, &Expr::int(2));
        let lin2 = Expr::add(vec![
            f0.clone(),
            Expr::mul(vec![Expr::int(2), slope.clone()]),
        ]);
        let diff_c = clean(&diff_expr(&check2, &lin2));
        if diff_c == Expr::int(0) {
            return Some((
                sym,
                clean(&Expr::mul(vec![
                    neg_expr(f0),
                    Expr::pow(slope, Expr::int(-1)),
                ])),
            ));
        }
    }
    None
}

pub(super) fn resolve_abs_on_interval(
    expr: &Expr,
    var: &SymbolId,
    lo: &Expr,
    hi: &Expr,
) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => {
            let inner = resolve_abs_on_interval(&xs[0], var, lo, hi)?;
            let form = extract_rational(&inner, var).ok()??;
            for poly in [&form.numer, &form.denom] {
                if !poly.is_zero() {
                    let ext = real_roots(poly).ok()?;
                    if ext.unresolved_real {
                        return None;
                    }
                    if ext.roots.iter().any(|(rt, _)| {
                        exact_cmp(rt, lo) == Some(Ordering::Greater)
                            && exact_cmp(rt, hi) == Some(Ordering::Less)
                    }) {
                        return None;
                    }
                }
            }
            let mid = Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::add(vec![lo.clone(), hi.clone()]),
            ]);
            let val = sub_one(&inner, var, &mid);
            match exact_cmp(&val, &Expr::int(0))? {
                Ordering::Greater => Some(inner),
                Ordering::Less => Some(neg_expr(inner)),
                Ordering::Equal => None,
            }
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| resolve_abs_on_interval(x, var, lo, hi))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| resolve_abs_on_interval(x, var, lo, hi))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            resolve_abs_on_interval(b, var, lo, hi)?,
            resolve_abs_on_interval(e, var, lo, hi)?,
        )),
        _ => Some(expr.clone()),
    }
}

pub(super) fn extract_rat_box(bounds: &[Expr], var: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut lo, mut hi): (Option<Rat>, Option<Rat>) = (None, None);
    for rel in bounds {
        let Expr::Rel(op, l, r) = rel else {
            return None;
        };
        let (eff, c) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), c) if s == var => (*op, const_rat(c)?),
            (c, Expr::Symbol(s)) if s == var => (flip_rel(*op), const_rat(c)?),
            _ => continue,
        };
        match eff {
            RelOp::Ge => lo = Some(lo.map_or(c.clone(), |p| p.max(c))),
            RelOp::Le => hi = Some(hi.map_or(c.clone(), |p| p.min(c))),
            _ => return None,
        }
    }
    let (a, b) = (lo?, hi?);
    (a < b).then_some((a, b))
}
