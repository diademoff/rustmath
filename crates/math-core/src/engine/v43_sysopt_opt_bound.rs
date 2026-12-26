//! Bound-based optimization solvers: weighted AM-GM power (O3) and 2D `abs` LP dual (O4).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::build_expr_sol;
use super::common::{clean, const_rat, func_args, poly_coeff_1, poly_const, rat_expr, sqrt_expr};
use super::opt::OptKind;

/// O3: Weighted AM-GM `opt_min(x > 0, [sqrt(] a*x^p + b*x^(-q) [)])`.
pub(super) fn try_solve_amgm_pow_opt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    if !kind.is_min() || kind.is_arg() {
        return None;
    }
    let [spec, obj] = args.as_slice() else {
        return None;
    };
    let var = parse_pos_spec(spec)?;
    let (is_sqrt, inner) = match obj {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (true, &a[0]),
        other => (false, other),
    };
    let (a, p, b, q) = extract_pos_neg_power_sum(inner, &var)?;
    let n = p.checked_add(q)?;
    if n > 12 {
        return None;
    }
    let (p_r, q_r, n_r) = (Rat::from_i64(p), Rat::from_i64(q), Rat::from_i64(n));
    let ratio = b
        .checked_mul(&q_r)
        .ok()?
        .checked_div(&a.checked_mul(&p_r).ok()?)
        .ok()?;
    let lead = a.checked_mul(&n_r).ok()?.checked_div(&q_r).ok()?;
    let val = amgm_min_value(&lead, &ratio, p, n, is_sqrt)?;
    let witness = clean(&Expr::root(Expr::int(n), rat_expr(&ratio)));
    build_expr_sol(
        input,
        val,
        vec![witness],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn amgm_min_value(lead: &Rat, ratio: &Rat, p: i64, n: i64, is_sqrt: bool) -> Option<Expr> {
    if !is_sqrt {
        let r_p = ratio.checked_pow(i32::try_from(p).ok()?).ok()?;
        return Some(clean(&Expr::mul(vec![
            rat_expr(lead),
            Expr::root(Expr::int(n), rat_expr(&r_p)),
        ])));
    }
    if p % 2 == 0 {
        let pow_r = ratio.checked_pow(i32::try_from(p / 2).ok()?).ok()?;
        return Some(clean(&Expr::mul(vec![
            sqrt_expr(rat_expr(lead)),
            Expr::root(Expr::int(n), rat_expr(&pow_r)),
        ])));
    }
    let lead_sq = lead.checked_mul(lead).ok()?;
    let r_p = ratio.checked_pow(i32::try_from(p).ok()?).ok()?;
    let total = lead_sq
        .checked_pow(i32::try_from(n).ok()?)
        .ok()?
        .checked_mul(&r_p)
        .ok()?;
    Some(clean(&Expr::root(Expr::int(2 * n), rat_expr(&total))))
}

fn parse_pos_spec(spec: &Expr) -> Option<SymbolId> {
    match spec {
        Expr::Rel(RelOp::Gt, l, r) if const_rat(r) == Some(Rat::zero()) => match l.as_ref() {
            Expr::Symbol(v) => Some(v.clone()),
            _ => None,
        },
        Expr::Rel(RelOp::Lt, l, r) if const_rat(l) == Some(Rat::zero()) => match r.as_ref() {
            Expr::Symbol(v) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn extract_pos_neg_power_sum(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64, Rat, i64)> {
    let Expr::Add(terms) = expr else {
        return None;
    };
    let [t1, t2] = terms.as_slice() else {
        return None;
    };
    let (c1, e1) = monomial_pos_var(t1, var)?;
    let (c2, e2) = monomial_pos_var(t2, var)?;
    if !c1.is_positive() || !c2.is_positive() {
        return None;
    }
    if e1 > 0 && e2 < 0 {
        Some((c1, e1, c2, -e2))
    } else if e2 > 0 && e1 < 0 {
        Some((c2, e2, c1, -e1))
    } else {
        None
    }
}

fn monomial_pos_var(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => Some((const_rat(expr)?, 0)),
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Mul(xs) => {
            let (mut c, mut e) = (Rat::one(), 0i64);
            for x in xs {
                let (cx, ex) = monomial_pos_var(x, var)?;
                c = c.checked_mul(&cx).ok()?;
                e = e.checked_add(ex)?;
            }
            Some((c, e))
        }
        Expr::Pow(b, ex) => {
            let k = const_rat(ex)?;
            if !k.is_integer() {
                return None;
            }
            let ki = k.numer().to_i64()?;
            if ki.unsigned_abs() > 8 {
                return None;
            }
            if let Expr::Func(FuncKind::Sqrt, args) = b.as_ref()
                && args.len() == 1
                && ki % 2 == 0
            {
                let (cb, eb) = monomial_pos_var(&args[0], var)?;
                let half = i32::try_from(ki / 2).ok()?;
                return Some((cb.checked_pow(half).ok()?, eb.checked_mul(ki / 2)?));
            }
            let (cb, eb) = monomial_pos_var(b, var)?;
            Some((
                cb.checked_pow(i32::try_from(ki).ok()?).ok()?,
                eb.checked_mul(ki)?,
            ))
        }
        _ => None,
    }
}

/// O4: 2D piecewise-linear `abs` global minimization with LP dual certificate.
pub(super) fn try_solve_abs_2d_opt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    if !kind.is_min() {
        return None;
    }
    let [dom, obj] = args.as_slice() else {
        return None;
    };
    let (vx, vy) = parse_r2_vars(dom)?;
    let (c0, lines) = extract_abs_lines_2d(obj, &vx, &vy)?;
    if lines.len() < 2 || lines.len() > 8 {
        return None;
    }
    let (v_star, x_star, y_star) = best_abs_vertex_2d(&c0, &lines)?;
    let lambdas = find_lp_dual_2d(&c0, &lines, &x_star, &y_star, &v_star)?;
    let mut step_args = vec![rat_expr(&x_star), rat_expr(&y_star)];
    step_args.extend(lambdas.iter().map(rat_expr));
    let (claimed, w_args) = if kind.is_arg() {
        let tup = Expr::func_call(
            SymbolId::new("tuple_expr"),
            0,
            vec![rat_expr(&x_star), rat_expr(&y_star)],
        );
        let mut a = vec![rat_expr(&v_star)];
        a.extend(step_args);
        (tup, a)
    } else {
        (rat_expr(&v_star), step_args)
    };
    build_expr_sol(
        input,
        claimed,
        w_args,
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn best_abs_vertex_2d(c0: &Rat, lines: &[AbsLine]) -> Option<(Rat, Rat, Rat)> {
    let mut best: Option<(Rat, Rat, Rat)> = None;
    for i in 0..lines.len() {
        for j in (i + 1)..lines.len() {
            let Some((px, py)) = intersect_2d(&lines[i], &lines[j]) else {
                continue;
            };
            let val = eval_abs_2d(c0, lines, &px, &py)?;
            if best.as_ref().is_none_or(|b| val < b.0) {
                best = Some((val, px, py));
            }
        }
    }
    best
}

fn parse_r2_vars(dom: &Expr) -> Option<(SymbolId, SymbolId)> {
    if let Expr::System(items) = dom
        && items.len() == 2
    {
        let mut vs = Vec::new();
        for it in items {
            let [Expr::Symbol(v), set_e] = func_args(it, "set_in", 2)? else {
                return None;
            };
            func_args(set_e, "set_R", 1)?;
            vs.push(v.clone());
        }
        return (vs[0] != vs[1]).then(|| (vs[0].clone(), vs[1].clone()));
    }
    if let Some([Expr::Symbol(x), Expr::Symbol(y)]) = func_args(dom, "tuple_expr", 2) {
        return (x != y).then(|| (x.clone(), y.clone()));
    }
    None
}

type AbsLine = (Rat, Rat, Rat, Rat);

fn extract_abs_lines_2d(expr: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, Vec<AbsLine>)> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut c0 = Rat::zero();
    let mut lines = Vec::new();
    for t in terms {
        if let Some(r) = const_rat(t) {
            c0 = c0.checked_add(&r).ok()?;
            continue;
        }
        let (w, inner) = peel_pos_abs(t)?;
        let mp = MultiPoly::from_expr(inner).ok()??;
        if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            return None;
        }
        let syms = inner.free_symbols();
        if syms.iter().any(|s| s != vx && s != vy) {
            return None;
        }
        let a = poly_coeff_1(&mp, vx, 1);
        let b = poly_coeff_1(&mp, vy, 1);
        let d = poly_const(&mp);
        lines.push((w, a, b, d));
    }
    Some((c0, lines))
}

fn peel_pos_abs(t: &Expr) -> Option<(Rat, &Expr)> {
    match t {
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => Some((Rat::one(), &xs[0])),
        Expr::Mul(xs) => {
            let (mut w, mut inner) = (Rat::one(), None);
            for x in xs {
                if let Expr::Func(FuncKind::Abs, a) = x
                    && a.len() == 1
                    && inner.is_none()
                {
                    inner = Some(&a[0]);
                } else {
                    w = w.checked_mul(&const_rat(x)?).ok()?;
                }
            }
            if w.is_positive() {
                Some((w, inner?))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn intersect_2d(l1: &AbsLine, l2: &AbsLine) -> Option<(Rat, Rat)> {
    let det =
        l1.1.checked_mul(&l2.2)
            .ok()?
            .checked_sub(&l1.2.checked_mul(&l2.1).ok()?)
            .ok()?;
    if det.is_zero() {
        return None;
    }
    let rhs1 = l1.3.neg_val();
    let rhs2 = l2.3.neg_val();
    let x = rhs1
        .checked_mul(&l2.2)
        .ok()?
        .checked_sub(&l1.2.checked_mul(&rhs2).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let y =
        l1.1.checked_mul(&rhs2)
            .ok()?
            .checked_sub(&rhs1.checked_mul(&l2.1).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
    Some((x, y))
}

fn eval_abs_2d(c0: &Rat, lines: &[AbsLine], x: &Rat, y: &Rat) -> Option<Rat> {
    let mut sum = c0.clone();
    for (w, a, b, d) in lines {
        let v = a
            .checked_mul(x)
            .ok()?
            .checked_add(&b.checked_mul(y).ok()?)
            .ok()?
            .checked_add(d)
            .ok()?;
        sum = sum.checked_add(&w.checked_mul(&v.abs()).ok()?).ok()?;
    }
    Some(sum)
}

fn find_lp_dual_2d(
    c0: &Rat,
    lines: &[AbsLine],
    x: &Rat,
    y: &Rat,
    v_star: &Rat,
) -> Option<Vec<Rat>> {
    let mut active = Vec::new();
    let mut base = vec![Rat::zero(); lines.len()];
    for (i, (w, a, b, d)) in lines.iter().enumerate() {
        let v = a
            .checked_mul(x)
            .ok()?
            .checked_add(&b.checked_mul(y).ok()?)
            .ok()?
            .checked_add(d)
            .ok()?;
        if v.is_zero() {
            active.push(i);
        } else {
            base[i] = if v.is_positive() {
                w.clone()
            } else {
                w.neg_val()
            };
        }
    }
    for ai in 0..active.len() {
        for aj in (ai + 1)..active.len() {
            if let Some(lams) =
                try_dual_active_pair(c0, lines, &base, active[ai], active[aj], v_star)
            {
                return Some(lams);
            }
        }
    }
    None
}

fn try_dual_active_pair(
    c0: &Rat,
    lines: &[AbsLine],
    base: &[Rat],
    i: usize,
    j: usize,
    v_star: &Rat,
) -> Option<Vec<Rat>> {
    let mut lams = base.to_vec();
    let (mut sx, mut sy) = (Rat::zero(), Rat::zero());
    for (k, (_, a, b, _)) in lines.iter().enumerate() {
        if k != i && k != j {
            sx = sx.checked_add(&lams[k].checked_mul(a).ok()?).ok()?;
            sy = sy.checked_add(&lams[k].checked_mul(b).ok()?).ok()?;
        }
    }
    let det = lines[i]
        .1
        .checked_mul(&lines[j].2)
        .ok()?
        .checked_sub(&lines[i].2.checked_mul(&lines[j].1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let li = sx
        .neg_val()
        .checked_mul(&lines[j].2)
        .ok()?
        .checked_sub(&lines[j].1.checked_mul(&sy.neg_val()).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let lj = lines[i]
        .1
        .checked_mul(&sy.neg_val())
        .ok()?
        .checked_sub(&lines[i].2.checked_mul(&sx.neg_val()).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    if li.abs() > lines[i].0 || lj.abs() > lines[j].0 {
        return None;
    }
    lams[i] = li;
    lams[j] = lj;
    let mut dual_val = c0.clone();
    for (k, (_, _, _, d)) in lines.iter().enumerate() {
        dual_val = dual_val.checked_add(&lams[k].checked_mul(d).ok()?).ok()?;
    }
    (dual_val == *v_star).then_some(lams)
}
