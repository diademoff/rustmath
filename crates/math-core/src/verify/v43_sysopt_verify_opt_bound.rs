//! Independent TCB verifier for O3 (AM-GM power) and O4 (2D `abs` LP dual) optimization.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::common::{v_cmp, v_const_rat, v_func_args, v_poly_c1, v_poly_const};
use super::opt_v::VOptKind;

pub(super) fn check_amgm_pow_opt(problem: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    if !kind.is_min() || kind.is_arg() || args.len() != 2 || step_args.len() != 1 {
        return false;
    }
    let Some(var) = parse_pos_spec_v(&args[0]) else {
        return false;
    };
    let (is_sqrt, inner) = match &args[1] {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (true, &a[0]),
        other => (false, other),
    };
    let Some((a, p, b, q)) = extract_pow_sum_v(inner, &var) else {
        return false;
    };
    let Some(n) = p.checked_add(q).filter(|&v| v <= 12) else {
        return false;
    };
    if v_cmp(claimed, &Expr::int(0)) != Some(Ordering::Greater) {
        return false;
    }
    let pow_deg = if is_sqrt { 2 * n } else { n };
    let (Some(lhs_pow), Some(expected)) = (
        exact_rad_pow_rat(claimed, pow_deg),
        expected_amgm_pow_rat(&a, p, &b, q, n, is_sqrt),
    ) else {
        return false;
    };
    lhs_pow == expected
}

fn expected_amgm_pow_rat(a: &Rat, p: i64, b: &Rat, q: i64, n: i64, is_sqrt: bool) -> Option<Rat> {
    let (p_r, q_r, n_r) = (Rat::from_i64(p), Rat::from_i64(q), Rat::from_i64(n));
    let ratio = b
        .checked_mul(&q_r)
        .ok()?
        .checked_div(&a.checked_mul(&p_r).ok()?)
        .ok()?;
    let lead = a.checked_mul(&n_r).ok()?.checked_div(&q_r).ok()?;
    let inner_n = lead
        .checked_pow(i32::try_from(n).ok()?)
        .ok()?
        .checked_mul(&ratio.checked_pow(i32::try_from(p).ok()?).ok()?)
        .ok()?;
    if is_sqrt {
        inner_n.checked_mul(&inner_n).ok()
    } else {
        Some(inner_n)
    }
}

fn exact_rad_pow_rat(e: &Expr, exp: i64) -> Option<Rat> {
    if let Some(r) = v_const_rat(e) {
        return r.checked_pow(i32::try_from(exp).ok()?).ok();
    }
    match e {
        Expr::Mul(xs) => xs.iter().try_fold(Rat::one(), |acc, x| {
            acc.checked_mul(&exact_rad_pow_rat(x, exp)?).ok()
        }),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && exp % 2 == 0 => {
            exact_rad_pow_rat(&a[0], exp / 2)
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let deg = v_const_rat(&a[0])?.numer().to_i64()?;
            if deg <= 0 || exp % deg != 0 {
                return None;
            }
            exact_rad_pow_rat(&a[1], exp / deg)
        }
        Expr::Pow(b, ex) => {
            let r = v_const_rat(ex)?;
            let total = r.checked_mul(&Rat::from_i64(exp)).ok()?;
            total
                .is_integer()
                .then(|| exact_rad_pow_rat(b, total.numer().to_i64()?))
                .flatten()
        }
        _ => None,
    }
}

fn parse_pos_spec_v(spec: &Expr) -> Option<SymbolId> {
    match spec {
        Expr::Rel(RelOp::Gt, l, r) if v_const_rat(r) == Some(Rat::zero()) => match l.as_ref() {
            Expr::Symbol(v) => Some(v.clone()),
            _ => None,
        },
        Expr::Rel(RelOp::Lt, l, r) if v_const_rat(l) == Some(Rat::zero()) => match r.as_ref() {
            Expr::Symbol(v) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn extract_pow_sum_v(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64, Rat, i64)> {
    let Expr::Add(terms) = expr else {
        return None;
    };
    let [t1, t2] = terms.as_slice() else {
        return None;
    };
    let (c1, e1) = mono_pos_v(t1, var)?;
    let (c2, e2) = mono_pos_v(t2, var)?;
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

fn mono_pos_v(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => Some((v_const_rat(expr)?, 0)),
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Mul(xs) => {
            let (mut c, mut e) = (Rat::one(), 0i64);
            for x in xs {
                let (cx, ex) = mono_pos_v(x, var)?;
                c = c.checked_mul(&cx).ok()?;
                e = e.checked_add(ex)?;
            }
            Some((c, e))
        }
        Expr::Pow(b, ex) => {
            let k = v_const_rat(ex)?;
            if !k.is_integer() {
                return None;
            }
            let ki = k.numer().to_i64()?;
            if ki.unsigned_abs() > 8 {
                return None;
            }
            if let Expr::Func(FuncKind::Sqrt, a) = b.as_ref()
                && a.len() == 1
                && ki % 2 == 0
            {
                let (cb, eb) = mono_pos_v(&a[0], var)?;
                return Some((
                    cb.checked_pow(i32::try_from(ki / 2).ok()?).ok()?,
                    eb.checked_mul(ki / 2)?,
                ));
            }
            let (cb, eb) = mono_pos_v(b, var)?;
            Some((
                cb.checked_pow(i32::try_from(ki).ok()?).ok()?,
                eb.checked_mul(ki)?,
            ))
        }
        _ => None,
    }
}

pub(super) fn check_abs_2d_opt(problem: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    if !kind.is_min() || args.len() != 2 {
        return false;
    }
    let Some((vx, vy)) = parse_r2_vars_v(&args[0]) else {
        return false;
    };
    let Some((c0, lines)) = extract_abs_lines_v(&args[1], &vx, &vy) else {
        return false;
    };
    let (v_expr, rest) = if kind.is_arg() {
        let Some(first) = step_args.first() else {
            return false;
        };
        (first, &step_args[1..])
    } else {
        (claimed, step_args)
    };
    if rest.len() != 2 + lines.len() {
        return false;
    }
    let (Some(v_star), Some(px), Some(py)) = (
        v_const_rat(v_expr),
        v_const_rat(&rest[0]),
        v_const_rat(&rest[1]),
    ) else {
        return false;
    };
    if !verify_abs_2d_dual(&c0, &lines, &px, &py, &v_star, &rest[2..]) {
        return false;
    }
    if kind.is_arg() {
        matches!(
            v_func_args(claimed, "tuple_expr", 2),
            Some([cx, cy]) if v_const_rat(cx) == Some(px) && v_const_rat(cy) == Some(py)
        )
    } else {
        true
    }
}

fn verify_abs_2d_dual(
    c0: &Rat,
    lines: &[(Rat, Rat, Rat, Rat)],
    px: &Rat,
    py: &Rat,
    v_star: &Rat,
    lam_exprs: &[Expr],
) -> bool {
    let mut sum_obj = c0.clone();
    let (mut sx, mut sy, mut sd) = (Rat::zero(), Rat::zero(), c0.clone());
    for (k, (w, a, b, d)) in lines.iter().enumerate() {
        let Some(lam) = v_const_rat(&lam_exprs[k]) else {
            return false;
        };
        if lam.abs() > *w {
            return false;
        }
        let Ok(lv) = a
            .checked_mul(px)
            .and_then(|p| b.checked_mul(py).and_then(|q| p.checked_add(&q)))
            .and_then(|s| s.checked_add(d))
        else {
            return false;
        };
        let Ok(ns) = w
            .checked_mul(&lv.abs())
            .and_then(|t| sum_obj.checked_add(&t))
        else {
            return false;
        };
        sum_obj = ns;
        let (Ok(ax), Ok(by), Ok(dd)) = (
            lam.checked_mul(a).and_then(|t| sx.checked_add(&t)),
            lam.checked_mul(b).and_then(|t| sy.checked_add(&t)),
            lam.checked_mul(d).and_then(|t| sd.checked_add(&t)),
        ) else {
            return false;
        };
        (sx, sy, sd) = (ax, by, dd);
    }
    sx.is_zero() && sy.is_zero() && sd == *v_star && sum_obj == *v_star
}

fn parse_r2_vars_v(dom: &Expr) -> Option<(SymbolId, SymbolId)> {
    if let Expr::System(items) = dom
        && items.len() == 2
    {
        let mut vs = Vec::new();
        for it in items {
            let [Expr::Symbol(v), s] = v_func_args(it, "set_in", 2)? else {
                return None;
            };
            v_func_args(s, "set_R", 1)?;
            vs.push(v.clone());
        }
        return (vs[0] != vs[1]).then(|| (vs[0].clone(), vs[1].clone()));
    }
    if let Some([Expr::Symbol(x), Expr::Symbol(y)]) = v_func_args(dom, "tuple_expr", 2) {
        return (x != y).then(|| (x.clone(), y.clone()));
    }
    None
}

type VAbsLineSpec = (Rat, Rat, Rat, Rat);
type VAbsLinesParsed = (Rat, Vec<VAbsLineSpec>);

fn extract_abs_lines_v(expr: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<VAbsLinesParsed> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut c0, mut out) = (Rat::zero(), Vec::new());
    for t in terms {
        if let Some(r) = v_const_rat(t) {
            c0 = c0.checked_add(&r).ok()?;
            continue;
        }
        let (w, inner) = match t {
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), &a[0]),
            Expr::Mul(xs) => {
                let (mut w, mut inn) = (Rat::one(), None);
                for x in xs {
                    if let Expr::Func(FuncKind::Abs, a) = x
                        && a.len() == 1
                        && inn.is_none()
                    {
                        inn = Some(&a[0]);
                    } else {
                        w = w.checked_mul(&v_const_rat(x)?).ok()?;
                    }
                }
                if !w.is_positive() {
                    return None;
                }
                (w, inn?)
            }
            _ => return None,
        };
        let mp = MultiPoly::from_expr(inner).ok()??;
        if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 1)
            || inner.free_symbols().iter().any(|s| s != vx && s != vy)
        {
            return None;
        }
        out.push((
            w,
            v_poly_c1(&mp, vx, 1),
            v_poly_c1(&mp, vy, 1),
            v_poly_const(&mp),
        ));
    }
    Some((c0, out))
}
