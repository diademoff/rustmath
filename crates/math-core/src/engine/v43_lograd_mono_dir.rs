//! Strict monotonicity classifier and constant-feature collectors for
//! `v43_lograd_mono`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::eval::as_rat;

use super::dom::eval_const_f64;
use super::poly::{diff_expr, extract_rat_poly, flatten_mul, int_from_expr};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mono {
    Const,
    Inc,
    Dec,
}

pub(super) fn mono_dir(e: &Expr, var: &SymbolId) -> Option<Mono> {
    if !e.free_symbols().contains(var) {
        return Some(Mono::Const);
    }
    match e {
        Expr::Symbol(s) if s == var => Some(Mono::Inc),
        Expr::Add(xs) => xs.iter().try_fold(Mono::Const, |acc, x| {
            let m = mono_dir(x, var)?;
            match (acc, m) {
                (Mono::Const, v) | (v, Mono::Const) => Some(v),
                (Mono::Inc, Mono::Inc) => Some(Mono::Inc),
                (Mono::Dec, Mono::Dec) => Some(Mono::Dec),
                _ => None,
            }
        }),
        Expr::Mul(xs) => mono_mul(xs, var),
        Expr::Pow(b, exp) => mono_pow(b, exp, var),
        Expr::Func(FuncKind::Sqrt | FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => {
            mono_dir(&a[0], var)
        }
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && int_from_expr(&a[0]).is_some_and(|n| n >= 2) =>
        {
            mono_dir(&a[1], var)
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && !a[1].free_symbols().contains(var) => {
            let bv = eval_const_f64(&a[1])?;
            if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
                return None;
            }
            let m = mono_dir(&a[0], var)?;
            Some(if bv > 1.0 { m } else { flip_mono(m) })
        }
        _ => None,
    }
}

fn mono_mul(xs: &[Expr], var: &SymbolId) -> Option<Mono> {
    let mut flat = Vec::new();
    for x in xs {
        flatten_mul(x, &mut flat);
    }
    let (mut coef, mut var_fs) = (1.0_f64, Vec::new());
    for f in flat {
        if !f.free_symbols().contains(var) {
            coef *= eval_const_f64(f)?;
        } else {
            var_fs.push(f);
        }
    }
    if coef.abs() <= 1e-12 {
        return Some(Mono::Const);
    }
    let inner = if var_fs.len() == 1 {
        mono_dir(var_fs[0], var)?
    } else if var_fs.len() == 2 {
        mono_odd_product(var_fs[0], var_fs[1], var)?
    } else {
        return None;
    };
    Some(if coef > 0.0 { inner } else { flip_mono(inner) })
}

fn mono_odd_product(f1: &Expr, f2: &Expr, var: &SymbolId) -> Option<Mono> {
    for (u, g) in [(f1, f2), (f2, f1)] {
        let m = mono_dir(u, var)?;
        if m != Mono::Const && is_even_pos_sqrt_of(g, u, var) {
            return Some(m);
        }
    }
    None
}

fn is_even_pos_sqrt_of(g: &Expr, u: &Expr, var: &SymbolId) -> bool {
    let Expr::Add(xs) = g else {
        return false;
    };
    let (mut c_sum, mut saw_rad) = (0.0_f64, false);
    for x in xs {
        if !x.free_symbols().contains(var) {
            let Some(v) = eval_const_f64(x) else {
                return false;
            };
            c_sum += v;
        } else if let Expr::Func(FuncKind::Sqrt, a) = x
            && a.len() == 1
            && !saw_rad
            && is_pos_quad_of_u(&a[0], u, var)
        {
            saw_rad = true;
        } else {
            return false;
        }
    }
    saw_rad && c_sum >= 0.0
}

/// Checks if `rad == k * u^2 + d` with rational `k > 0, d > 0`.
fn is_pos_quad_of_u(rad: &Expr, u: &Expr, var: &SymbolId) -> bool {
    let (Some((rn, rd)), Some((un, ud))) = (
        extract_rat_poly(rad, var),
        extract_rat_poly(&Expr::pow(u.clone(), Expr::int(2)), var),
    ) else {
        return false;
    };
    if rd.degree() != Some(0) || ud.degree() != Some(0) || rn.degree() != un.degree() {
        return false;
    }
    let (Some(rl), Some(ul)) = (rn.leading_coeff(), un.leading_coeff()) else {
        return false;
    };
    let Ok(scale) = rl
        .checked_mul(&ud.coeff(0))
        .and_then(|n| n.checked_div(&ul.checked_mul(&rd.coeff(0))?))
    else {
        return false;
    };
    if !scale.is_positive() {
        return false;
    }
    let scaled_u2 = Expr::mul(vec![
        super::super::poly_extract::rat_expr(&scale),
        Expr::pow(u.clone(), Expr::int(2)),
    ]);
    let Some((dn, dd)) = extract_rat_poly(&diff_expr(rad, &scaled_u2), var) else {
        return false;
    };
    dd.degree() == Some(0)
        && dn.degree().is_none_or(|deg| deg == 0)
        && dn
            .coeff(0)
            .checked_div(&dd.coeff(0))
            .is_ok_and(|d| d.is_positive())
}

fn mono_pow(b: &Expr, exp: &Expr, var: &SymbolId) -> Option<Mono> {
    if let Some(k) = int_from_expr(exp) {
        return (k > 0 && k % 2 != 0).then(|| mono_dir(b, var)).flatten();
    }
    if !b.free_symbols().contains(var) {
        let bv = eval_const_f64(b)?;
        if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
            return None;
        }
        let m = mono_dir(exp, var)?;
        return Some(if bv > 1.0 { m } else { flip_mono(m) });
    }
    None
}

fn flip_mono(m: Mono) -> Mono {
    match m {
        Mono::Const => Mono::Const,
        Mono::Inc => Mono::Dec,
        Mono::Dec => Mono::Inc,
    }
}

pub(super) fn collect_const_radicands(expr: &Expr, out: &mut BTreeSet<i64>) {
    if let Expr::Func(FuncKind::Sqrt, a) = expr
        && a.len() == 1
        && a[0].free_symbols().is_empty()
        && let Some(r) = as_rat(&a[0])
        && r.is_positive()
        && let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64())
        && n <= 200
        && d <= 200
    {
        let sf = square_free_part(n * d);
        if sf > 1 && sf <= 50 {
            out.insert(sf);
        }
    }
    let _ = expr.any_child(|c| {
        collect_const_radicands(c, out);
        false
    });
}

fn square_free_part(mut n: i64) -> i64 {
    let mut f = 2i64;
    while f * f <= n {
        while n % (f * f) == 0 {
            n /= f * f;
        }
        f += 1;
    }
    n
}

pub(super) fn collect_const_bases(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(b, e) if !b.free_symbols().is_empty() || e.free_symbols().is_empty() => {}
        Expr::Pow(b, _) if !out.contains(b) => out.push(b.as_ref().clone()),
        Expr::Func(FuncKind::Log, a)
            if a.len() == 2 && a[1].free_symbols().is_empty() && !out.contains(&a[1]) =>
        {
            out.push(a[1].clone());
        }
        _ => {}
    }
    let _ = expr.any_child(|c| {
        collect_const_bases(c, out);
        false
    });
}
