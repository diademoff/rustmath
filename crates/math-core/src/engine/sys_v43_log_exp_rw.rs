//! Expression rewriters for separable 2-atom log/exponential substitution
//! (`sys_v43_log_exp`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::super::exp_subst_common::{const_base_primes, vec_ratio};
use super::eval::{expr_from_rat, pow_expr_exact, rat_from_expr, rat_log_exact};
use super::helpers::mul_or_one;
use super::log_exp::VarAtom;

/// Matches `log_b(var)`, `log_b(sqrt(var))`, or `log_b(var^k)` (odd `k` or `pos_var`).
pub(super) fn match_log_var_power(e: &Expr, var: &SymbolId, pos_var: bool) -> Option<(Rat, Rat)> {
    let (arg, base) = match e {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => (&xs[0], rat_from_expr(&xs[1])?),
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => (&xs[0], Rat::from_i64(10)),
        _ => return None,
    };
    if !base.is_positive() || base.is_one() {
        return None;
    }
    if *arg == Expr::Symbol(var.clone()) {
        return Some((base, Rat::one()));
    }
    if let Expr::Func(FuncKind::Sqrt, xs) = arg
        && xs.len() == 1
        && xs[0] == Expr::Symbol(var.clone())
    {
        return Some((base, Rat::new(Int::one(), Int::from_i64(2)).ok()?));
    }
    if let Expr::Pow(b, exp) = arg
        && **b == Expr::Symbol(var.clone())
        && let Some(er) = rat_from_expr(exp)
        && let Some(k) = er.is_integer().then(|| er.numer().to_i64()).flatten()
        && k != 0
        && (k % 2 != 0 || pos_var)
    {
        return Some((base, er));
    }
    None
}

/// Rewrites an equation or subexpression into algebraic `(u, v)` coordinates.
pub(super) fn rewrite_sep(
    e: &Expr,
    vars: &[SymbolId; 2],
    atoms: (&VarAtom, &VarAtom),
    uv: (&SymbolId, &SymbolId),
    pos_vars: [bool; 2],
) -> Option<Expr> {
    if let Expr::Pow(b, exp) = e
        && let Some(br) = rat_from_expr(b)
        && br.is_positive()
        && !br.is_one()
        && exp.free_symbols().iter().any(|s| vars.contains(s))
    {
        return rewrite_exp_pow(&br, exp, vars, atoms, uv);
    }
    if let Some(log_rw) = rewrite_log_atom_node(e, vars, atoms, uv, pos_vars) {
        return Some(log_rw);
    }
    match e {
        Expr::Symbol(s) if s == &vars[0] => {
            matches!(atoms.0, VarAtom::Plain).then(|| Expr::Symbol(uv.0.clone()))
        }
        Expr::Symbol(s) if s == &vars[1] => {
            matches!(atoms.1, VarAtom::Plain).then(|| Expr::Symbol(uv.1.clone()))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rewrite_sep(x, vars, atoms, uv, pos_vars))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rewrite_sep(x, vars, atoms, uv, pos_vars))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, exp) => Some(Expr::pow(
            rewrite_sep(b, vars, atoms, uv, pos_vars)?,
            rewrite_sep(exp, vars, atoms, uv, pos_vars)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_sep(l, vars, atoms, uv, pos_vars)?,
            rewrite_sep(r, vars, atoms, uv, pos_vars)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn rewrite_log_atom_node(
    e: &Expr,
    vars: &[SymbolId; 2],
    atoms: (&VarAtom, &VarAtom),
    uv: (&SymbolId, &SymbolId),
    pos_vars: [bool; 2],
) -> Option<Expr> {
    for (idx, (var, atom, sym)) in [(&vars[0], atoms.0, uv.0), (&vars[1], atoms.1, uv.1)]
        .into_iter()
        .enumerate()
    {
        if let VarAtom::Log { base } = atom
            && let Some((lb, power)) = match_log_var_power(e, var, pos_vars[idx])
            && let Some(ratio) = rat_log_exact(&lb, base)
        {
            let coeff = power.checked_div(&ratio).ok()?;
            return Some(if coeff.is_one() {
                Expr::Symbol(sym.clone())
            } else {
                Expr::mul(vec![expr_from_rat(&coeff), Expr::Symbol(sym.clone())])
            });
        }
    }
    None
}

fn rewrite_exp_pow(
    base: &Rat,
    exp: &Expr,
    vars: &[SymbolId; 2],
    atoms: (&VarAtom, &VarAtom),
    uv: (&SymbolId, &SymbolId),
) -> Option<Expr> {
    let (c_const, c_v) = affine_2var_coeffs(exp, vars)?;
    let mut factors = Vec::new();
    if !c_const.is_zero() {
        factors.push(pow_expr_exact(base, &c_const)?);
    }
    for (i, (atom, sym)) in [(atoms.0, uv.0), (atoms.1, uv.1)].into_iter().enumerate() {
        if c_v[i].is_zero() {
            continue;
        }
        let VarAtom::Exp { base: ab, scale } = atom else {
            return None;
        };
        let exp_on_u = c_v[i]
            .checked_mul(&rat_log_exact(base, ab)?)
            .ok()?
            .checked_div(scale)
            .ok()?;
        let ei = exp_on_u
            .is_integer()
            .then(|| exp_on_u.numer().to_i64())
            .flatten()?;
        if !(-6..=6).contains(&ei) {
            return None;
        }
        factors.push(if ei == 1 {
            Expr::Symbol(sym.clone())
        } else {
            Expr::pow(Expr::Symbol(sym.clone()), Expr::int(ei))
        });
    }
    Some(mul_or_one(factors))
}

fn affine_2var_coeffs(exp: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, [Rat; 2])> {
    let poly = MultiPoly::from_expr(exp).ok()??;
    let mut c_const = Rat::zero();
    let mut c_v = [Rat::zero(), Rat::zero()];
    for (mono, coeff) in poly.terms() {
        match mono.values().copied().sum::<u32>() {
            0 => c_const = c_const.checked_add(coeff).ok()?,
            1 if mono.get(&vars[0]) == Some(&1) => c_v[0] = c_v[0].checked_add(coeff).ok()?,
            1 if mono.get(&vars[1]) == Some(&1) => c_v[1] = c_v[1].checked_add(coeff).ok()?,
            _ => return None,
        }
    }
    Some((c_const, c_v))
}

/// Simplifies `b^(c + k*log_{b2}(A))` when `b = b2^r` for rational `r`.
pub(super) fn cancel_exp_log(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(b, e) => {
            let (nb, ne) = (cancel_exp_log(b), cancel_exp_log(e));
            try_cancel_pow_log(&nb, &ne).unwrap_or_else(|| Expr::pow(nb, ne))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(cancel_exp_log).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(cancel_exp_log).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(cancel_exp_log).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, cancel_exp_log(l), cancel_exp_log(r)),
        _ => expr.clone(),
    }
}

fn try_cancel_pow_log(base: &Expr, exp: &Expr) -> Option<Expr> {
    let bpv = const_base_primes(base)?;
    let terms = match exp {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut factors, mut changed) = (Vec::new(), false);
    for t in terms {
        if let Some((coeff, arg, lbase)) = extract_prod_log(t)
            && let Some(lpv) = const_base_primes(&lbase)
            && let Some(ratio) = vec_ratio(&bpv, &lpv)
        {
            changed = true;
            let p = if ratio.is_one() {
                coeff
            } else {
                Expr::mul(vec![expr_from_rat(&ratio), coeff])
            };
            factors.push(Expr::pow(arg, p));
        } else {
            factors.push(Expr::pow(base.clone(), t.clone()));
        }
    }
    changed.then(|| mul_or_one(factors))
}

fn extract_prod_log(term: &Expr) -> Option<(Expr, Expr, Expr)> {
    match term {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            Some((Expr::int(1), xs[0].clone(), xs[1].clone()))
        }
        Expr::Mul(xs) => {
            let (mut rest, mut found) = (Vec::new(), None);
            for x in xs {
                if found.is_none()
                    && let Expr::Func(FuncKind::Log, a) = x
                    && a.len() == 2
                {
                    found = Some((a[0].clone(), a[1].clone()));
                } else {
                    rest.push(x.clone());
                }
            }
            let (arg, base) = found?;
            Some((mul_or_one(rest), arg, base))
        }
        _ => None,
    }
}
