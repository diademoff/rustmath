//! Exponential atom discovery and rewriting helpers for `param_v43_trans`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::exp_split::ExpAtom;
use super::roots::certified_poly_roots;
use super::util::{as_exact_rat, exact_rat_log, mp_to_uni, rat_to_expr};

/// Finds a common constant exponential atom `b^(slope*x + shift)` in `expr`.
pub(super) fn find_const_exp_atom(expr: &Expr, var: &SymbolId) -> Option<ExpAtom> {
    let mut found = Vec::new();
    collect_exp_pows(expr, var, &mut found);
    let first = found.first()?;
    if matches!(first.0, Expr::Const(MathConst::E)) {
        return Some(ExpAtom {
            base_expr: Expr::constant(MathConst::E),
            base_gt_one: true,
            slope: first.1.clone(),
            shift: first.2.clone(),
        });
    }
    let mut min_base = as_exact_rat(&first.0)?;
    for (be, _, _) in &found {
        let br = as_exact_rat(be)?;
        let root_b = br.checked_exact_sqrt().ok().flatten().unwrap_or(br);
        if root_b < min_base && root_b > Rat::one() {
            min_base = root_b;
        } else if min_base > Rat::one() {
            min_base = min_base
                .checked_exact_sqrt()
                .ok()
                .flatten()
                .unwrap_or(min_base);
        }
    }
    Some(ExpAtom {
        base_expr: rat_to_expr(&min_base),
        base_gt_one: min_base > Rat::one(),
        slope: Rat::one(),
        shift: Rat::zero(),
    })
}

fn collect_exp_pows(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Rat, Rat)>) {
    if let Expr::Pow(b, e) = expr
        && e.free_symbols().contains(var)
        && let Ok(Some(u)) = UniPoly::from_expr(e, var)
        && u.degree() == Some(1)
    {
        let valid_base = matches!(b.as_ref(), Expr::Const(MathConst::E))
            || as_exact_rat(b).is_some_and(|r| r.is_positive() && !r.is_one());
        if valid_base {
            out.push((b.as_ref().clone(), u.coeff(1), u.coeff(0)));
            return;
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_exp_pows(x, var, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_exp_pows(a, var, out);
            collect_exp_pows(b, var, out);
        }
        _ => {}
    }
}

/// Replaces every exponential power compatible with `atom` by `c * t^k`.
pub(super) fn replace_exp_with_t(
    expr: &Expr,
    var: &SymbolId,
    atom: &ExpAtom,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && e.free_symbols().contains(var)
    {
        let u = UniPoly::from_expr(e, var).ok()??;
        if u.degree() != Some(1) {
            return None;
        }
        let mult_base = base_log_mult(b, &atom.base_expr)?;
        let ratio = u
            .coeff(1)
            .checked_div(&atom.slope)
            .ok()?
            .checked_mul(&mult_base)
            .ok()?;
        let k = ratio.is_integer().then(|| ratio.numer().to_i64())??;
        if k.unsigned_abs() > 4 {
            return None;
        }
        let rem_shift = u
            .coeff(0)
            .checked_sub(
                &atom
                    .shift
                    .checked_mul(&ratio.checked_div(&mult_base).ok()?)
                    .ok()?,
            )
            .ok()?;
        let t_pow = if k == 1 {
            Expr::Symbol(t_sym.clone())
        } else {
            Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(k))
        };
        if rem_shift.is_zero() {
            return Some(t_pow);
        }
        let scale = eval_const_pow(b, &rem_shift)?;
        return Some(Expr::mul(vec![scale, t_pow]));
    }
    map_expr_opt(expr, |c| replace_exp_with_t(c, var, atom, t_sym))
}

fn base_log_mult(b: &Expr, atom_base: &Expr) -> Option<Rat> {
    if b == atom_base {
        return Some(Rat::one());
    }
    exact_rat_log(&as_exact_rat(b)?, &as_exact_rat(atom_base)?)
}

fn eval_const_pow(base: &Expr, exp: &Rat) -> Option<Expr> {
    let br = as_exact_rat(base)?;
    let k = exp.is_integer().then(|| exp.numer().to_i64())??;
    let k32 = i32::try_from(k).ok()?;
    Some(rat_to_expr(&br.checked_pow(k32).ok()?))
}

/// Finds the smallest common base `b > 1` in `b^{|x|}` expressions.
pub(super) fn find_abs_exp_base(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let mut bases = Vec::new();
    collect_abs_bases(expr, var, &mut bases);
    let mut best = bases.first()?.clone();
    for b in bases {
        let rt = b.checked_exact_sqrt().ok().flatten().unwrap_or(b);
        if rt < best {
            best = rt;
        }
    }
    (best > Rat::one()).then_some(best)
}

fn collect_abs_bases(expr: &Expr, var: &SymbolId, out: &mut Vec<Rat>) {
    if let Expr::Pow(b, e) = expr
        && matches!(
            e.as_ref(),
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone())
        )
        && let Some(r) = as_exact_rat(b)
        && r > Rat::one()
    {
        out.push(r);
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_abs_bases(x, var, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_abs_bases(a, var, out);
            collect_abs_bases(b, var, out);
        }
        _ => {}
    }
}

/// Replaces `b^{|x|}` powers by `t^k`.
pub(super) fn replace_abs_exp(
    expr: &Expr,
    var: &SymbolId,
    base: &Rat,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && matches!(
            e.as_ref(),
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone())
        )
    {
        let k_rat = exact_rat_log(&as_exact_rat(b)?, base)?;
        let k = k_rat.is_integer().then(|| k_rat.numer().to_i64())??;
        return Some(if k == 1 {
            Expr::Symbol(t_sym.clone())
        } else {
            Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(k))
        });
    }
    map_expr_opt(expr, |c| replace_abs_exp(c, var, base, t_sym))
}

/// Extracts positive rational poles in `t` from a constant-coefficient denominator.
pub(super) fn extract_const_t_poles(den_mp: &MultiPoly, t_sym: &SymbolId) -> Option<Vec<Rat>> {
    if den_mp.degree_in(t_sym) == 0 {
        return den_mp.as_constant().is_some().then(Vec::new);
    }
    let u = mp_to_uni(den_mp, t_sym)?;
    let mut out = Vec::new();
    for r in certified_poly_roots(&u)? {
        if !r.b().is_zero() {
            return None;
        }
        if r.a().is_positive() {
            out.push(r.a().clone());
        }
    }
    Some(out)
}

fn map_expr_opt(expr: &Expr, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(f(a)?, f(b)?)),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Rel(op, a, b) => Some(Expr::rel(*op, f(a)?, f(b)?)),
        _ => Some(expr.clone()),
    }
}
