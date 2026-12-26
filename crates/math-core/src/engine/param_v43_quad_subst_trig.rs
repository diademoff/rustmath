//! Trigonometric substitutions (`sin(x)`, `cos(x)`, `sin(x)*cos(x)`) for 1D
//! parametric queries over exact bounded range intervals.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};

use super::ir::VarDom;
use super::subst::{SubstResult, const_i64, is_all_reals_dom, map_children};

/// Attempts trigonometric substitutions (`sin(x)`, `cos(x)`, `sin(x)*cos(x)`).
pub(super) fn try_trig_subst(
    expr: &Expr,
    x: &SymbolId,
    x_dom: &VarDom,
    t_sym: &SymbolId,
) -> Option<SubstResult> {
    if !is_all_reals_dom(x_dom) {
        return None;
    }
    for (primary, other) in [
        (FuncKind::Sin, FuncKind::Cos),
        (FuncKind::Cos, FuncKind::Sin),
    ] {
        let mut hit = false;
        let out = replace_trig_poly(expr, x, primary, other, t_sym, &mut hit);
        if hit && !out.free_symbols().contains(x) {
            return Some(SubstResult {
                expr: out,
                range: VarDom::const_iv(Some((Rat::from_i64(-1), true)), Some((Rat::one(), true))),
                bijective: false,
            });
        }
    }
    let mut hit = false;
    let out = replace_sincos_prod(expr, x, t_sym, &mut hit);
    if hit && !out.free_symbols().contains(x) {
        let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
        return Some(SubstResult {
            expr: out,
            range: VarDom::const_iv(Some((half.neg_val(), true)), Some((half, true))),
            bijective: false,
        });
    }
    None
}

fn replace_trig_poly(
    expr: &Expr,
    x: &SymbolId,
    primary: FuncKind,
    other: FuncKind,
    t_sym: &SymbolId,
    hit: &mut bool,
) -> Expr {
    if matches!(expr, Expr::Func(k, args) if *k == primary && args.len() == 1 && args[0] == Expr::Symbol(x.clone()))
    {
        *hit = true;
        return Expr::Symbol(t_sym.clone());
    }
    if let Expr::Pow(b, e) = expr
        && matches!(b.as_ref(), Expr::Func(k, args) if *k == other && args.len() == 1 && args[0] == Expr::Symbol(x.clone()))
        && let Some(k) = const_i64(e)
        && k > 0
        && k % 2 == 0
    {
        *hit = true;
        let one_minus_t2 = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2)),
            ]),
        ]);
        return if k == 2 {
            one_minus_t2
        } else {
            Expr::pow(one_minus_t2, Expr::int(k / 2))
        };
    }
    map_children(expr, |c| {
        replace_trig_poly(c, x, primary, other, t_sym, hit)
    })
}

fn replace_sincos_prod(expr: &Expr, x: &SymbolId, t_sym: &SymbolId, hit: &mut bool) -> Expr {
    if let Expr::Add(items) = expr
        && let Some(rw) = rewrite_sincos_even_sum(items, x, t_sym, hit)
    {
        return rw;
    }
    if let Expr::Mul(items) = expr {
        let (mut has_s, mut has_c, mut rest) = (false, false, Vec::new());
        for it in items {
            if is_trig_pow(it, FuncKind::Sin, x, 1) && !has_s {
                has_s = true;
            } else if is_trig_pow(it, FuncKind::Cos, x, 1) && !has_c {
                has_c = true;
            } else {
                rest.push(replace_sincos_prod(it, x, t_sym, hit));
            }
        }
        if has_s && has_c {
            *hit = true;
            rest.push(Expr::Symbol(t_sym.clone()));
            return if rest.len() == 1 {
                rest.remove(0)
            } else {
                Expr::mul(rest)
            };
        }
    }
    map_children(expr, |c| replace_sincos_prod(c, x, t_sym, hit))
}

fn rewrite_sincos_even_sum(
    items: &[Expr],
    x: &SymbolId,
    t_sym: &SymbolId,
    hit: &mut bool,
) -> Option<Expr> {
    let (mut s6, mut c6, mut s4, mut c4) = (false, false, false, false);
    let mut rest = Vec::new();
    for it in items {
        if is_trig_pow(it, FuncKind::Sin, x, 6) {
            s6 = true;
        } else if is_trig_pow(it, FuncKind::Cos, x, 6) {
            c6 = true;
        } else if is_trig_pow(it, FuncKind::Sin, x, 4) {
            s4 = true;
        } else if is_trig_pow(it, FuncKind::Cos, x, 4) {
            c4 = true;
        } else {
            rest.push(replace_sincos_prod(it, x, t_sym, hit));
        }
    }
    let scale = if s6 && c6 {
        -3
    } else if s4 && c4 {
        -2
    } else {
        return None;
    };
    *hit = true;
    rest.push(Expr::int(1));
    rest.push(Expr::mul(vec![
        Expr::int(scale),
        Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2)),
    ]));
    Some(Expr::add(rest))
}

fn is_trig_pow(expr: &Expr, kind: FuncKind, x: &SymbolId, p: i64) -> bool {
    if p == 1 {
        return matches!(expr, Expr::Func(k, args) if *k == kind && args.len() == 1 && args[0] == Expr::Symbol(x.clone()));
    }
    matches!(expr, Expr::Pow(b, e) if const_i64(e) == Some(p) && is_trig_pow(b, kind, x, 1))
}
