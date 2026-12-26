//! Substitution, function inlining, derivative expansion, trig/exponential
//! reductions, and linear algebra helpers for `param_v43_sys_deriv`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::num::{const_rat, rat_to_expr};
use super::parse::{func_call_args, is_protocol_op};

pub(super) fn substitute_expr(expr: &Expr, var: &SymbolId, repl: &Expr) -> Expr {
    subst_depth(expr, var, repl, 0)
}

fn subst_depth(expr: &Expr, var: &SymbolId, repl: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    let map = |xs: &[Expr]| xs.iter().map(|x| subst_depth(x, var, repl, next)).collect();
    match expr {
        Expr::Symbol(s) if s == var => repl.clone(),
        Expr::Add(xs) => Expr::add(map(xs)),
        Expr::Mul(xs) => Expr::mul(map(xs)),
        Expr::System(xs) => Expr::system(map(xs)),
        Expr::Func(k, xs) => Expr::func(*k, map(xs)),
        Expr::Pow(a, b) => Expr::pow(
            subst_depth(a, var, repl, next),
            subst_depth(b, var, repl, next),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            subst_depth(a, var, repl, next),
            subst_depth(b, var, repl, next),
        ),
        Expr::Deriv {
            body,
            var: dv,
            order,
        } if dv.as_ref() != Some(var) => {
            Expr::deriv(subst_depth(body, var, repl, next), dv.clone(), *order)
        }
        Expr::FuncCall { name, order, args } => Expr::func_call(name.clone(), *order, map(args)),
        _ => expr.clone(),
    }
}

pub(super) fn extract_fn_def(expr: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    if let Some((f, Expr::Symbol(x))) = extract_fn_app(l)
        && !r.free_symbols().contains(&f)
    {
        return Some((f, x, r.as_ref().clone()));
    }
    None
}

pub(super) fn extract_fn_app(expr: &Expr) -> Option<(SymbolId, Expr)> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 && !is_protocol_op(name.as_str()) => {
            Some((name.clone(), args[0].clone()))
        }
        Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Symbol(f), arg) if matches!(f.as_str(), "f" | "g" | "y" | "P") => {
                Some((f.clone(), arg.clone()))
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn inline_fn_calls(
    expr: &Expr,
    fname: &SymbolId,
    fvar: &SymbolId,
    fbody: &Expr,
) -> Expr {
    inline_fn_depth(expr, fname, fvar, fbody, 0)
}

fn inline_fn_depth(
    expr: &Expr,
    fname: &SymbolId,
    fvar: &SymbolId,
    fbody: &Expr,
    depth: usize,
) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    if let Some((f, arg)) = extract_fn_app(expr)
        && &f == fname
    {
        let sub_arg = inline_fn_depth(&arg, fname, fvar, fbody, depth + 1);
        return substitute_expr(fbody, fvar, &sub_arg);
    }
    let next = depth + 1;
    let map = |xs: &[Expr]| {
        xs.iter()
            .map(|x| inline_fn_depth(x, fname, fvar, fbody, next))
            .collect()
    };
    match expr {
        Expr::Add(xs) => Expr::add(map(xs)),
        Expr::Mul(xs) => Expr::mul(map(xs)),
        Expr::System(xs) => Expr::system(map(xs)),
        Expr::Func(k, xs) => Expr::func(*k, map(xs)),
        Expr::Pow(a, b) => Expr::pow(
            inline_fn_depth(a, fname, fvar, fbody, next),
            inline_fn_depth(b, fname, fvar, fbody, next),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            inline_fn_depth(a, fname, fvar, fbody, next),
            inline_fn_depth(b, fname, fvar, fbody, next),
        ),
        Expr::Deriv { body, var, order } => Expr::deriv(
            inline_fn_depth(body, fname, fvar, fbody, next),
            var.clone(),
            *order,
        ),
        Expr::FuncCall { name, order, args } => Expr::func_call(name.clone(), *order, map(args)),
        _ => expr.clone(),
    }
}

pub(super) fn expand_derivs_and_eval(expr: &Expr) -> Option<Expr> {
    expand_depth(expr, 0)
}

fn expand_depth(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 48 {
        return None;
    }
    let next = depth + 1;
    if let Some([target, cond]) = func_call_args(expr, "eval_where", 2)
        && let Expr::Rel(RelOp::Eq, l, r) = cond
        && let Expr::Symbol(v) = l.as_ref()
    {
        let sub = substitute_expr(&expand_depth(target, next)?, v, &expand_depth(r, next)?);
        return Some(canon(&sub).unwrap_or(sub));
    }
    let map =
        |xs: &[Expr]| -> Option<Vec<Expr>> { xs.iter().map(|x| expand_depth(x, next)).collect() };
    match expr {
        Expr::Deriv {
            body,
            var: Some(v),
            order,
        } if (1..=4).contains(order) => {
            let mut cur = expand_depth(body, next)?;
            for _ in 0..*order {
                let (d, _) = super::super::deriv_rules::differentiate(&cur, v).ok()?;
                cur = canon(&d).unwrap_or(d);
            }
            Some(cur)
        }
        Expr::Add(xs) => Some(Expr::add(map(xs)?)),
        Expr::Mul(xs) => Some(Expr::mul(map(xs)?)),
        Expr::System(xs) => Some(Expr::system(map(xs)?)),
        Expr::Func(k, xs) => Some(Expr::func(*k, map(xs)?)),
        Expr::Pow(a, b) => Some(Expr::pow(expand_depth(a, next)?, expand_depth(b, next)?)),
        Expr::Rel(op, a, b) => Some(Expr::rel(
            *op,
            expand_depth(a, next)?,
            expand_depth(b, next)?,
        )),
        Expr::FuncCall { name, order, args } => {
            Some(Expr::func_call(name.clone(), *order, map(args)?))
        }
        other => Some(other.clone()),
    }
}

/// Builds a closed `Abs`-based `max(a, b) = (a + b + |a - b|) / 2` or `min(a, b)`.
pub(super) fn expr_minmax_pair(a: Expr, b: Expr, is_min: bool) -> Expr {
    let diff = Expr::add(vec![a.clone(), Expr::mul(vec![Expr::int(-1), b.clone()])]);
    let abs_d = Expr::func(FuncKind::Abs, vec![diff]);
    let signed = if is_min {
        Expr::mul(vec![Expr::int(-1), abs_d])
    } else {
        abs_d
    };
    Expr::mul(vec![Expr::rat(1, 2), Expr::add(vec![a, b, signed])])
}

/// Solves a polynomial equation `poly = 0` linearly for `var`, returning `(expr, denom_mp)`.
pub(super) fn solve_linear_var(poly: &MultiPoly, var: &SymbolId) -> Option<(Expr, MultiPoly)> {
    if poly.degree_in(var) != 1 {
        return None;
    }
    let cs = poly.coeffs_in(var);
    let c1 = cs.get(&1)?.clone();
    let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let val = Expr::mul(vec![
        Expr::int(-1),
        c0.to_expr(),
        Expr::pow(c1.to_expr(), Expr::int(-1)),
    ]);
    Some((val, c1))
}

pub(super) fn solve_2x2_rat(m: [[Rat; 2]; 2], b: [Rat; 2]) -> Option<[Rat; 2]> {
    let det = m[0][0]
        .checked_mul(&m[1][1])
        .ok()?
        .checked_sub(&m[0][1].checked_mul(&m[1][0]).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let dx = b[0]
        .checked_mul(&m[1][1])
        .ok()?
        .checked_sub(&m[0][1].checked_mul(&b[1]).ok()?)
        .ok()?;
    let dy = m[0][0]
        .checked_mul(&b[1])
        .ok()?
        .checked_sub(&b[0].checked_mul(&m[1][0]).ok()?)
        .ok()?;
    Some([dx.checked_div(&det).ok()?, dy.checked_div(&det).ok()?])
}

pub(super) fn rewrite_trig_poly(
    expr: &Expr,
    x: &SymbolId,
    t: &SymbolId,
    use_cos: bool,
) -> Option<Expr> {
    let t_e = Expr::Symbol(t.clone());
    match expr {
        Expr::Symbol(s) if s == x => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| rewrite_trig_poly(i, x, t, use_cos))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| rewrite_trig_poly(i, x, t, use_cos))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => {
            if const_rat(e) == Some(Rat::from_i64(2))
                && let Expr::Func(fk, a) = b.as_ref()
                && a.len() == 1
                && a[0] == Expr::Symbol(x.clone())
                && ((*fk == FuncKind::Sin && use_cos) || (*fk == FuncKind::Cos && !use_cos))
            {
                return Some(Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(t_e, Expr::int(2))]),
                ]));
            }
            Some(Expr::pow(
                rewrite_trig_poly(b, x, t, use_cos)?,
                rewrite_trig_poly(e, x, t, use_cos)?,
            ))
        }
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => Some(Expr::func(
            FuncKind::Abs,
            vec![rewrite_trig_poly(&xs[0], x, t, use_cos)?],
        )),
        Expr::Func(kind, args) if args.len() == 1 => {
            rewrite_trig_func(*kind, &args[0], x, &t_e, use_cos)
        }
        other if !other.free_symbols().contains(x) => Some(other.clone()),
        _ => None,
    }
}

fn rewrite_trig_func(
    kind: FuncKind,
    arg: &Expr,
    x: &SymbolId,
    t_e: &Expr,
    use_cos: bool,
) -> Option<Expr> {
    let u = UniPoly::from_expr(arg, x).ok()??;
    if u.degree() != Some(1) || !u.coeff(0).is_zero() {
        return None;
    }
    let k = u.coeff(1);
    if k == Rat::one() {
        return match (kind, use_cos) {
            (FuncKind::Cos, true) | (FuncKind::Sin, false) => Some(t_e.clone()),
            _ => None,
        };
    }
    if k == Rat::from_i64(2) && kind == FuncKind::Cos {
        return Some(if use_cos {
            Expr::add(vec![
                Expr::mul(vec![Expr::int(2), Expr::pow(t_e.clone(), Expr::int(2))]),
                Expr::int(-1),
            ])
        } else {
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-2), Expr::pow(t_e.clone(), Expr::int(2))]),
            ])
        });
    }
    if k == Rat::from_i64(3) && kind == FuncKind::Sin && !use_cos {
        return Some(Expr::add(vec![
            Expr::mul(vec![Expr::int(3), t_e.clone()]),
            Expr::mul(vec![Expr::int(-4), Expr::pow(t_e.clone(), Expr::int(3))]),
        ]));
    }
    None
}

pub(super) fn rewrite_exp_poly(
    expr: &Expr,
    x: &SymbolId,
    t: &SymbolId,
    base_val: Option<i64>,
    strip_ln: bool,
) -> Option<Expr> {
    match expr {
        Expr::Symbol(s) if s == x => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| rewrite_exp_poly(i, x, t, base_val, strip_ln))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| rewrite_exp_poly(i, x, t, base_val, strip_ln))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if e.free_symbols().contains(x) => rewrite_exp_pow(b, e, x, t, base_val),
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => Some(Expr::func(
            FuncKind::Abs,
            vec![rewrite_exp_poly(&xs[0], x, t, base_val, strip_ln)?],
        )),
        Expr::Func(FuncKind::Ln, args) if strip_ln && args.len() == 1 => {
            let scale = log_base_int(&const_rat(&args[0])?, base_val?)?;
            Some(rat_to_expr(&Rat::from_i64(scale)))
        }
        other if !other.free_symbols().contains(x) => Some(other.clone()),
        _ => None,
    }
}

fn rewrite_exp_pow(
    base: &Expr,
    exp: &Expr,
    x: &SymbolId,
    t: &SymbolId,
    base_val: Option<i64>,
) -> Option<Expr> {
    let scale = match base_val {
        None => matches!(base, Expr::Const(MathConst::E)).then_some(1i64)?,
        Some(b_int) => log_base_int(&const_rat(base)?, b_int)?,
    };
    let u = UniPoly::from_expr(exp, x).ok()??;
    if u.degree() != Some(1) {
        return None;
    }
    let k = u.coeff(1).checked_mul(&Rat::from_i64(scale)).ok()?;
    let c = u.coeff(0).checked_mul(&Rat::from_i64(scale)).ok()?;
    if !k.is_integer() {
        return None;
    }
    let t_pow = Expr::pow(Expr::Symbol(t.clone()), Expr::int(k.numer().to_i64()?));
    if c.is_zero() {
        return Some(t_pow);
    }
    let b_int = base_val?;
    if !c.is_integer() {
        return None;
    }
    let c_i = i32::try_from(c.numer().to_i64()?).ok()?;
    let factor = Rat::from_i64(b_int).checked_pow(c_i).ok()?;
    Some(Expr::mul(vec![rat_to_expr(&factor), t_pow]))
}

pub(super) fn log_base_int(val: &Rat, base: i64) -> Option<i64> {
    if base <= 1 || !val.is_positive() {
        return None;
    }
    let b = Rat::from_i64(base);
    let mut p = Rat::one();
    for k in 0..=8i64 {
        if &p == val {
            return Some(k);
        }
        p = p.checked_mul(&b).ok()?;
    }
    let mut inv = Rat::one();
    for k in 1..=8i64 {
        inv = inv.checked_div(&b).ok()?;
        if &inv == val {
            return Some(-k);
        }
    }
    None
}
