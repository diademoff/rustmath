//! Parametric and classical textbook rational, trig, hyperbolic, and repeated-quadratic
//! elementary antiderivatives (`Confidence::Proved`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::integrate::linear_slope_expr;

#[path = "integrate_param_rad_ext.rs"]
mod rad_ext;

use rad_ext::{exact_fourth_root, exact_square_root};

/// Dispatches parametric and special elementary forms, factoring out `var`-free constants.
pub(crate) fn integrate(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Mul(items) = expr {
        let mut consts = Vec::new();
        let mut rest = Vec::new();
        for item in items {
            if item.free_symbols().contains(var) {
                rest.push(item.clone());
            } else {
                consts.push(item.clone());
            }
        }
        if !consts.is_empty() && !rest.is_empty() {
            let core = if rest.len() == 1 {
                rest.remove(0)
            } else {
                Expr::mul(rest)
            };
            if let Some(prim) = core_forms(&core, var)? {
                consts.push(prim);
                return Ok(Some(canon(&Expr::mul(consts))?));
            }
            return Ok(None);
        }
    }
    core_forms(expr, var)
}

fn core_forms(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if let Expr::Func(FuncKind::Abs, args) = expr
        && args.as_slice() == [x.clone()]
    {
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::rat(1, 2),
            x,
            expr.clone(),
        ]))?));
    }
    if let Some(p) = trig_sq_or_inv_forms(expr, var, &x)? {
        return Ok(Some(p));
    }
    if let Some(p) = trig_product_forms(expr, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = rational_param_forms(expr, var)? {
        return Ok(Some(p));
    }
    rad_ext::radical_and_misc_forms(expr, var)
}

pub(super) fn ln_abs(e: Expr) -> Expr {
    Expr::ln(Expr::func(FuncKind::Abs, vec![e]))
}
pub(super) fn sq(e: &Expr) -> Expr {
    Expr::pow(e.clone(), Expr::int(2))
}
pub(super) fn inv(e: Expr) -> Expr {
    Expr::pow(e, Expr::int(-1))
}
pub(super) fn neg(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

fn trig_sq_or_inv_forms(
    expr: &Expr,
    var: &SymbolId,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Pow(base, exp) = expr
        && as_rat(exp) == Some(Rat::from_i64(2))
        && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), args) = base.as_ref()
        && let [arg] = args.as_slice()
        && let Some(a) = linear_slope_expr(arg, var)
    {
        let two_u = canon(&Expr::mul(vec![Expr::int(2), arg.clone()]))?;
        let prim = match k {
            FuncKind::Sin => Expr::add(vec![
                Expr::mul(vec![Expr::rat(1, 2), x.clone()]),
                Expr::mul(vec![
                    Expr::rat(-1, 4),
                    inv(a),
                    Expr::func(FuncKind::Sin, vec![two_u]),
                ]),
            ]),
            FuncKind::Cos => Expr::add(vec![
                Expr::mul(vec![Expr::rat(1, 2), x.clone()]),
                Expr::mul(vec![
                    Expr::rat(1, 4),
                    inv(a),
                    Expr::func(FuncKind::Sin, vec![two_u]),
                ]),
            ]),
            FuncKind::Tan => Expr::add(vec![
                Expr::mul(vec![inv(a), Expr::func(FuncKind::Tan, vec![arg.clone()])]),
                neg(x.clone()),
            ]),
            _ => return Ok(None),
        };
        return Ok(Some(canon(&prim)?));
    }
    if let Expr::Pow(base, exp) = expr
        && as_rat(exp) == Some(Rat::from_i64(-1))
    {
        if let Expr::Func(FuncKind::Sinh, args) = base.as_ref()
            && let [arg] = args.as_slice()
            && let Some(a) = linear_slope_expr(arg, var)
        {
            let ch = Expr::func(FuncKind::Cosh, vec![arg.clone()]);
            let ratio = Expr::mul(vec![
                Expr::add(vec![ch.clone(), Expr::int(-1)]),
                inv(Expr::add(vec![ch, Expr::int(1)])),
            ]);
            let prim = Expr::mul(vec![Expr::rat(1, 2), inv(a), ln_abs(ratio)]);
            return Ok(Some(canon(&prim)?));
        }
        if let Expr::Add(ts) = base.as_ref()
            && let [t1, t2] = ts.as_slice()
        {
            return inv_trig_sum(t1, t2, var, x);
        }
    }
    Ok(None)
}

fn inv_trig_sum(
    t1: &Expr,
    t2: &Expr,
    var: &SymbolId,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let cos_arg = match (t1, t2) {
        (Expr::Int(n), Expr::Func(FuncKind::Cos, a))
        | (Expr::Func(FuncKind::Cos, a), Expr::Int(n))
            if n.is_one() && a.len() == 1 =>
        {
            Some(&a[0])
        }
        _ => None,
    };
    if let Some(arg) = cos_arg
        && let Some(a) = linear_slope_expr(arg, var)
    {
        let half = canon(&Expr::mul(vec![Expr::rat(1, 2), arg.clone()]))?;
        return Ok(Some(canon(&Expr::mul(vec![
            inv(a),
            Expr::func(FuncKind::Tan, vec![half]),
        ]))?));
    }
    let is_tan_cot = matches!(
        (t1, t2),
        (Expr::Func(FuncKind::Tan, a), Expr::Func(FuncKind::Cot, b))
            | (Expr::Func(FuncKind::Cot, a), Expr::Func(FuncKind::Tan, b))
            if a == b && a.as_slice() == [x.clone()]
    );
    if is_tan_cot {
        let prim = Expr::mul(vec![
            Expr::rat(-1, 4),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![Expr::int(2), x.clone()])],
            ),
        ]);
        return Ok(Some(canon(&prim)?));
    }
    Ok(None)
}

fn inv_trig_part(e: &Expr) -> Option<(FuncKind, &Expr)> {
    match e {
        Expr::Func(FuncKind::Csc, a) if a.len() == 1 => Some((FuncKind::Sin, &a[0])),
        Expr::Func(FuncKind::Sec, a) if a.len() == 1 => Some((FuncKind::Cos, &a[0])),
        Expr::Pow(b, ep) if as_rat(ep) == Some(Rat::from_i64(-1)) => match b.as_ref() {
            Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) if a.len() == 1 => Some((*k, &a[0])),
            _ => None,
        },
        _ => None,
    }
}

fn trig_product_forms(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [Expr::Add(ts)] = args.as_slice()
        && let [t1, t2] = ts.as_slice()
        && matches!(
            (t1, t2),
            (Expr::Int(n), Expr::Func(FuncKind::Cosh, a))
                | (Expr::Func(FuncKind::Cosh, a), Expr::Int(n))
                if n.is_one() && a.as_slice() == [x.clone()]
        )
    {
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::int(2),
            Expr::func(FuncKind::Sinh, vec![x]),
            inv(expr.clone()),
        ]))?));
    }
    let Expr::Mul(xs) = expr else {
        return Ok(None);
    };
    let [p, q] = xs.as_slice() else {
        return Ok(None);
    };
    if let (Some((k1, u1)), Some((k2, u2))) = (inv_trig_part(p), inv_trig_part(q))
        && k1 != k2
        && u1 == u2
        && let Some(a) = linear_slope_expr(u1, var)
    {
        return Ok(Some(canon(&Expr::mul(vec![
            inv(a),
            ln_abs(Expr::func(FuncKind::Tan, vec![u1.clone()])),
        ]))?));
    }
    if let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (p, q)
        && let ([u1], [u2]) = (a1.as_slice(), a2.as_slice())
        && matches!(
            (*k1, *k2),
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
        )
    {
        let (sa, sb) = if *k1 == FuncKind::Sin {
            (u1, u2)
        } else {
            (u2, u1)
        };
        return sin_cos_product(sa, sb, var, &x);
    }
    Ok(None)
}

fn sin_cos_product(
    u_sin: &Expr,
    u_cos: &Expr,
    var: &SymbolId,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let (Some(a), Some(b)) = (linear_slope_expr(u_sin, var), linear_slope_expr(u_cos, var)) else {
        return Ok(None);
    };
    let sum = canon(&Expr::add(vec![a.clone(), b.clone()]))?;
    let diff = canon(&Expr::add(vec![a, neg(b)]))?;
    if sum == Expr::int(0) || diff == Expr::int(0) {
        return Ok(None);
    }
    let term = |s: Expr| -> Result<Expr, Unsupported> {
        let arg = canon(&Expr::mul(vec![s.clone(), x.clone()]))?;
        Ok(Expr::mul(vec![
            inv(s),
            Expr::func(FuncKind::Cos, vec![arg]),
        ]))
    };
    Ok(Some(canon(&Expr::mul(vec![
        Expr::rat(-1, 2),
        Expr::add(vec![term(sum)?, term(diff)?]),
    ]))?))
}

fn rational_param_forms(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if let Expr::Pow(base, exp) = expr
        && as_rat(exp) == Some(Rat::from_i64(-1))
        && let Ok(Some(mp)) = MultiPoly::from_expr(base)
    {
        let cs = mp.coeffs_in(var);
        let deg = cs.keys().next_back().copied().unwrap_or(0);
        if deg == 2 && !cs.contains_key(&1) {
            let c2 = cs
                .get(&2)
                .map(MultiPoly::to_expr)
                .unwrap_or_else(|| Expr::int(0));
            let c0 = cs
                .get(&0)
                .map(MultiPoly::to_expr)
                .unwrap_or_else(|| Expr::int(0));
            if let (Some(b), Some(a)) = (exact_square_root(&c2), exact_square_root(&c0)) {
                let ratio = canon(&Expr::mul(vec![b.clone(), x, inv(a.clone())]))?;
                return Ok(Some(canon(&Expr::mul(vec![
                    inv(a),
                    inv(b),
                    Expr::func(FuncKind::Atan, vec![ratio]),
                ]))?));
            }
            if let Some(found) = super::integrate_ext_rules::try_diff_of_squares_inv(
                &c2,
                &c0,
                &x,
                exact_square_root,
            )? {
                return Ok(Some(found));
            }
        }
        if deg == 4 && !cs.contains_key(&3) && !cs.contains_key(&1) {
            return rational_quartic_inv(&cs, &x);
        }
    }
    rational_product_forms(expr, var)
}

fn rational_quartic_inv(
    cs: &std::collections::BTreeMap<u32, MultiPoly>,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    if cs.get(&4).and_then(MultiPoly::as_constant) != Some(&Rat::one()) {
        return Ok(None);
    }
    if !cs.contains_key(&2) {
        if cs.get(&0).and_then(MultiPoly::as_constant) == Some(&Rat::one()) {
            return Ok(Some(rad_ext::int_inv_x4_plus_1(x)?));
        }
        if let Some(c0) = cs.get(&0)
            && let Some(a) = exact_fourth_root(&canon(&neg(c0.to_expr()))?)
        {
            let a3 = Expr::pow(a.clone(), Expr::int(3));
            let t1 = Expr::mul(vec![
                Expr::rat(1, 4),
                inv(a3.clone()),
                ln_abs(Expr::mul(vec![
                    Expr::add(vec![x.clone(), neg(a.clone())]),
                    inv(Expr::add(vec![x.clone(), a.clone()])),
                ])),
            ]);
            let t2 = Expr::mul(vec![
                Expr::rat(-1, 2),
                inv(a3),
                Expr::func(FuncKind::Atan, vec![Expr::mul(vec![x.clone(), inv(a)])]),
            ]);
            return Ok(Some(canon(&Expr::add(vec![t1, t2]))?));
        }
    } else if !cs.contains_key(&0)
        && let Some(c2) = cs.get(&2)
        && let Some(a) = exact_square_root(&c2.to_expr())
    {
        let t1 = neg(inv(Expr::mul(vec![sq(&a), x.clone()])));
        let t2 = Expr::mul(vec![
            Expr::int(-1),
            inv(Expr::pow(a.clone(), Expr::int(3))),
            Expr::func(FuncKind::Atan, vec![Expr::mul(vec![x.clone(), inv(a)])]),
        ]);
        return Ok(Some(canon(&Expr::add(vec![t1, t2]))?));
    }
    Ok(None)
}

fn rational_product_forms(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let Expr::Mul(xs) = expr else {
        return Ok(None);
    };
    let [p, q] = xs.as_slice() else {
        return Ok(None);
    };
    if let (Some(a), Some(b)) = (linear_shift(p, var), linear_shift(q, var))
        && a != b
    {
        let ratio = Expr::mul(vec![
            Expr::add(vec![x.clone(), neg(a.clone())]),
            inv(Expr::add(vec![x, neg(b.clone())])),
        ]);
        return Ok(Some(canon(&Expr::mul(vec![
            inv(Expr::add(vec![a, neg(b)])),
            ln_abs(ratio),
        ]))?));
    }
    if let Some(ans) = x_over_sq_forms(p, q, var, &x)? {
        return Ok(Some(ans));
    }
    let is_inv_x = |e: &Expr| matches!(e, Expr::Pow(b, ep) if b.as_ref() == &x && as_rat(ep) == Some(Rat::from_i64(-1)));
    let (ix, other) = if is_inv_x(p) { (p, q) } else { (q, p) };
    if is_inv_x(ix)
        && let Expr::Pow(base, ep) = other
        && as_rat(ep) == Some(Rat::from_i64(-2))
        && let Ok(Some(u)) = UniPoly::from_expr(base, var)
        && let Some(n) = u.degree().filter(|&d| (2..=8).contains(&d))
        && u.coeff(n).is_one()
        && u.coeff(0).is_one()
        && (1..n).all(|k| u.coeff(k).is_zero())
    {
        let xn = Expr::pow(x, Expr::int(n as i64));
        return Ok(Some(canon(&Expr::mul(vec![
            Expr::rat(1, n as i64),
            Expr::add(vec![
                ln_abs(Expr::mul(vec![xn, inv(base.as_ref().clone())])),
                inv(base.as_ref().clone()),
            ]),
        ]))?));
    }
    Ok(None)
}

fn linear_shift(e: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Pow(b, ep) = e else { return None };
    if as_rat(ep) != Some(Rat::from_i64(-1)) {
        return None;
    }
    let mp = MultiPoly::from_expr(b).ok()??;
    let cs = mp.coeffs_in(var);
    if cs.keys().next_back().copied() != Some(1) || cs.get(&1)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let c0 = cs
        .get(&0)
        .map(MultiPoly::to_expr)
        .unwrap_or_else(|| Expr::int(0));
    canon(&neg(c0)).ok()
}

fn x_over_sq_forms(
    p: &Expr,
    q: &Expr,
    var: &SymbolId,
    x: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let (num, den) = if p == x { (p, q) } else { (q, p) };
    if num == x
        && let Expr::Pow(base, ep) = den
        && as_rat(ep) == Some(Rat::from_i64(-2))
        && let Ok(Some(mp)) = MultiPoly::from_expr(base)
        && mp.degree_in(var) == 1
    {
        let cs = mp.coeffs_in(var);
        let a = cs
            .get(&1)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        let b = cs
            .get(&0)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        if a != Expr::int(0) {
            return Ok(Some(canon(&Expr::mul(vec![
                inv(sq(&a)),
                Expr::add(vec![
                    ln_abs(base.as_ref().clone()),
                    Expr::mul(vec![b, inv(base.as_ref().clone())]),
                ]),
            ]))?));
        }
    }
    let is_x2 = |e: &Expr| matches!(e, Expr::Pow(b, ep) if b.as_ref() == x && as_rat(ep) == Some(Rat::from_i64(2)));
    let (num2, den2) = if is_x2(p) { (p, q) } else { (q, p) };
    if is_x2(num2)
        && let Expr::Pow(base, ep) = den2
        && as_rat(ep) == Some(Rat::from_i64(-2))
        && let Ok(Some(mp)) = MultiPoly::from_expr(base)
        && mp.degree_in(var) == 2
    {
        let cs = mp.coeffs_in(var);
        if !cs.contains_key(&1)
            && cs.get(&2).and_then(MultiPoly::as_constant) == Some(&Rat::one())
            && let Some(c0) = cs.get(&0)
            && let Some(a) = exact_square_root(&c0.to_expr())
        {
            return Ok(Some(canon(&Expr::add(vec![
                Expr::mul(vec![
                    Expr::rat(-1, 2),
                    x.clone(),
                    inv(base.as_ref().clone()),
                ]),
                Expr::mul(vec![
                    Expr::rat(1, 2),
                    inv(a.clone()),
                    Expr::func(FuncKind::Atan, vec![Expr::mul(vec![x.clone(), inv(a)])]),
                ]),
            ]))?));
        }
    }
    Ok(None)
}

/// Reduction formula for `(b*x + c) / (x^2 + p*x + q)^k` (`k >= 2`, monic irreducible quadratic).
pub(crate) fn quadratic_pow_term(
    b: &Rat,
    c: &Rat,
    quadratic: &UniPoly,
    power: u32,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    rad_ext::quadratic_pow_term(b, c, quadratic, power, var)
}
