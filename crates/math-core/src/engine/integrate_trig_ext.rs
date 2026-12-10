//! Extended trigonometric and hyperbolic power/product integrals
//! (`sin^4`, `cos^4`, `sin^5`, `cos^5`, `tan^2`, `cot^2`, `tan^3`, `cot^3`,
//! `sinh^2`, `cosh^2`, and general linear-argument `sin*sin`, `cos*cos`, `sin*cos`).

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{Int, NumError, Rat};

use super::integrate::linear_slope;

/// Integrates extended trig/hyperbolic powers (`4`, `5`, `tan^2/3`, `cot^2/3`, `sinh^2`, `cosh^2`).
pub(super) fn extended_power(
    kind: FuncKind,
    power: i64,
    arg: &Expr,
    slope: &Rat,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let inv_a = slope.checked_recip().map_err(num)?;
    let value = match (kind, power) {
        (FuncKind::Sin, 4) => quartic(arg, slope, &x, true)?,
        (FuncKind::Cos, 4) => quartic(arg, slope, &x, false)?,
        (FuncKind::Sin, 5) => quintic(arg, &inv_a, true)?,
        (FuncKind::Cos, 5) => quintic(arg, &inv_a, false)?,
        (FuncKind::Sin, n @ 6..=10) => reduced_trig_power(arg, slope, &x, n, true)?,
        (FuncKind::Cos, n @ 6..=10) => reduced_trig_power(arg, slope, &x, n, false)?,
        (FuncKind::Tan, 2) => Expr::add(vec![
            scaled(Expr::func(FuncKind::Tan, vec![arg.clone()]), &inv_a),
            neg(x),
        ]),
        (FuncKind::Cot, 2) => Expr::add(vec![
            neg(scaled(Expr::func(FuncKind::Cot, vec![arg.clone()]), &inv_a)),
            neg(x),
        ]),
        (FuncKind::Tan, 3) => scaled(
            Expr::add(vec![
                Expr::mul(vec![
                    Expr::rat(1, 2),
                    Expr::pow(Expr::func(FuncKind::Tan, vec![arg.clone()]), Expr::int(2)),
                ]),
                ln_abs(Expr::func(FuncKind::Cos, vec![arg.clone()])),
            ]),
            &inv_a,
        ),
        (FuncKind::Cot, 3) => scaled(
            Expr::add(vec![
                Expr::mul(vec![
                    Expr::rat(-1, 2),
                    Expr::pow(Expr::func(FuncKind::Cot, vec![arg.clone()]), Expr::int(2)),
                ]),
                neg(ln_abs(Expr::func(FuncKind::Sin, vec![arg.clone()]))),
            ]),
            &inv_a,
        ),
        (FuncKind::Sinh, 2) => hyp_square(arg, slope, &x, true)?,
        (FuncKind::Cosh, 2) => hyp_square(arg, slope, &x, false)?,
        _ => return Ok(None),
    };
    Ok(Some(canon(&value)?))
}

fn quartic(arg: &Expr, slope: &Rat, x: &Expr, sine: bool) -> Result<Expr, Unsupported> {
    let sign = if sine { -1 } else { 1 };
    let c2 = Rat::new(Int::from_i64(sign), Int::from_i64(4))
        .map_err(num)?
        .checked_div(slope)
        .map_err(num)?;
    let c4 = Rat::new(Int::from_i64(1), Int::from_i64(32))
        .map_err(num)?
        .checked_div(slope)
        .map_err(num)?;
    Ok(Expr::add(vec![
        Expr::mul(vec![Expr::rat(3, 8), x.clone()]),
        scaled(
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![Expr::int(2), arg.clone()])],
            ),
            &c2,
        ),
        scaled(
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![Expr::int(4), arg.clone()])],
            ),
            &c4,
        ),
    ]))
}

fn quintic(arg: &Expr, inv_a: &Rat, sine: bool) -> Result<Expr, Unsupported> {
    let co = if sine { FuncKind::Cos } else { FuncKind::Sin };
    let w = Expr::func(co, vec![arg.clone()]);
    let inner = if sine {
        Expr::add(vec![
            neg(w.clone()),
            Expr::mul(vec![Expr::rat(2, 3), Expr::pow(w.clone(), Expr::int(3))]),
            Expr::mul(vec![Expr::rat(-1, 5), Expr::pow(w, Expr::int(5))]),
        ])
    } else {
        Expr::add(vec![
            w.clone(),
            Expr::mul(vec![Expr::rat(-2, 3), Expr::pow(w.clone(), Expr::int(3))]),
            Expr::mul(vec![Expr::rat(1, 5), Expr::pow(w, Expr::int(5))]),
        ])
    };
    Ok(scaled(inner, inv_a))
}

fn hyp_square(arg: &Expr, slope: &Rat, x: &Expr, is_sinh: bool) -> Result<Expr, Unsupported> {
    let c2 = Rat::new(Int::from_i64(1), Int::from_i64(4))
        .map_err(num)?
        .checked_div(slope)
        .map_err(num)?;
    let lin = if is_sinh {
        Expr::rat(-1, 2)
    } else {
        Expr::rat(1, 2)
    };
    Ok(Expr::add(vec![
        scaled(
            Expr::func(
                FuncKind::Sinh,
                vec![Expr::mul(vec![Expr::int(2), arg.clone()])],
            ),
            &c2,
        ),
        Expr::mul(vec![lin, x.clone()]),
    ]))
}

/// Integrates `sin(u)*sin(v)`, `cos(u)*cos(v)`, and `sin(u)*cos(v)` for general
/// linear arguments `u = a*x + c`, `v = b*x + d`.
pub(super) fn general_product(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let Some(((k1, u), (k2, v), mut constants)) = extract_trig_pair(items, var) else {
        return Ok(None);
    };
    let sum = canon(&Expr::add(vec![u.clone(), v.clone()]))?;
    let diff = canon(&Expr::add(vec![u, neg(v)]))?;
    let half = Expr::rat(1, 2);
    let body = match (k1, k2) {
        (FuncKind::Sin, FuncKind::Sin) => Expr::add(vec![
            int_cos_linear(&diff, var)?,
            neg(int_cos_linear(&sum, var)?),
        ]),
        (FuncKind::Cos, FuncKind::Cos) => Expr::add(vec![
            int_cos_linear(&diff, var)?,
            int_cos_linear(&sum, var)?,
        ]),
        (FuncKind::Sin, FuncKind::Cos) => Expr::add(vec![
            int_sin_linear(&sum, var)?,
            int_sin_linear(&diff, var)?,
        ]),
        (FuncKind::Cos, FuncKind::Sin) => Expr::add(vec![
            int_sin_linear(&sum, var)?,
            neg(int_sin_linear(&diff, var)?),
        ]),
        _ => return Ok(None),
    };
    constants.push(Expr::mul(vec![half, body]));
    Ok(Some(canon(&Expr::mul(constants))?))
}

/// Textbook identity rewrite for extended trig powers and product-to-sum forms.
pub(super) fn extended_rewrite(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Pow(base, exp) = expr
        && let Expr::Func(kind, args) = base.as_ref()
        && let [arg] = args.as_slice()
        && linear_slope(arg, var).is_some()
        && let Expr::Int(v) = exp.as_ref()
        && let Some(p) = v.to_i64()
    {
        return Ok(power_rewrite(*kind, p, arg));
    }
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let Some(((k1, u), (k2, v), mut constants)) = extract_trig_pair(items, var) else {
        return Ok(None);
    };
    let sum = canon(&Expr::add(vec![u.clone(), v.clone()]))?;
    let diff = canon(&Expr::add(vec![u, neg(v)]))?;
    let body = match (k1, k2) {
        (FuncKind::Sin, FuncKind::Sin) => Expr::add(vec![
            Expr::func(FuncKind::Cos, vec![diff]),
            neg(Expr::func(FuncKind::Cos, vec![sum])),
        ]),
        (FuncKind::Cos, FuncKind::Cos) => Expr::add(vec![
            Expr::func(FuncKind::Cos, vec![diff]),
            Expr::func(FuncKind::Cos, vec![sum]),
        ]),
        (FuncKind::Sin, FuncKind::Cos) => Expr::add(vec![
            Expr::func(FuncKind::Sin, vec![sum]),
            Expr::func(FuncKind::Sin, vec![diff]),
        ]),
        (FuncKind::Cos, FuncKind::Sin) => Expr::add(vec![
            Expr::func(FuncKind::Sin, vec![sum]),
            neg(Expr::func(FuncKind::Sin, vec![diff])),
        ]),
        _ => return Ok(None),
    };
    constants.push(Expr::rat(1, 2));
    constants.push(body);
    Ok(Some(canon(&Expr::mul(constants))?))
}

fn power_rewrite(kind: FuncKind, power: i64, arg: &Expr) -> Option<Expr> {
    let two_u = Expr::mul(vec![Expr::int(2), arg.clone()]);
    let four_u = Expr::mul(vec![Expr::int(4), arg.clone()]);
    match (kind, power) {
        (FuncKind::Sin, 4) => Some(Expr::add(vec![
            Expr::rat(3, 8),
            Expr::mul(vec![
                Expr::rat(-1, 2),
                Expr::func(FuncKind::Cos, vec![two_u]),
            ]),
            Expr::mul(vec![
                Expr::rat(1, 8),
                Expr::func(FuncKind::Cos, vec![four_u]),
            ]),
        ])),
        (FuncKind::Cos, 4) => Some(Expr::add(vec![
            Expr::rat(3, 8),
            Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::func(FuncKind::Cos, vec![two_u]),
            ]),
            Expr::mul(vec![
                Expr::rat(1, 8),
                Expr::func(FuncKind::Cos, vec![four_u]),
            ]),
        ])),
        (FuncKind::Tan, 2) => Some(Expr::add(vec![
            Expr::pow(Expr::func(FuncKind::Sec, vec![arg.clone()]), Expr::int(2)),
            Expr::int(-1),
        ])),
        (FuncKind::Cot, 2) => Some(Expr::add(vec![
            Expr::pow(Expr::func(FuncKind::Csc, vec![arg.clone()]), Expr::int(2)),
            Expr::int(-1),
        ])),
        (FuncKind::Sinh, 2) => Some(Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![Expr::func(FuncKind::Cosh, vec![two_u]), Expr::int(-1)]),
        ])),
        (FuncKind::Cosh, 2) => Some(Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![Expr::func(FuncKind::Cosh, vec![two_u]), Expr::int(1)]),
        ])),
        _ => None,
    }
}

type TrigPair = ((FuncKind, Expr), (FuncKind, Expr), Vec<Expr>);

fn extract_trig_pair(items: &[Expr], var: &SymbolId) -> Option<TrigPair> {
    let mut pair = Vec::new();
    let mut constants = Vec::new();
    for item in items {
        if let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = item
            && args.len() == 1
        {
            if linear_slope(&args[0], var).is_none() || pair.len() == 2 {
                return None;
            }
            pair.push((*kind, args[0].clone()));
        } else if !item.free_symbols().contains(var) {
            constants.push(item.clone());
        } else {
            return None;
        }
    }
    if pair.len() != 2 {
        return None;
    }
    let second = pair.remove(1);
    let first = pair.remove(0);
    Some((first, second, constants))
}

fn int_cos_linear(arg: &Expr, var: &SymbolId) -> Result<Expr, Unsupported> {
    if !arg.free_symbols().contains(var) {
        return Ok(Expr::mul(vec![
            Expr::func(FuncKind::Cos, vec![arg.clone()]),
            Expr::Symbol(var.clone()),
        ]));
    }
    let Some((slope, _)) = linear_slope(arg, var) else {
        return Err(Unsupported::OutOfScope("non_elementary_integral"));
    };
    let inv = slope.checked_recip().map_err(num)?;
    Ok(scaled(Expr::func(FuncKind::Sin, vec![arg.clone()]), &inv))
}

fn int_sin_linear(arg: &Expr, var: &SymbolId) -> Result<Expr, Unsupported> {
    if !arg.free_symbols().contains(var) {
        return Ok(Expr::mul(vec![
            Expr::func(FuncKind::Sin, vec![arg.clone()]),
            Expr::Symbol(var.clone()),
        ]));
    }
    let Some((slope, _)) = linear_slope(arg, var) else {
        return Err(Unsupported::OutOfScope("non_elementary_integral"));
    };
    let inv = slope.checked_recip().map_err(num)?;
    Ok(neg(scaled(
        Expr::func(FuncKind::Cos, vec![arg.clone()]),
        &inv,
    )))
}

fn scaled(value: Expr, scale: &Rat) -> Expr {
    Expr::mul(vec![rat_to_expr(scale), value])
}

fn neg(value: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), value])
}

fn ln_abs(value: Expr) -> Expr {
    Expr::ln(Expr::func(FuncKind::Abs, vec![value]))
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}

/// Exact reduction formula for `∫ sin^n(a*x+b) dx` and `∫ cos^n(a*x+b) dx` (`6 <= n <= 10`).
fn reduced_trig_power(
    arg: &Expr,
    slope: &Rat,
    x: &Expr,
    power: i64,
    sine: bool,
) -> Result<Expr, Unsupported> {
    let inv_a = slope.checked_recip().map_err(num)?;
    let main_fn = if sine { FuncKind::Sin } else { FuncKind::Cos };
    let co_fn = if sine { FuncKind::Cos } else { FuncKind::Sin };
    let sign = Rat::from_i64(if sine { -1 } else { 1 });
    let mut terms = Vec::new();
    let mut scale = Rat::one();
    let mut k = power;
    while k >= 2 {
        let k_rat = Rat::from_i64(k);
        let lead = scale
            .checked_mul(&sign)
            .map_err(num)?
            .checked_div(&k_rat)
            .map_err(num)?
            .checked_mul(&inv_a)
            .map_err(num)?;
        let main_pow = Expr::pow(Expr::func(main_fn, vec![arg.clone()]), Expr::int(k - 1));
        let co_expr = Expr::func(co_fn, vec![arg.clone()]);
        terms.push(Expr::mul(vec![rat_to_expr(&lead), main_pow, co_expr]));
        scale = scale
            .checked_mul(&Rat::from_i64(k - 1))
            .map_err(num)?
            .checked_div(&k_rat)
            .map_err(num)?;
        k -= 2;
    }
    if k == 0 {
        terms.push(Expr::mul(vec![rat_to_expr(&scale), x.clone()]));
    } else {
        let coeff = scale
            .checked_mul(&sign)
            .map_err(num)?
            .checked_mul(&inv_a)
            .map_err(num)?;
        terms.push(Expr::mul(vec![
            rat_to_expr(&coeff),
            Expr::func(co_fn, vec![arg.clone()]),
        ]));
    }
    Ok(Expr::add(terms))
}

/// Substitutes even powers of `cos(arg)` when `u = sin(arg)` (or vice versa) via `1 - u^2`.
pub(super) fn replace_pythagorean(
    expr: &Expr,
    candidate: &Expr,
    var: &SymbolId,
    u_sym: &Expr,
) -> Option<Expr> {
    let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = candidate else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let co = Expr::func(
        if *kind == FuncKind::Sin {
            FuncKind::Cos
        } else {
            FuncKind::Sin
        },
        vec![arg.clone()],
    );
    let one_minus_u2 = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(u_sym.clone(), Expr::int(2))]),
    ]);
    let replaced = subst_even_power(expr, &co, &one_minus_u2)?;
    let simplified = canon(&replaced).ok()?;
    (!simplified.free_symbols().contains(var)).then_some(simplified)
}

fn subst_even_power(expr: &Expr, target: &Expr, sq_repl: &Expr) -> Option<Expr> {
    if expr == target {
        return None;
    }
    match expr {
        Expr::Pow(base, exp) if base.as_ref() == target => {
            let n = match exp.as_ref() {
                Expr::Int(v) => v.to_i64()?,
                _ => return None,
            };
            if n <= 0 || n % 2 != 0 || n > 6 {
                return None;
            }
            let half = n / 2;
            Some(if half == 1 {
                sq_repl.clone()
            } else {
                Expr::pow(sq_repl.clone(), Expr::int(half))
            })
        }
        Expr::Add(items) => Some(Expr::add(
            items
                .iter()
                .map(|i| subst_even_power(i, target, sq_repl))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items
                .iter()
                .map(|i| subst_even_power(i, target, sq_repl))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            subst_even_power(b, target, sq_repl)?,
            subst_even_power(e, target, sq_repl)?,
        )),
        Expr::Func(k, args) => Some(Expr::func(
            *k,
            args.iter()
                .map(|a| subst_even_power(a, target, sq_repl))
                .collect::<Option<Vec<_>>>()?,
        )),
        other => Some(other.clone()),
    }
}
