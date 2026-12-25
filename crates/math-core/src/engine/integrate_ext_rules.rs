//! Extended algebraic/trig/exponential rewrites for elementary integration:
//! - Roots of powers `sqrt(b^e)` / `root(n, b^e)` and their reciprocals
//! - Angle-addition/subtraction trig sums (`cos(A)cos(B) ± sin(A)sin(B)`, etc.)
//! - Parametric difference-of-squares reciprocals `1/(b^2 x^2 - a^2)` and `1/(a^2 - b^2 x^2)`
//! - Exponential multiple-power substitution `b^(k*e) -> u^k` for `u = b^e`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

fn valid_exp_base(base: &Expr, var: &SymbolId) -> bool {
    !base.free_symbols().contains(var)
        && (matches!(base, Expr::Const(MathConst::E | MathConst::Pi))
            || as_rat(base).is_some_and(|r| r.is_positive()))
}

/// Rewrites `sqrt(b^e)`, `root(d, b^e)`, and their reciprocals into `b^(±e/d)`.
pub(super) fn root_of_pow_rewrite(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let (inner, sign) = match expr {
        Expr::Pow(b, e) if as_rat(e) == Some(Rat::from_i64(-1)) => (b.as_ref(), -1i64),
        other => (other, 1i64),
    };
    let (deg, base, exp) = match inner {
        Expr::Func(FuncKind::Sqrt, args) => match args.as_slice() {
            [Expr::Pow(b, e)] if valid_exp_base(b, var) => (Rat::from_i64(2), b, e),
            _ => return Ok(None),
        },
        Expr::Func(FuncKind::Root, args) => match args.as_slice() {
            [d, Expr::Pow(b, e)] if valid_exp_base(b, var) => {
                let Some(dr) = as_rat(d) else {
                    return Ok(None);
                };
                if !dr.is_positive() {
                    return Ok(None);
                }
                (dr, b, e)
            }
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Ok(inv_deg) = deg.checked_recip() else {
        return Ok(None);
    };
    let factor = if sign < 0 { inv_deg.neg_val() } else { inv_deg };
    let new_exp = Expr::mul(vec![rat_to_expr(&factor), exp.as_ref().clone()]);
    Ok(Some(canon(&Expr::pow(base.as_ref().clone(), new_exp))?))
}

/// Recognizes `cos(A)cos(B) ± sin(A)sin(B) = cos(A ∓ B)` and `sin(A)cos(B) ± cos(A)sin(B) = sin(A ± B)`.
pub(super) fn trig_angle_combine(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Add(terms) = expr else {
        return Ok(None);
    };
    let [t1, t2] = terms.as_slice() else {
        return Ok(None);
    };
    let (Some((s1, k1a, a1, k1b, b1)), Some((s2, k2a, a2, k2b, b2))) =
        (split_trig_pair(t1), split_trig_pair(t2))
    else {
        return Ok(None);
    };
    let same = (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2);
    if !same {
        return Ok(None);
    }
    let swapped = a1 != a2;
    let (a, b) = (a1, b1);
    let combined = match (k1a, k1b, k2a, k2b) {
        (FuncKind::Cos, FuncKind::Cos, FuncKind::Sin, FuncKind::Sin) => {
            let arg = if s1 == s2 {
                sub_expr(a, b)
            } else {
                add_expr(a, b)
            };
            signed_expr(s1, Expr::func(FuncKind::Cos, vec![canon_expand(&arg)?]))
        }
        (FuncKind::Sin, FuncKind::Sin, FuncKind::Cos, FuncKind::Cos) => {
            let arg = if s1 == s2 {
                sub_expr(a, b)
            } else {
                add_expr(a, b)
            };
            signed_expr(s2, Expr::func(FuncKind::Cos, vec![canon_expand(&arg)?]))
        }
        (FuncKind::Sin, FuncKind::Cos, FuncKind::Sin, FuncKind::Cos)
        | (FuncKind::Cos, FuncKind::Sin, FuncKind::Cos, FuncKind::Sin)
            if swapped =>
        {
            let (s_sin_a, s_sin_b) = if k1a == FuncKind::Sin {
                (s1, s2)
            } else {
                (s2, s1)
            };
            let arg = if s_sin_a == s_sin_b {
                add_expr(a, b)
            } else {
                sub_expr(a, b)
            };
            signed_expr(
                s_sin_a,
                Expr::func(FuncKind::Sin, vec![canon_expand(&arg)?]),
            )
        }
        _ => return Ok(None),
    };
    Ok(Some(canon(&combined)?))
}

fn split_trig_pair(term: &Expr) -> Option<(i8, FuncKind, Expr, FuncKind, Expr)> {
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut sign = 1i8;
    let mut funcs = Vec::new();
    for item in items {
        if as_rat(item) == Some(Rat::from_i64(-1)) {
            sign = -sign;
        } else if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) = item
            && let [arg] = args.as_slice()
        {
            funcs.push((*k, arg.clone()));
        } else {
            return None;
        }
    }
    if funcs.len() != 2 {
        return None;
    }
    let (k1, a1) = funcs.remove(0);
    let (k2, a2) = funcs.remove(0);
    Some((sign, k1, a1, k2, a2))
}

fn add_expr(a: Expr, b: Expr) -> Expr {
    Expr::add(vec![a, b])
}

fn sub_expr(a: Expr, b: Expr) -> Expr {
    Expr::add(vec![a, Expr::mul(vec![Expr::int(-1), b])])
}

fn signed_expr(sign: i8, e: Expr) -> Expr {
    if sign < 0 {
        Expr::mul(vec![Expr::int(-1), e])
    } else {
        e
    }
}

/// Integrates `1 / (b^2 * x^2 - a^2)` (when `pos_x2 = true`) or `1 / (a^2 - b^2 * x^2)`.
pub(super) fn diff_of_squares_inv(
    b: &Expr,
    a: &Expr,
    x: &Expr,
    pos_x2: bool,
) -> Result<Expr, Unsupported> {
    let bx = Expr::mul(vec![b.clone(), x.clone()]);
    let (num, den) = if pos_x2 {
        (sub_expr(bx.clone(), a.clone()), add_expr(bx, a.clone()))
    } else {
        (add_expr(a.clone(), bx.clone()), sub_expr(a.clone(), bx))
    };
    let ratio = Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]);
    let ln_term = Expr::ln(Expr::func(FuncKind::Abs, vec![ratio]));
    let coeff = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::pow(a.clone(), Expr::int(-1)),
        Expr::pow(b.clone(), Expr::int(-1)),
    ]);
    canon(&Expr::mul(vec![coeff, ln_term]))
}

/// When `target = base^e0` and `expr = base^(k * e0)` for small integer `k`, returns `replacement^k`.
pub(super) fn replace_exp_power(expr: &Expr, target: &Expr, replacement: &Expr) -> Option<Expr> {
    let (Expr::Pow(b, e), Expr::Pow(tb, te)) = (expr, target) else {
        return None;
    };
    if b != tb {
        return None;
    }
    let raw_ratio = super::integrate_usub::flatten_negative_powers(&Expr::mul(vec![
        e.as_ref().clone(),
        Expr::pow(te.as_ref().clone(), Expr::int(-1)),
    ]));
    let ratio = canon(&raw_ratio).ok()?;
    let r = as_rat(&ratio)?;
    if !r.is_integer() {
        return None;
    }
    let k = r.numer().to_i64()?;
    if matches!(k, -3 | -2 | -1 | 2 | 3) {
        return Some(Expr::pow(replacement.clone(), Expr::int(k)));
    }
    None
}

/// Tries `1/(b^2*x^2 - a^2)` and `1/(a^2 - b^2*x^2)` using an exact square-root extractor
/// when at least one coefficient is symbolic (leaving numeric rational forms to partial fractions).
pub(super) fn try_diff_of_squares_inv(
    c2: &Expr,
    c0: &Expr,
    x: &Expr,
    sqrt_fn: fn(&Expr) -> Option<Expr>,
) -> Result<Option<Expr>, Unsupported> {
    if c2.free_symbols().is_empty() && c0.free_symbols().is_empty() {
        return Ok(None);
    }
    let nc0 = canon(&Expr::mul(vec![Expr::int(-1), c0.clone()]))?;
    if let (Some(b), Some(a)) = (sqrt_fn(c2), sqrt_fn(&nc0)) {
        return Ok(Some(diff_of_squares_inv(&b, &a, x, true)?));
    }
    let nc2 = canon(&Expr::mul(vec![Expr::int(-1), c2.clone()]))?;
    if let (Some(b), Some(a)) = (sqrt_fn(&nc2), sqrt_fn(c0)) {
        return Ok(Some(diff_of_squares_inv(&b, &a, x, false)?));
    }
    Ok(None)
}

/// Returns a symbol that is not `var` and does not occur in any expression.
pub(crate) fn fresh(var: &SymbolId, expressions: &[&Expr]) -> SymbolId {
    let (mut name, mut suffix) = (String::from("u"), 0u32);
    loop {
        let candidate = SymbolId::new(&name);
        if candidate != *var
            && expressions
                .iter()
                .all(|e| !e.free_symbols().contains(&candidate))
        {
            return candidate;
        }
        suffix = suffix.saturating_add(1);
        name = format!("u{suffix}");
    }
}

/// Integrates `sec^2`, `csc^2`, `cos^-2`, `sin^-2`, `sech^2`, `csch^2`, `cosh^-2`, `sinh^-2`.
pub(super) fn trig_reciprocal_square(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Expr::Func(kind, args) = base else {
        return Ok(None);
    };
    let ([arg], Expr::Int(value)) = (args.as_slice(), exponent) else {
        return Ok(None);
    };
    let (Some(slope), Some(power)) = (
        super::integrate::linear_slope_expr(arg, var),
        value.to_i64(),
    ) else {
        return Ok(None);
    };
    let neg = |v: Expr| Expr::mul(vec![Expr::int(-1), v]);
    let raw = match (kind, power) {
        (FuncKind::Sec, 2) | (FuncKind::Cos, -2) => Expr::func(FuncKind::Tan, vec![arg.clone()]),
        (FuncKind::Csc, 2) | (FuncKind::Sin, -2) => {
            neg(Expr::func(FuncKind::Cot, vec![arg.clone()]))
        }
        (FuncKind::Sech, 2) | (FuncKind::Cosh, -2) => Expr::func(FuncKind::Tanh, vec![arg.clone()]),
        (FuncKind::Csch, 2) | (FuncKind::Sinh, -2) => {
            neg(Expr::func(FuncKind::Coth, vec![arg.clone()]))
        }
        _ => return Ok(None),
    };
    Ok(Some(Expr::mul(vec![Expr::pow(slope, Expr::int(-1)), raw])))
}
