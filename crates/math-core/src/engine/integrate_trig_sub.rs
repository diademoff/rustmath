//! Trigonometric substitutions for quadratic radicals.
//!
//! Recognizes `sqrt(q)`, `1/sqrt(q)`, `q^(-3/2)`, `q^(-2)` and
//! `u^2/sqrt(q)` where `q` is a quadratic in the integration variable with
//! rational coefficients. Completing the square reduces `q` to one of
//! `a^2 - u^2`, `u^2 + a^2` or `u^2 - a^2`; the closed forms below are
//! expressed directly in `u`, `sqrt(q)` and `a`.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{Int, NumError, Rat};
use crate::poly::unipoly::UniPoly;

/// Integrates a quadratic-radical form, or returns `None` when it does not apply.
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = parse(body, var) else {
        return Ok(None);
    };
    let Some(value) = closed_form(&form, var)? else {
        return Ok(None);
    };
    let mut factors = form.constant;
    factors.push(value);
    Ok(Some(canon(&Expr::mul(factors))?))
}

struct Form {
    q: Expr,
    power: Rat,
    u_squared: bool,
    constant: Vec<Expr>,
}

fn parse(body: &Expr, var: &SymbolId) -> Option<Form> {
    let mut constant = Vec::new();
    let mut power = None;
    let mut q = None;
    let mut u_squared = false;
    for item in flatten(body) {
        if item.free_symbols().contains(var) {
            if is_square_of_var(&item, var) && !u_squared {
                u_squared = true;
                continue;
            }
            if let Some((radicand, exponent)) = q_power(&item, var) {
                match (&q, &power) {
                    (None, None) => {
                        q = Some(radicand);
                        power = Some(exponent);
                    }
                    (Some(prev_q), Some(prev_p)) if *prev_q == radicand => {
                        power = Some(prev_p.checked_add(&exponent).ok()?);
                    }
                    _ => return None,
                }
                continue;
            }
            return None;
        }
        constant.push(item);
    }
    let (q, power) = (q?, power?);
    if u_squared && power != half_negative() {
        return None;
    }
    Some(Form {
        q,
        power,
        u_squared,
        constant,
    })
}

fn flatten(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Mul(items) => items.iter().flat_map(flatten).collect(),
        other => vec![other.clone()],
    }
}

fn is_square_of_var(expr: &Expr, var: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Pow(base, exponent)
            if base.as_ref() == &Expr::Symbol(var.clone())
                && exponent.as_ref() == &Expr::int(2)
    )
}

/// Returns the quadratic radicand and its rational exponent, if the factor fits.
fn q_power(expr: &Expr, var: &SymbolId) -> Option<(Expr, Rat)> {
    if is_quadratic(expr, var) {
        return Some((expr.clone(), Rat::one()));
    }
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [radicand] = args.as_slice()
        && is_quadratic(radicand, var)
    {
        return Some((radicand.clone(), half()));
    }
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    let (radicand, inner) = q_power(base, var)?;
    Some((radicand, inner.checked_mul(&rational(exponent)?).ok()?))
}

fn is_quadratic(expr: &Expr, var: &SymbolId) -> bool {
    UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|poly| poly.degree() == Some(2))
}

fn rational(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Family {
    Minus,
    Plus,
    Difference,
}

#[derive(Clone, Copy, PartialEq)]
enum Shape {
    SquareRoot,
    InverseRoot,
    InverseThreeHalves,
    InverseSquare,
    NumeratorSquare,
}

struct Completed {
    family: Family,
    shift: Rat,
    k0: Rat,
    a_sq: Rat,
    s: Expr,
    s_sq: Rat,
    alpha: Rat,
}

fn complete(q: &Expr, var: &SymbolId) -> Result<Option<Completed>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(q, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(2) {
        return Ok(None);
    }
    let alpha = poly.coeff(2);
    let beta = poly.coeff(1);
    let gamma = poly.coeff(0);
    if alpha.is_zero() {
        return Ok(None);
    }
    let two_alpha = Rat::from_i64(2).checked_mul(&alpha).map_err(num)?;
    let shift = beta.checked_div(&two_alpha).map_err(num)?.neg_val();
    let beta_sq = beta.checked_mul(&beta).map_err(num)?;
    let four_alpha = Rat::from_i64(4).checked_mul(&alpha).map_err(num)?;
    let k0 = gamma
        .checked_sub(&beta_sq.checked_div(&four_alpha).map_err(num)?)
        .map_err(num)?;
    if k0.is_zero() {
        return Ok(None);
    }
    let (family, a_sq) = if alpha.is_negative() {
        (
            Family::Minus,
            k0.checked_div(&alpha).map_err(num)?.neg_val(),
        )
    } else {
        let c = k0.checked_div(&alpha).map_err(num)?;
        if c.is_positive() {
            (Family::Plus, c)
        } else {
            (Family::Difference, c.neg_val())
        }
    };
    if !a_sq.is_positive() {
        return Ok(None);
    }
    let s_sq = if alpha.is_negative() {
        alpha.neg_val()
    } else {
        alpha.clone()
    };
    Ok(Some(Completed {
        family,
        shift,
        k0,
        a_sq,
        s: sqrt_expr(&s_sq),
        s_sq,
        alpha,
    }))
}

struct Pieces {
    u: Expr,
    q: Expr,
    sqrt_q: Expr,
    asin: Expr,
    atan: Expr,
    logarithm: Expr,
    log_abs: Expr,
    sqrt_term: Expr,
    a2: Expr,
    a2_half: Rat,
    u_over_s: Expr,
    half_over_s_sq: Rat,
    half_over_alpha: Rat,
    s_fourth: Expr,
    a_cubed: Expr,
}

fn closed_form(form: &Form, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(c) = complete(&form.q, var)? else {
        return Ok(None);
    };
    let Some(shape) = shape_of(form) else {
        return Ok(None);
    };
    if shape == Shape::InverseSquare && c.family != Family::Plus {
        return Ok(None);
    }
    let u = Expr::add(vec![
        Expr::Symbol(var.clone()),
        rat_to_expr(&c.shift.neg_val()),
    ]);
    let sqrt_q = Expr::func(FuncKind::Sqrt, vec![form.q.clone()]);
    let a = sqrt_expr(&c.a_sq);
    let argument = divide(u.clone(), a.clone());
    let logarithm = Expr::ln(add(vec![mul(vec![c.s.clone(), u.clone()]), sqrt_q.clone()]));
    let log_abs = Expr::ln(Expr::func(
        FuncKind::Abs,
        vec![add(vec![mul(vec![c.s.clone(), u.clone()]), sqrt_q.clone()])],
    ));
    let pieces = Pieces {
        asin: Expr::func(FuncKind::Asin, vec![argument.clone()]),
        atan: Expr::func(FuncKind::Atan, vec![argument]),
        sqrt_term: scale(mul(vec![u.clone(), sqrt_q.clone()]), &half()),
        a2: rat_to_expr(&c.a_sq),
        a2_half: scale_rat(&c.a_sq, &half()),
        u_over_s: divide(u.clone(), mul(vec![rat_to_expr(&c.k0), sqrt_q.clone()])),
        half_over_s_sq: half().checked_div(&c.s_sq).map_err(num)?,
        half_over_alpha: half().checked_div(&c.alpha).map_err(num)?,
        s_fourth: rat_to_expr(&c.s_sq.checked_mul(&c.s_sq).map_err(num)?),
        a_cubed: Expr::pow(a, Expr::int(3)),
        u,
        q: form.q.clone(),
        sqrt_q,
        logarithm,
        log_abs,
    };
    let base = value_for(&c, shape, &pieces);
    if shape == Shape::NumeratorSquare && !c.shift.is_zero() {
        // x = u + shift => x^2 / sqrt(q) = u^2/sqrt(q) + (2*shift*u)/sqrt(q) + shift^2/sqrt(q).
        let linear_coeff = Rat::from_i64(2)
            .checked_mul(&c.shift)
            .map_err(num)?
            .checked_div(&c.alpha)
            .map_err(num)?;
        let linear_term = scale(pieces.sqrt_q.clone(), &linear_coeff);
        let shift_sq = c.shift.checked_mul(&c.shift).map_err(num)?;
        let const_term = scale(value_for(&c, Shape::InverseRoot, &pieces), &shift_sq);
        return Ok(Some(add(vec![base, linear_term, const_term])));
    }
    Ok(Some(base))
}

#[allow(clippy::too_many_lines)]
fn value_for(c: &Completed, shape: Shape, pieces: &Pieces) -> Expr {
    let Pieces {
        u,
        q,
        sqrt_q,
        asin,
        atan,
        logarithm,
        log_abs,
        sqrt_term,
        a2,
        a2_half,
        u_over_s,
        half_over_s_sq,
        half_over_alpha,
        s_fourth,
        a_cubed,
    } = pieces;
    match (c.family, shape) {
        (Family::Minus, Shape::SquareRoot) => add(vec![
            sqrt_term.clone(),
            scale(mul(vec![a2.clone(), c.s.clone(), asin.clone()]), &half()),
        ]),
        (Family::Minus, Shape::InverseRoot) => divide(asin.clone(), c.s.clone()),
        (Family::Minus, Shape::InverseThreeHalves) => u_over_s.clone(),
        (Family::Minus, Shape::NumeratorSquare) => add(vec![
            scale(
                mul(vec![u.clone(), sqrt_q.clone()]),
                &half_over_s_sq.neg_val(),
            ),
            divide(scale(asin.clone(), a2_half), c.s.clone()),
        ]),
        (Family::Plus, Shape::SquareRoot) => add(vec![
            sqrt_term.clone(),
            scale(
                mul(vec![a2.clone(), c.s.clone(), logarithm.clone()]),
                &half(),
            ),
        ]),
        (Family::Plus, Shape::InverseRoot) => divide(logarithm.clone(), c.s.clone()),
        (Family::Plus, Shape::InverseThreeHalves) => u_over_s.clone(),
        (Family::Plus, Shape::InverseSquare) => add(vec![
            scale(
                divide(
                    u.clone(),
                    mul(vec![q.clone(), a2.clone(), rat_to_expr(&c.s_sq)]),
                ),
                &half(),
            ),
            scale(
                divide(atan.clone(), mul(vec![a_cubed.clone(), s_fourth.clone()])),
                &half(),
            ),
        ]),
        (Family::Plus, Shape::NumeratorSquare) => add(vec![
            scale(mul(vec![u.clone(), sqrt_q.clone()]), half_over_alpha),
            neg(divide(scale(logarithm.clone(), a2_half), c.s.clone())),
        ]),
        (Family::Difference, Shape::SquareRoot) => add(vec![
            sqrt_term.clone(),
            neg(scale(
                mul(vec![a2.clone(), c.s.clone(), log_abs.clone()]),
                &half(),
            )),
        ]),
        (Family::Difference, Shape::InverseRoot) => divide(log_abs.clone(), c.s.clone()),
        (Family::Difference, Shape::InverseThreeHalves) => u_over_s.clone(),
        (Family::Difference, Shape::NumeratorSquare) => add(vec![
            scale(mul(vec![u.clone(), sqrt_q.clone()]), half_over_alpha),
            divide(scale(log_abs.clone(), a2_half), c.s.clone()),
        ]),
        _ => Expr::int(0),
    }
}

fn shape_of(form: &Form) -> Option<Shape> {
    if form.u_squared {
        Some(Shape::NumeratorSquare)
    } else if form.power == half() {
        Some(Shape::SquareRoot)
    } else if form.power == half_negative() {
        Some(Shape::InverseRoot)
    } else if form.power == minus_three_halves() {
        Some(Shape::InverseThreeHalves)
    } else if form.power == minus_two() {
        Some(Shape::InverseSquare)
    } else {
        None
    }
}

fn sqrt_expr(value: &Rat) -> Expr {
    match value.checked_exact_sqrt().ok().flatten() {
        Some(root) => rat_to_expr(&root),
        None => Expr::func(FuncKind::Sqrt, vec![rat_to_expr(value)]),
    }
}

fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}

fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}

fn divide(numerator: Expr, denominator: Expr) -> Expr {
    Expr::mul(vec![numerator, Expr::pow(denominator, Expr::int(-1))])
}

fn scale(value: Expr, factor: &Rat) -> Expr {
    Expr::mul(vec![rat_to_expr(factor), value])
}

fn neg(value: Expr) -> Expr {
    scale(value, &Rat::from_i64(-1))
}

fn scale_rat(left: &Rat, right: &Rat) -> Rat {
    left.checked_mul(right).unwrap_or_else(|_| Rat::zero())
}

fn half() -> Rat {
    Rat::new(Int::from_i64(1), Int::from_i64(2)).unwrap_or_else(|_| Rat::zero())
}

fn half_negative() -> Rat {
    Rat::new(Int::from_i64(-1), Int::from_i64(2)).unwrap_or_else(|_| Rat::zero())
}

fn minus_three_halves() -> Rat {
    Rat::new(Int::from_i64(-3), Int::from_i64(2)).unwrap_or_else(|_| Rat::zero())
}

fn minus_two() -> Rat {
    Rat::from_i64(-2)
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
