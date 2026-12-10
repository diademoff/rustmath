//! Extended logarithmic equation solvers: linear log-difference and quadratic-in-log forms.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, Root, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::UniPoly;

use super::alg_eq::{self, equation_parts};
use super::poly_extract;
use super::transcendental_eq::{TransSolution, const_rational, is_valid_base, linear_target_root};

/// Solves `log_b(p1*x + q1) - log_b(p2*x + q2) = k` with exact real-domain filtering.
pub(super) fn diff_linear_log_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((base, arg1, arg2, k_rat)) = parse_diff_log(problem)? else {
        return Ok(None);
    };
    let (Some((p1, q1)), Some((p2, q2))) = (linear_rat(&arg1, var)?, linear_rat(&arg2, var)?)
    else {
        return Ok(None);
    };
    let Some((t_lo, t_hi)) = exp_rat_bounds(&base, &k_rat) else {
        return Ok(None);
    };
    let denom_sign = shifted_sign(&p1, &p2, &t_lo, &t_hi);
    let det = p1
        .checked_mul(&q2)
        .and_then(|lhs| p2.checked_mul(&q1).and_then(|rhs| lhs.checked_sub(&rhs)))
        .map_err(poly_extract::num_error)?;
    let Some(denom_ord) = denom_sign else {
        return Ok(None);
    };
    if denom_ord == Ordering::Equal {
        return Ok((!det.is_zero()).then_some(TransSolution::NoSolution));
    }
    if det.is_zero() || (det.is_positive() != (denom_ord == Ordering::Greater)) {
        return Ok(Some(TransSolution::NoSolution));
    }
    let target = canon(&Expr::pow(base, rat_expr(&k_rat)))?;
    let numer = Expr::add(vec![
        Expr::mul(vec![rat_expr(&q2), target.clone()]),
        rat_expr(&q1.neg_val()),
    ]);
    let denom = Expr::add(vec![
        rat_expr(&p1),
        Expr::mul(vec![rat_expr(&p2.neg_val()), target]),
    ]);
    let root = canon(&Expr::mul(vec![numer, Expr::pow(denom, Expr::int(-1))]))?;
    Ok(Some(TransSolution::Roots {
        kept: vec![Root {
            expr: root,
            multiplicity: 1,
        }],
        discarded: Vec::new(),
    }))
}

struct QuadLogForm {
    base: Expr,
    arg: Expr,
    a: Rat,
    b: Rat,
    c: Rat,
}

/// Solves `A * log_b(u)^2 + B * log_b(u) + C = 0` for linear `u = p*x + q`.
pub(super) fn quadratic_log_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some(QuadLogForm { base, arg, a, b, c }) = parse_quadratic_log(problem)? else {
        return Ok(None);
    };
    let poly = UniPoly::from_coeffs(vec![c, b, a])?;
    let extraction = alg_eq::real_roots(&poly)?;
    if extraction.unresolved_real {
        return Ok(None);
    }
    if extraction.roots.is_empty() {
        return Ok(Some(TransSolution::NoSolution));
    }
    let mut kept = Vec::new();
    for (t_expr, multiplicity) in extraction.roots {
        let target = canon(&Expr::pow(base.clone(), t_expr))?;
        let Some(root) = linear_target_root(&arg, &target, var)? else {
            return Ok(None);
        };
        kept.push(Root {
            expr: root,
            multiplicity,
        });
    }
    Ok(Some(TransSolution::Roots {
        kept,
        discarded: Vec::new(),
    }))
}

/// Solves `a*x^2 + b*x + c = b^k` when `b^k` is a symbolic positive constant (e.g. `e^k`).
pub(super) fn quad_target_roots(
    arg: &Expr,
    target: &Expr,
    base: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((a, b, c)) = quad_rat(arg, var)? else {
        return Ok(None);
    };
    let Some(k_rat) = const_rational(&canon(rhs)?) else {
        return Ok(None);
    };
    let Some((t_lo, t_hi)) = exp_rat_bounds(base, &k_rat) else {
        return Ok(None);
    };
    let (four_a, disc_const, d_lo, d_hi) = quad_disc_bounds(&a, &b, &c, &t_lo, &t_hi)?;
    if d_hi.is_negative() {
        return Ok(Some(TransSolution::NoSolution));
    }
    if !d_lo.is_positive() {
        return Ok(None);
    }
    let disc = canon(&Expr::add(vec![
        rat_expr(&disc_const),
        Expr::mul(vec![rat_expr(&four_a), target.clone()]),
    ]))?;
    let two_a = Rat::from_i64(2)
        .checked_mul(&a)
        .map_err(poly_extract::num_error)?;
    let inv_2a = Rat::one()
        .checked_div(&two_a)
        .map_err(poly_extract::num_error)?;
    let neg_b = b.neg_val();
    let sqrt_d = Expr::func(FuncKind::Sqrt, vec![disc]);
    let r1 = canon(&Expr::mul(vec![
        rat_expr(&inv_2a),
        Expr::add(vec![
            rat_expr(&neg_b),
            Expr::mul(vec![Expr::int(-1), sqrt_d.clone()]),
        ]),
    ]))?;
    let r2 = canon(&Expr::mul(vec![
        rat_expr(&inv_2a),
        Expr::add(vec![rat_expr(&neg_b), sqrt_d]),
    ]))?;
    Ok(Some(TransSolution::Roots {
        kept: vec![
            Root {
                expr: r1,
                multiplicity: 1,
            },
            Root {
                expr: r2,
                multiplicity: 1,
            },
        ],
        discarded: Vec::new(),
    }))
}

fn quad_disc_bounds(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    t_lo: &Rat,
    t_hi: &Rat,
) -> Result<(Rat, Rat, Rat, Rat), Unsupported> {
    let four_a = Rat::from_i64(4)
        .checked_mul(a)
        .map_err(poly_extract::num_error)?;
    let disc_const = b
        .checked_mul(b)
        .and_then(|b2| four_a.checked_mul(c).and_then(|fac| b2.checked_sub(&fac)))
        .map_err(poly_extract::num_error)?;
    let (prod_lo, prod_hi) = if four_a.is_negative() {
        (
            four_a.checked_mul(t_hi).map_err(poly_extract::num_error)?,
            four_a.checked_mul(t_lo).map_err(poly_extract::num_error)?,
        )
    } else {
        (
            four_a.checked_mul(t_lo).map_err(poly_extract::num_error)?,
            four_a.checked_mul(t_hi).map_err(poly_extract::num_error)?,
        )
    };
    let d_lo = disc_const
        .checked_add(&prod_lo)
        .map_err(poly_extract::num_error)?;
    let d_hi = disc_const
        .checked_add(&prod_hi)
        .map_err(poly_extract::num_error)?;
    Ok((four_a, disc_const, d_lo, d_hi))
}

fn quad_rat(expr: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat, Rat)>, Unsupported> {
    let Some(coeffs) = poly_extract::expression_coefficients(expr, var)? else {
        return Ok(None);
    };
    if coeffs.keys().copied().max() != Some(2) {
        return Ok(None);
    }
    let a = coeffs.get(&2).cloned().unwrap_or_else(Rat::zero);
    let b = coeffs.get(&1).cloned().unwrap_or_else(Rat::zero);
    let c = coeffs.get(&0).cloned().unwrap_or_else(Rat::zero);
    Ok((!a.is_zero()).then_some((a, b, c)))
}

fn parse_quadratic_log(problem: &Expr) -> Result<Option<QuadLogForm>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = crate::canon::canon_expand(&residual)?;
    let mut terms = Vec::new();
    flatten_add(&expanded, &mut terms);
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    let mut log_spec: Option<(Expr, Expr)> = None;
    for term in terms {
        if let Some(val) = const_rational(&canon(term)?) {
            c = c.checked_add(&val).map_err(poly_extract::num_error)?;
            continue;
        }
        let Some((coeff, deg, base, arg)) = log_power_term(term)? else {
            return Ok(None);
        };
        if !is_valid_base(&base) {
            return Ok(None);
        }
        if let Some((eb, ea)) = &log_spec {
            if *eb != base || *ea != arg {
                return Ok(None);
            }
        } else {
            log_spec = Some((base, arg));
        }
        if deg == 2 {
            a = a.checked_add(&coeff).map_err(poly_extract::num_error)?;
        } else {
            b = b.checked_add(&coeff).map_err(poly_extract::num_error)?;
        }
    }
    let Some((base, arg)) = log_spec else {
        return Ok(None);
    };
    Ok((!a.is_zero()).then_some(QuadLogForm { base, arg, a, b, c }))
}

pub(super) fn merge_const_rhs(l_consts: Vec<Expr>, r_consts: Vec<Expr>) -> Expr {
    let mut terms = r_consts;
    for item in l_consts {
        terms.push(Expr::mul(vec![Expr::int(-1), item]));
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

fn parse_diff_log(problem: &Expr) -> Result<Option<(Expr, Expr, Expr, Rat)>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (mut l_terms, mut r_terms) = (Vec::new(), Vec::new());
    flatten_add(left, &mut l_terms);
    flatten_add(right, &mut r_terms);
    let mut pos: Option<(Expr, Expr)> = None;
    let mut neg: Option<(Expr, Expr)> = None;
    let mut k_rat = Rat::zero();
    for (term, sign) in l_terms
        .into_iter()
        .map(|t| (t, 1i64))
        .chain(r_terms.into_iter().map(|t| (t, -1i64)))
    {
        if term.free_symbols().is_empty() {
            let Some(val) = const_rational(&canon(term)?) else {
                return Ok(None);
            };
            let delta = if sign > 0 { val.neg_val() } else { val };
            k_rat = k_rat.checked_add(&delta).map_err(poly_extract::num_error)?;
            continue;
        }
        let Some((coeff, 1, base, arg)) = log_power_term(term)? else {
            return Ok(None);
        };
        if !is_valid_base(&base) {
            return Ok(None);
        }
        let eff = if sign > 0 { coeff } else { coeff.neg_val() };
        if eff.is_one() && pos.is_none() {
            pos = Some((base, arg));
        } else if eff.neg_val().is_one() && neg.is_none() {
            neg = Some((base, arg));
        } else {
            return Ok(None);
        }
    }
    let (Some((b1, arg1)), Some((b2, arg2))) = (pos, neg) else {
        return Ok(None);
    };
    if b1 != b2 {
        return Ok(None);
    }
    Ok(Some((b1, arg1, arg2, k_rat)))
}

fn log_power_term(expr: &Expr) -> Result<Option<(Rat, u8, Expr, Expr)>, Unsupported> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut found: Option<(u8, Expr, Expr)> = None;
    for factor in factors {
        if let Some(val) = const_rational(&canon(factor)?) {
            coeff = coeff.checked_mul(&val).map_err(poly_extract::num_error)?;
            continue;
        }
        let (deg, base, arg) = if let Some((b, a)) = log_parts(factor) {
            (1u8, b, a)
        } else if let Expr::Pow(inner, exp) = factor
            && exp.as_ref() == &Expr::int(2)
            && let Some((b, a)) = log_parts(inner)
        {
            (2u8, b, a)
        } else {
            return Ok(None);
        };
        match &mut found {
            None => found = Some((deg, base, arg)),
            Some((d, eb, ea)) if *d == 1 && deg == 1 && *eb == base && *ea == arg => *d = 2,
            _ => return Ok(None),
        }
    }
    Ok(found.and_then(|(deg, base, arg)| (!coeff.is_zero()).then_some((coeff, deg, base, arg))))
}

fn log_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((Expr::constant(MathConst::E), args[0].clone()))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((Expr::int(10), args[0].clone()))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((args[1].clone(), args[0].clone()))
        }
        _ => None,
    }
}

fn linear_rat(expr: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(coeffs) = poly_extract::expression_coefficients(expr, var)? else {
        return Ok(None);
    };
    if coeffs.keys().any(|d| *d > 1) {
        return Ok(None);
    }
    let p = coeffs.get(&1).cloned().unwrap_or_else(Rat::zero);
    let q = coeffs.get(&0).cloned().unwrap_or_else(Rat::zero);
    Ok((!p.is_zero()).then_some((p, q)))
}

fn exp_rat_bounds(base: &Expr, k: &Rat) -> Option<(Rat, Rat)> {
    if !k.is_integer() {
        return None;
    }
    let exp = i32::try_from(k.numer().to_i64()?).ok()?;
    if exp.unsigned_abs() > 16 {
        return None;
    }
    if let Some(b) = const_rational(base) {
        let val = b.checked_pow(exp).ok()?;
        return Some((val.clone(), val));
    }
    if matches!(base, Expr::Const(MathConst::E)) {
        let lo = Rat::new(Int::from_i64(2_718_281_828), Int::from_i64(1_000_000_000)).ok()?;
        let hi = Rat::new(Int::from_i64(2_718_281_829), Int::from_i64(1_000_000_000)).ok()?;
        if exp >= 0 {
            return Some((lo.checked_pow(exp).ok()?, hi.checked_pow(exp).ok()?));
        }
        return Some((hi.checked_pow(exp).ok()?, lo.checked_pow(exp).ok()?));
    }
    None
}

fn shifted_sign(p1: &Rat, p2: &Rat, t_lo: &Rat, t_hi: &Rat) -> Option<Ordering> {
    let (prod_lo, prod_hi) = if p2.is_negative() {
        (p2.checked_mul(t_hi).ok()?, p2.checked_mul(t_lo).ok()?)
    } else {
        (p2.checked_mul(t_lo).ok()?, p2.checked_mul(t_hi).ok()?)
    };
    if p1 > &prod_hi {
        Some(Ordering::Greater)
    } else if p1 < &prod_lo {
        Some(Ordering::Less)
    } else if prod_lo == prod_hi && p1 == &prod_lo {
        Some(Ordering::Equal)
    } else {
        None
    }
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

pub(super) fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out);
            }
        }
        other => out.push(other),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul(item, out);
            }
        }
        other => out.push(other),
    }
}
