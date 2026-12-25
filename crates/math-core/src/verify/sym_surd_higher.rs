//! Independent TCB verification for quadratic pole-exclusion certificates and
//! higher-degree parametric root certificates over `Q(params)[x]`.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Domain, Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::param_partition::problem_intrinsic_domain;
use super::sym_surd::{Sign, SymQuadSurd, poly_of};
use super::sym_surd_check::{discriminant, nonzero, residual_at, sign_of, sym_of};

/// Certifies that the unique Vieta partner `r_drop = -b/a - kept` of a simple root
/// of `a*x^2 + b*x + c = 0` hits an intrinsic denominator pole of `problem`.
pub(super) fn partner_hits_pole(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    a: &MultiPoly,
    b: &MultiPoly,
    kept: &SymQuadSurd,
    zeros: &[MultiPoly],
) -> bool {
    let Ok(neg_b_over_a) = sym_of(b)
        .checked_neg()
        .and_then(|v| v.checked_div(&sym_of(a)))
    else {
        return false;
    };
    let Ok(partner) = neg_b_over_a.checked_sub(kept) else {
        return false;
    };
    surd_hits_intrinsic_pole(problem, domain, var, &partner, zeros)
}

/// Certifies `NoSolution` on a degree-2 rational equation when all roots of the
/// cleared numerator hit intrinsic denominator poles of `problem`.
pub(super) fn quadratic_roots_hit_poles(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    zeros: &[MultiPoly],
) -> bool {
    if !nonzero(domain, a) {
        return false;
    }
    let Ok(disc) = discriminant(a, b, c) else {
        return false;
    };
    if sign_of(domain, &disc) == Some(Sign::Zero) {
        let two_a = sym_of(a).checked_mul(&sym_of(&MultiPoly::constant(Rat::from_i64(2))));
        let double = two_a
            .ok()
            .and_then(|d| sym_of(b).checked_neg().and_then(|v| v.checked_div(&d)).ok());
        return double.is_some_and(|r| surd_hits_intrinsic_pole(problem, domain, var, &r, zeros));
    }
    let intrinsic = problem_intrinsic_domain(problem, domain.base_set);
    let mut coeffs = std::collections::BTreeMap::new();
    coeffs.insert(2, a.clone());
    coeffs.insert(1, b.clone());
    coeffs.insert(0, c.clone());
    for constraint in &intrinsic.constraints {
        let Constraint::NonZero(guard) = constraint else {
            continue;
        };
        if guard.free_symbols().contains(var)
            && guard_covers_quadratic_roots(problem, domain, var, guard, a, b, c, &coeffs, zeros)
        {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn guard_covers_quadratic_roots(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    guard: &Expr,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    coeffs: &std::collections::BTreeMap<u32, MultiPoly>,
    zeros: &[MultiPoly],
) -> bool {
    let Some(gpoly) = poly_of(guard) else {
        return false;
    };
    let gmap = gpoly.coeffs_in(var);
    let gdeg = gmap.keys().next_back().copied().unwrap_or(0);
    if gdeg == 1 {
        let gp = gmap.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
        let gq = gmap.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        if !nonzero(domain, &gp) {
            return false;
        }
        let Ok(r1) = sym_of(&gq)
            .checked_neg()
            .and_then(|v| v.checked_div(&sym_of(&gp)))
        else {
            return false;
        };
        return residual_at(coeffs, &r1)
            .ok()
            .is_some_and(|res| res.is_zero_mod(zeros).unwrap_or(false))
            && partner_hits_pole(problem, domain, var, a, b, &r1, zeros);
    }
    if gdeg == 2 {
        let ga = gmap.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
        let gb = gmap.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
        let gc = gmap.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        return nonzero(domain, &ga)
            && cross_zero_mod(a, &gb, &ga, b, zeros)
            && cross_zero_mod(a, &gc, &ga, c, zeros);
    }
    false
}

fn cross_zero_mod(
    x: &MultiPoly,
    y: &MultiPoly,
    u: &MultiPoly,
    v: &MultiPoly,
    zeros: &[MultiPoly],
) -> bool {
    let Ok(lhs) = x.checked_mul(y) else {
        return false;
    };
    let Ok(rhs) = u.checked_mul(v) else {
        return false;
    };
    let Ok(diff) = lhs.checked_sub(&rhs) else {
        return false;
    };
    super::zero_simplify::poly_zero_mod(&diff, zeros)
}

fn surd_hits_intrinsic_pole(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    point: &SymQuadSurd,
    zeros: &[MultiPoly],
) -> bool {
    let intrinsic = problem_intrinsic_domain(problem, domain.base_set);
    intrinsic.constraints.iter().any(|constraint| {
        let Constraint::NonZero(guard) = constraint else {
            return false;
        };
        if !guard.free_symbols().contains(var) {
            return false;
        }
        let Some(gpoly) = poly_of(guard) else {
            return false;
        };
        let gcoeffs = gpoly.coeffs_in(var);
        residual_at(&gcoeffs, point).ok().is_some_and(|val| {
            nonzero(domain, val.den()) && val.is_zero_mod(zeros).unwrap_or(false)
        })
    })
}

pub(super) fn has_negative_radicand(expr: &Expr, domain: &Domain) -> bool {
    let negative = |radicand: &Expr| {
        super::sym_surd::sqrt_parts(radicand)
            .is_some_and(|(rad, _)| sign_of(domain, &rad) == Some(Sign::Negative))
    };
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            negative(&args[0]) || args.iter().any(|arg| has_negative_radicand(arg, domain))
        }
        Expr::Pow(base, exponent) => {
            let half = matches!(exponent.as_ref(), Expr::Rat(value)
                if value.numer() == Int::one() && value.denom() == Int::from_i64(2));
            (half && negative(base))
                || has_negative_radicand(base, domain)
                || has_negative_radicand(exponent, domain)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| has_negative_radicand(item, domain))
        }
        Expr::Rel(_, left, right) => {
            has_negative_radicand(left, domain) || has_negative_radicand(right, domain)
        }
        _ => false,
    }
}

/// Strictly positive or negative over `R` when every term has all-even exponents
/// and uniform sign, and either a nonzero constant term exists (`a^2 + 1 > 0`)
/// or some domain `NonZero` constraint vanishes if all those variables are zero
/// (e.g. `m^2 + n^2 > 0` under `m^2 - n^2 != 0`).
pub(super) fn definite_even_sign(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    let (mut has_const, mut all_pos, mut all_neg) = (false, true, true);
    let mut even_vars = std::collections::BTreeSet::new();
    for (monomial, coeff) in poly.terms() {
        if coeff.is_zero() {
            continue;
        }
        if monomial.values().any(|exp| *exp % 2 != 0) {
            return None;
        }
        if monomial.is_empty() {
            has_const = true;
        } else if monomial.len() == 1
            && let Some(sym) = monomial.keys().next()
        {
            even_vars.insert(sym.clone());
        }
        if coeff.is_positive() {
            all_neg = false;
        } else {
            all_pos = false;
        }
    }
    if !(all_pos || all_neg) {
        return None;
    }
    let guaranteed_nonzero = has_const
        || (!even_vars.is_empty()
            && domain.constraints.iter().any(|c| match c {
                Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
                    poly_of(e).is_some_and(|g| {
                        !g.is_zero()
                            && g.terms()
                                .keys()
                                .all(|m| m.keys().any(|s| even_vars.contains(s)))
                    })
                }
                _ => false,
            }));
    if !guaranteed_nonzero {
        return None;
    }
    Some(if all_pos {
        Sign::Positive
    } else {
        Sign::Negative
    })
}

fn split_const_part(poly: &MultiPoly) -> Option<(Rat, MultiPoly)> {
    let c = poly
        .terms()
        .get(&std::collections::BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let non_const = poly.checked_sub(&MultiPoly::constant(c.clone())).ok()?;
    (!non_const.is_zero()).then_some((c, non_const))
}

/// Derives the sign of `poly` when `poly = k * known + c` with matching sign of `k * known` and `c`.
pub(super) fn shifted_sign(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    let (c_poly, non_const_poly) = split_const_part(poly)?;
    for constraint in &domain.constraints {
        let (expr, base_sign) = match constraint {
            Constraint::Positive(e) => (e, Sign::Positive),
            Constraint::Negative(e) => (e, Sign::Negative),
            Constraint::NonNegative(e) => (e, Sign::NonNegative),
            _ => continue,
        };
        let Some((c_known, non_const_known)) = poly_of(expr).and_then(|k| split_const_part(&k))
        else {
            continue;
        };
        let Ok(Some(q)) = non_const_poly.exact_div_by(&non_const_known) else {
            continue;
        };
        let Some(scale) = q.as_constant().filter(|s| !s.is_zero()) else {
            continue;
        };
        let Ok(delta) = scale
            .checked_mul(&c_known)
            .and_then(|s| c_poly.checked_sub(&s))
        else {
            continue;
        };
        let eff = if scale.is_negative() {
            super::sym_surd::negate(base_sign)
        } else {
            base_sign
        };
        match eff {
            Sign::Positive if !delta.is_negative() => return Some(Sign::Positive),
            Sign::NonNegative if delta.is_positive() => return Some(Sign::Positive),
            Sign::Negative if !delta.is_positive() => return Some(Sign::Negative),
            Sign::NonPositive if delta.is_negative() => return Some(Sign::Negative),
            _ => {}
        }
    }
    None
}

/// Derives the sign of `c2*p^2 + c1*p + c0 = c2*(p + r)^2` when `2*c2*p + c1` has known nonzero sign.
fn square_shifted_sign(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    let syms = poly.to_expr().free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let sym = syms.into_iter().next()?;
    let coeffs = poly.coeffs_in(&sym);
    if coeffs.keys().next_back().copied() != Some(2) {
        return None;
    }
    let c2 = coeffs.get(&2)?.as_constant()?.clone();
    let c1 = coeffs
        .get(&1)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let c0 = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let four_ac = Rat::from_i64(4)
        .checked_mul(&c2)
        .ok()?
        .checked_mul(&c0)
        .ok()?;
    if c1.checked_mul(&c1).ok()? != four_ac {
        return None;
    }
    let two_c2 = Rat::from_i64(2).checked_mul(&c2).ok()?;
    let lin_expr = Expr::add(vec![
        Expr::mul(vec![Expr::Rat(two_c2), Expr::Symbol(sym)]),
        Expr::Rat(c1),
    ]);
    let lin = poly_of(&lin_expr)?;
    match shifted_sign(domain, &lin) {
        Some(Sign::Positive | Sign::Negative | Sign::NonZero) => Some(if c2.is_positive() {
            Sign::Positive
        } else {
            Sign::Negative
        }),
        _ => None,
    }
}

/// Derives the sign of `poly` when it factors as a product of constant/known-sign domain factors.
pub(super) fn product_sign(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    if let Some(s) = shifted_sign(domain, poly).or_else(|| square_shifted_sign(domain, poly)) {
        return Some(s);
    }
    let mut rem = poly.clone();
    let mut neg = false;
    let known: Vec<(MultiPoly, Sign)> = domain
        .constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::Positive(e) => Some((poly_of(e)?, Sign::Positive)),
            Constraint::Negative(e) => Some((poly_of(e)?, Sign::Negative)),
            Constraint::NonZero(e) => {
                let p = poly_of(e)?;
                let sq = p.checked_mul(&p).ok()?;
                Some((sq, Sign::Positive))
            }
            _ => None,
        })
        .filter(|(p, _)| !p.is_zero() && p.as_constant().is_none())
        .collect();
    for _ in 0..8 {
        if let Some(c) = rem.as_constant() {
            if c.is_zero() {
                return Some(Sign::Zero);
            }
            let is_neg = neg ^ c.is_negative();
            return Some(if is_neg {
                Sign::Negative
            } else {
                Sign::Positive
            });
        }
        if let Some(s @ (Sign::Positive | Sign::Negative)) = shifted_sign(domain, &rem) {
            let is_neg = neg ^ (s == Sign::Negative);
            return Some(if is_neg {
                Sign::Negative
            } else {
                Sign::Positive
            });
        }
        let (q, s) = known
            .iter()
            .find_map(|(k, s)| rem.exact_div_by(k).ok().flatten().map(|q| (q, *s)))?;
        if s == Sign::Negative {
            neg = !neg;
        }
        rem = q;
    }
    None
}

/// Returns pole-cancelled numerator coefficients in `var` for a rational equation `left = right`.
/// Cancelling `gcd(N, D)` is sound on the intrinsic domain where `D != 0`.
pub(super) fn reduced_rational_coeffs(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<std::collections::BTreeMap<u32, MultiPoly>> {
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let (mut numer, denom) = crate::poly::rational::extract_multivar_rational(&diff).ok()??;
    if denom != MultiPoly::one()
        && !numer.is_zero()
        && let Ok((_, np)) = numer.primitive_canonical()
        && let Ok((_, dp)) = denom.primitive_canonical()
        && let Ok(g) = crate::poly::mgcd::poly_gcd_pair(&np, &dp)
        && !g.is_zero()
        && g.as_constant().is_none()
        && let Ok(Some(nq)) = numer.exact_div_by(&g)
    {
        numer = nq;
    }
    Some(numer.coeffs_in(var))
}

/// True when `expr` contains a negative integer power depending on `var`.
pub(super) fn has_var_denominator(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            (matches!(exp.as_ref(), Expr::Int(v) if v.is_negative())
                && base.free_symbols().contains(var))
                || has_var_denominator(base, var)
                || has_var_denominator(exp, var)
        }
        other => other.any_child(|c| has_var_denominator(c, var)),
    }
}
