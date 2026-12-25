//! Exact sparse multivariate polynomials over `Rat`.
//!
//! Terms map exponents to coefficients; mutations are budget-checked.
use super::lcm;
use crate::ast::{Expr, MAX_EXPR_NODES, SymbolId, Unsupported};
use crate::canon::eval::{as_int, rat_to_expr, to_unsupported};
use crate::num::{Int, Rat};
use std::collections::BTreeMap;
/// A monomial: variable names mapped to positive exponents.
pub type Monomial = BTreeMap<SymbolId, u32>;
/// A sparse polynomial over the rationals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MultiPoly {
    terms: BTreeMap<Monomial, Rat>,
}
impl MultiPoly {
    /// Returns the zero polynomial.
    pub fn zero() -> Self {
        Self::default()
    }
    /// Returns the constant polynomial `1`.
    pub fn one() -> Self {
        Self::constant(Rat::one())
    }
    /// Returns the constant polynomial `value`.
    pub fn constant(value: Rat) -> Self {
        Self::from_terms(BTreeMap::from([(Monomial::new(), value)]))
            .unwrap_or_else(|_| Self::zero())
    }
    /// Returns the single variable `var`.
    pub fn var(var: SymbolId) -> Self {
        Self::from_terms(BTreeMap::from([(Monomial::from([(var, 1)]), Rat::one())]))
            .unwrap_or_else(|_| Self::zero())
    }
    /// Returns true for the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
    /// Returns the term map.
    pub fn terms(&self) -> &BTreeMap<Monomial, Rat> {
        &self.terms
    }
    /// Returns the rational value when this is a non-zero constant.
    pub fn as_constant(&self) -> Option<&Rat> {
        let constant = self.terms.get(&Monomial::new())?;
        (self.terms.len() == 1).then_some(constant)
    }
    /// Adds two polynomials.
    pub fn checked_add(&self, other: &Self) -> Result<Self, Unsupported> {
        self.combine(other, Rat::checked_add)
    }
    /// Subtracts two polynomials.
    pub fn checked_sub(&self, other: &Self) -> Result<Self, Unsupported> {
        self.combine(other, Rat::checked_sub)
    }
    /// Returns the additive inverse.
    pub fn checked_neg(&self) -> Result<Self, Unsupported> {
        let mut terms = BTreeMap::new();
        for (monomial, coeff) in &self.terms {
            terms.insert(monomial.clone(), coeff.neg_val());
        }
        Self::from_terms(terms)
    }
    /// Multiplies every coefficient by `scalar`.
    pub fn checked_scale(&self, scalar: &Rat) -> Result<Self, Unsupported> {
        let mut terms = BTreeMap::new();
        for (monomial, coeff) in &self.terms {
            let product = coeff.checked_mul(scalar).map_err(to_unsupported)?;
            terms.insert(monomial.clone(), product);
        }
        Self::from_terms(terms)
    }
    /// Multiplies two polynomials.
    pub fn checked_mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let mut terms = BTreeMap::new();
        for (left, left_coeff) in &self.terms {
            for (right, right_coeff) in &other.terms {
                let monomial = multiply_monomials(left, right)?;
                let product = left_coeff.checked_mul(right_coeff);
                let coeff = product.map_err(to_unsupported)?;
                let slot = terms.entry(monomial).or_insert_with(Rat::zero);
                let sum = slot.checked_add(&coeff).map_err(to_unsupported)?;
                *slot = sum;
                if terms.len() > MAX_EXPR_NODES {
                    return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
                }
            }
        }
        Self::from_terms(terms)
    }
    /// Returns the leading `(monomial, coeff)` under graded-lex monomial order.
    pub fn graded_leading_term(&self) -> Option<(&Monomial, &Rat)> {
        self.terms
            .iter()
            .max_by(|(l, _), (r, _)| cmp_monomial_graded(l, r))
    }
    /// Exact multivariate polynomial division via graded-lex leading-term elimination.
    pub fn exact_div(&self, divisor: &Self) -> Result<Option<Self>, Unsupported> {
        if divisor.is_zero() || self.is_zero() {
            return Ok(self.is_zero().then_some(Self::zero()));
        }
        let Some((d_mon, d_coeff)) = divisor.graded_leading_term() else {
            return Ok(None);
        };
        let mut rem = self.clone();
        let mut quot = Self::zero();
        for _ in 0..MAX_EXPR_NODES {
            let Some((r_mon, r_coeff)) = rem.graded_leading_term() else {
                return Ok((quot.checked_mul(divisor)? == *self).then_some(quot));
            };
            let Some(q_mon) = divide_monomials(r_mon, d_mon) else {
                return Ok(None);
            };
            let q_coeff = r_coeff.checked_div(d_coeff).map_err(to_unsupported)?;
            let term = Self::from_terms(BTreeMap::from([(q_mon, q_coeff)]))?;
            quot = quot.checked_add(&term)?;
            rem = rem.checked_sub(&term.checked_mul(divisor)?)?;
            if rem.terms.len() > MAX_EXPR_NODES {
                return Ok(None);
            }
        }
        Ok(None)
    }
    /// Raises the polynomial to a non-negative integer power.
    pub fn checked_pow(&self, exponent: u32) -> Result<Self, Unsupported> {
        let mut result = Self::one();
        let mut base = self.clone();
        let mut power = exponent;
        while power > 0 {
            if power & 1 == 1 {
                result = result.checked_mul(&base)?;
            }
            power >>= 1;
            if power > 0 {
                base = base.checked_mul(&base)?;
            }
        }
        Ok(result)
    }
    /// Evaluates the polynomial under a complete rational assignment.
    pub fn eval(&self, values: &BTreeMap<SymbolId, Rat>) -> Result<Rat, Unsupported> {
        let mut total = Rat::zero();
        for (monomial, coeff) in &self.terms {
            let mut term = coeff.clone();
            for (var, exponent) in monomial {
                let value = values.get(var);
                let value = value.ok_or(Unsupported::OutOfScope("unbound_symbol"))?;
                let power = i32::try_from(*exponent)
                    .map_err(|_| Unsupported::OutOfScope("monomial_exponent_overflow"))?;
                let powered = value.checked_pow(power).map_err(to_unsupported)?;
                term = term.checked_mul(&powered).map_err(to_unsupported)?;
            }
            total = total.checked_add(&term).map_err(to_unsupported)?;
        }
        Ok(total)
    }
    /// Replaces every occurrence of `var` with the polynomial `replacement`.
    pub fn substitute_var(&self, var: &SymbolId, replacement: &Self) -> Result<Self, Unsupported> {
        let mut total = Self::zero();
        for (monomial, coeff) in &self.terms {
            let exponent = monomial.get(var).copied().unwrap_or(0);
            let mut reduced = monomial.clone();
            reduced.remove(var);
            let mut term = Self::from_terms(BTreeMap::from([(reduced, coeff.clone())]))?;
            term = term.checked_mul(&replacement.checked_pow(exponent)?)?;
            total = total.checked_add(&term)?;
        }
        Ok(total)
    }
    /// Extracts a polynomial; `Ok(None)` for non-polynomial, `Err` on budget.
    pub fn from_expr(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        if expr.node_count() > MAX_EXPR_NODES {
            return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
        }
        parse_expr(expr)
    }
    /// Renders the polynomial as a canonical expression.
    pub fn to_expr(&self) -> Expr {
        if self.terms.is_empty() {
            return Expr::int(0);
        }
        let mut sum = Vec::with_capacity(self.terms.len());
        for (monomial, coeff) in &self.terms {
            let mut factors = Vec::new();
            if !(coeff.is_one() && !monomial.is_empty()) {
                factors.push(rat_to_expr(coeff));
            }
            for (var, exponent) in monomial {
                factors.push(match exponent {
                    1 => Expr::Symbol(var.clone()),
                    _ => Expr::pow(Expr::Symbol(var.clone()), Expr::int(i64::from(*exponent))),
                });
            }
            sum.push(match factors.len() {
                0 => Expr::int(1),
                1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(1)),
                _ => Expr::mul(factors),
            });
        }
        match sum.len() {
            1 => sum.into_iter().next().unwrap_or_else(|| Expr::int(0)),
            _ => Expr::add(sum),
        }
    }
    /// Returns the highest exponent of `var` (zero when absent).
    pub fn degree_in(&self, var: &SymbolId) -> u32 {
        let mut degree = 0;
        for monomial in self.terms.keys() {
            degree = degree.max(monomial.get(var).copied().unwrap_or(0));
        }
        degree
    }
    /// Groups terms by the exponent of `var`, dropping `var` from each group.
    pub fn coeffs_in(&self, var: &SymbolId) -> BTreeMap<u32, Self> {
        let mut groups: BTreeMap<u32, BTreeMap<Monomial, Rat>> = BTreeMap::new();
        for (monomial, coeff) in &self.terms {
            let exponent = monomial.get(var).copied().unwrap_or(0);
            let mut reduced = monomial.clone();
            reduced.remove(var);
            groups
                .entry(exponent)
                .or_default()
                .insert(reduced, coeff.clone());
        }
        groups
            .into_iter()
            .map(|(exponent, terms)| (exponent, Self { terms }))
            .collect()
    }
    /// Returns `(content, primitive)` with `self == content * primitive`, all
    /// coefficients integral and coprime, and the highest term positive.
    pub fn primitive_canonical(&self) -> Result<(Rat, Self), Unsupported> {
        if self.is_zero() {
            return Ok((Rat::zero(), Self::zero()));
        }
        let mut denominator = Int::one();
        for coeff in self.terms.values() {
            denominator = lcm(&denominator, &coeff.denom())?;
        }
        let mut ints = BTreeMap::new();
        for (monomial, coeff) in &self.terms {
            let scale = Rat::from_int(denominator.clone());
            let scaled = coeff.checked_mul(&scale).map_err(to_unsupported)?;
            ints.insert(monomial.clone(), scaled.numer());
        }
        let mut gcd = ints.values().fold(Int::zero(), |acc, value| acc.gcd(value));
        if gcd.is_zero() {
            return Err(Unsupported::OutOfScope("integer_gcd_failure"));
        }
        if ints.values().next_back().is_some_and(Int::is_negative) {
            gcd = gcd.neg_val();
        }
        let mut terms = BTreeMap::new();
        for (monomial, value) in &ints {
            let divided = value
                .checked_div_exact(&gcd)
                .map_err(to_unsupported)?
                .ok_or(Unsupported::OutOfScope("integer_gcd_failure"))?;
            terms.insert(monomial.clone(), Rat::from_int(divided));
        }
        let content = Rat::new(gcd, denominator).map_err(to_unsupported)?;
        Ok((content, Self::from_terms(terms)?))
    }
    /// Exact division in lexicographic order; `Ok(None)` when not divisible.
    pub fn exact_div_by(&self, divisor: &Self) -> Result<Option<Self>, Unsupported> {
        if divisor.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        self.exact_div(divisor)
    }
    /// Alias of [`MultiPoly::exact_div_by`] used by solver layers.
    pub fn exact_div_by_poly(&self, divisor: &Self) -> Result<Option<Self>, Unsupported> {
        self.exact_div_by(divisor)
    }

    fn combine(
        &self,
        other: &Self,
        op: fn(&Rat, &Rat) -> Result<Rat, crate::num::NumError>,
    ) -> Result<Self, Unsupported> {
        let mut terms = self.terms.clone();
        for (monomial, coeff) in &other.terms {
            let slot = terms.entry(monomial.clone()).or_insert_with(Rat::zero);
            *slot = op(slot, coeff).map_err(to_unsupported)?;
        }
        Self::from_terms(terms)
    }
    pub(crate) fn from_terms(terms: BTreeMap<Monomial, Rat>) -> Result<Self, Unsupported> {
        let terms = terms
            .into_iter()
            .filter(|(_, coeff)| !coeff.is_zero())
            .collect::<BTreeMap<_, _>>();
        if terms.len() > MAX_EXPR_NODES {
            return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
        }
        Ok(Self { terms })
    }
}
/// True when the polynomial has only even-exponent monomials and a definite sign.
pub fn provably_nonzero(expr: &Expr) -> bool {
    let Ok(Some(poly)) = MultiPoly::from_expr(expr) else {
        return false;
    };
    if poly.is_zero() || !even_monomials(&poly) {
        return false;
    }
    let constant = constant_term(&poly);
    if constant.is_positive() {
        poly.terms().values().all(|value| !value.is_negative())
    } else if constant.is_negative() {
        poly.terms().values().all(|value| !value.is_positive())
    } else {
        false
    }
}

/// True when the polynomial is identically nonnegative over `R` (even-monomial sum with
/// nonnegative coefficients, or a univariate quadratic `a*x^2 + b*x + c` with `a > 0, b^2 <= 4ac`).
pub fn provably_nonnegative(expr: &Expr) -> bool {
    let Ok(Some(poly)) = MultiPoly::from_expr(expr) else {
        return false;
    };
    if poly.is_zero() {
        return true;
    }
    let even_nonneg = even_monomials(&poly)
        && !constant_term(&poly).is_negative()
        && poly.terms().values().all(|value| !value.is_negative());
    even_nonneg || univariate_quadratic_nonnegative(&poly)
}

fn univariate_quadratic_nonnegative(poly: &MultiPoly) -> bool {
    let mut var: Option<&crate::ast::SymbolId> = None;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (monomial, coeff) in poly.terms() {
        match monomial.len() {
            0 => c = coeff.clone(),
            1 => {
                let Some((sym, &exp)) = monomial.iter().next() else {
                    return false;
                };
                if var.is_some_and(|v| v != sym) {
                    return false;
                }
                var = Some(sym);
                match exp {
                    1 => b = coeff.clone(),
                    2 => a = coeff.clone(),
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    if !a.is_positive() {
        return false;
    }
    let Ok(b_sq) = b.checked_mul(&b) else {
        return false;
    };
    let Ok(four_ac) = Rat::from_i64(4)
        .checked_mul(&a)
        .and_then(|v| v.checked_mul(&c))
    else {
        return false;
    };
    b_sq.checked_sub(&four_ac)
        .is_ok_and(|disc| !disc.is_positive())
}

fn even_monomials(poly: &MultiPoly) -> bool {
    poly.terms()
        .keys()
        .all(|monomial| monomial.values().all(|exponent| exponent % 2 == 0))
}

fn constant_term(poly: &MultiPoly) -> Rat {
    poly.terms()
        .get(&Monomial::new())
        .cloned()
        .unwrap_or_else(Rat::zero)
}

fn parse_expr(expr: &Expr) -> Result<Option<MultiPoly>, Unsupported> {
    match expr {
        Expr::Int(value) => Ok(Some(MultiPoly::constant(Rat::from_int(value.clone())))),
        Expr::Rat(value) => Ok(Some(MultiPoly::constant(value.clone()))),
        Expr::Symbol(name) => Ok(Some(MultiPoly::var(name.clone()))),
        Expr::Add(items) => fold(items, MultiPoly::zero(), MultiPoly::checked_add),
        Expr::Mul(items) => fold(items, MultiPoly::one(), MultiPoly::checked_mul),
        Expr::Pow(base, exponent) => {
            let Some(power_i64) = as_int(exponent).and_then(|value| value.to_i64()) else {
                return Ok(None);
            };
            let Some(base) = parse_expr(base)? else {
                return Ok(None);
            };
            if power_i64 < 0 {
                let Some(constant) = base.as_constant() else {
                    return Ok(None);
                };
                if constant.is_zero()
                    || power_i64.unsigned_abs() > crate::poly::MAX_POLY_DEGREE as u64
                {
                    return Ok(None);
                }
                let Ok(exp) = i32::try_from(power_i64) else {
                    return Ok(None);
                };
                let value = constant.checked_pow(exp).map_err(to_unsupported)?;
                return Ok(Some(MultiPoly::constant(value)));
            }
            let Ok(power) = u32::try_from(power_i64) else {
                return Ok(None);
            };
            base.checked_pow(power).map(Some)
        }
        Expr::Func(crate::ast::FuncKind::Mixed, args) if args.len() == 3 => {
            let Some(sum) = Expr::mixed_to_sum(args) else {
                return Ok(None);
            };
            parse_expr(&sum)
        }
        _ => Ok(None),
    }
}
fn fold(
    items: &[Expr],
    mut total: MultiPoly,
    combine: fn(&MultiPoly, &MultiPoly) -> Result<MultiPoly, Unsupported>,
) -> Result<Option<MultiPoly>, Unsupported> {
    for item in items {
        let Some(value) = parse_expr(item)? else {
            return Ok(None);
        };
        total = combine(&total, &value)?;
    }
    Ok(Some(total))
}
fn multiply_monomials(left: &Monomial, right: &Monomial) -> Result<Monomial, Unsupported> {
    let mut product = left.clone();
    for (var, exponent) in right {
        if *exponent == 0 {
            continue;
        }
        let current = product.get(var).copied().unwrap_or(0);
        let next = current
            .checked_add(*exponent)
            .ok_or(Unsupported::OutOfScope("monomial_exponent_overflow"))?;
        product.insert(var.clone(), next);
    }
    Ok(product)
}
fn divide_monomials(lead: &Monomial, divisor: &Monomial) -> Option<Monomial> {
    let mut quotient = lead.clone();
    for (var, exponent) in divisor {
        let available = quotient.get(var).copied().unwrap_or(0);
        let remaining = available.checked_sub(*exponent)?;
        if remaining == 0 {
            quotient.remove(var);
        } else {
            quotient.insert(var.clone(), remaining);
        }
    }
    Some(quotient)
}
fn cmp_monomial_graded(a: &Monomial, b: &Monomial) -> core::cmp::Ordering {
    let deg_a: u32 = a.values().copied().sum();
    let deg_b: u32 = b.values().copied().sum();
    deg_a.cmp(&deg_b).then_with(|| {
        let (mut ia, mut ib) = (a.iter().peekable(), b.iter().peekable());
        loop {
            match (ia.peek(), ib.peek()) {
                (None, None) => return core::cmp::Ordering::Equal,
                (Some(_), None) => return core::cmp::Ordering::Greater,
                (None, Some(_)) => return core::cmp::Ordering::Less,
                (Some(&(ka, va)), Some(&(kb, vb))) => match ka.cmp(kb) {
                    core::cmp::Ordering::Less => return core::cmp::Ordering::Greater,
                    core::cmp::Ordering::Greater => return core::cmp::Ordering::Less,
                    core::cmp::Ordering::Equal => {
                        if va != vb {
                            return va.cmp(vb);
                        }
                        ia.next();
                        ib.next();
                    }
                },
            }
        }
    })
}
