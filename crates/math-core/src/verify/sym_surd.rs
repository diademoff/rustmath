//! Symbolic quadratic surds over `Q(params)[s]`, `s^2 = d`.
#[rustfmt::skip]
mod dense {
use std::collections::BTreeMap; use crate::ast::{Domain, Expr, FuncKind, RelOp, Root, SymbolId, Unsupported, VerifyFailure};
use crate::num::{Int, Rat}; use crate::poly::multivar::MultiPoly; const MAX_DEPTH: usize = 64;
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SymQuadSurd {
    a: MultiPoly,
    b: MultiPoly,
    den: MultiPoly,
    d: Option<MultiPoly>,
}
#[rustfmt::skip]
impl SymQuadSurd {
    pub(crate) fn zero() -> Self { Self::from_poly(MultiPoly::zero()) }
    pub(crate) fn one() -> Self { Self::from_poly(MultiPoly::one()) }
    pub(crate) fn from_poly(poly: MultiPoly) -> Self { Self { a: poly, b: MultiPoly::zero(), den: MultiPoly::one(), d: None } }
    fn from_sqrt(radicand: MultiPoly) -> Self { Self { a: MultiPoly::zero(), b: MultiPoly::one(), den: MultiPoly::one(), d: Some(radicand) } }
    pub(crate) fn from_expr(expr: &Expr) -> Result<Option<Self>, Unsupported> { parse(expr, 0) }
    pub(crate) fn checked_add(&self, other: &Self) -> Result<Self, Unsupported> {
        let a = self.a.checked_mul(&other.den)?.checked_add(&other.a.checked_mul(&self.den)?)?;
        let b = self.b.checked_mul(&other.den)?.checked_add(&other.b.checked_mul(&self.den)?)?;
        Self::assemble(a, b, self.den.checked_mul(&other.den)?, self.common_d(other)?)
    }
    pub(crate) fn checked_sub(&self, other: &Self) -> Result<Self, Unsupported> { self.checked_add(&other.checked_neg()?) }
    pub(crate) fn checked_neg(&self) -> Result<Self, Unsupported> {
        Self::assemble(self.a.checked_neg()?, self.b.checked_neg()?, self.den.clone(), self.d.clone())
    }
    pub(crate) fn checked_mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let d = self.common_d(other)?;
        let cross = match &d { Some(radicand) => self.b.checked_mul(&other.b)?.checked_mul(radicand)?, None => MultiPoly::zero() };
        let a = self.a.checked_mul(&other.a)?.checked_add(&cross)?;
        let b = self.a.checked_mul(&other.b)?.checked_add(&self.b.checked_mul(&other.a)?)?;
        Self::assemble(a, b, self.den.checked_mul(&other.den)?, d)
    }
    pub(crate) fn checked_pow(&self, mut exponent: u32) -> Result<Self, Unsupported> {
        let (mut result, mut square) = (Self::one(), self.clone());
        while exponent > 0 {
            if exponent & 1 == 1 { result = result.checked_mul(&square)?; }
            exponent >>= 1;
            if exponent > 0 { square = square.checked_mul(&square)?; }
        }
        Ok(result)
    }
    pub(crate) fn checked_div(&self, other: &Self) -> Result<Self, Unsupported> { self.checked_mul(&other.checked_recip()?) }
    pub(crate) fn is_zero(&self) -> bool { self.a.is_zero() && self.b.is_zero() }
    pub(crate) fn is_zero_mod(&self, zeros: &[MultiPoly]) -> Result<bool, Unsupported> {
        if self.is_zero() { return Ok(true); }
        for zero in zeros.iter().filter(|zero| !zero.is_zero()) {
            if divisible(&self.a, zero) && divisible(&self.b, zero) { return Ok(true); }
        }
        Ok(false)
    }
    fn checked_recip(&self) -> Result<Self, Unsupported> {
        if self.b.is_zero() {
            if self.a.is_zero() { return Err(Unsupported::OutOfScope("division_by_zero")); }
            return Self::assemble(self.den.clone(), MultiPoly::zero(), self.a.clone(), None);
        }
        let radicand = self.d.clone().ok_or(Unsupported::OutOfScope("missing_symbolic_radicand"))?;
        let norm = self.a.checked_mul(&self.a)?.checked_sub(&self.b.checked_mul(&self.b)?.checked_mul(&radicand)?)?;
        let a = self.den.checked_mul(&self.a)?;
        let b = self.den.checked_mul(&self.b)?.checked_neg()?;
        Self::assemble(a, b, norm, Some(radicand))
    }
    fn assemble(a: MultiPoly, b: MultiPoly, den: MultiPoly, d: Option<MultiPoly>) -> Result<Self, Unsupported> {
        if den.is_zero() { return Err(Unsupported::OutOfScope("division_by_zero")); }
        Ok(Self { a, b: b.clone(), den, d: if b.is_zero() { None } else { d } })
    }
    fn common_d(&self, other: &Self) -> Result<Option<MultiPoly>, Unsupported> {
        match (self.active_d(), other.active_d()) {
            (None, right) => Ok(right.cloned()), (left, None) => Ok(left.cloned()),
            (Some(left), Some(right)) if left == right => Ok(Some(left.clone())),
            _ => Err(Unsupported::OutOfScope("multiple_symbolic_radicands")),
        }
    }
    fn active_d(&self) -> Option<&MultiPoly> { if self.b.is_zero() { None } else { self.d.as_ref() } }
}

fn parse(expr: &Expr, depth: usize) -> Result<Option<SymQuadSurd>, Unsupported> {
    if depth > MAX_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => Ok(poly(expr).map(SymQuadSurd::from_poly)),
        Expr::Add(items) => fold(items, SymQuadSurd::zero(), SymQuadSurd::checked_add, next),
        Expr::Mul(items) => fold(items, SymQuadSurd::one(), SymQuadSurd::checked_mul, next),
        Expr::Pow(base, exponent) => power(base, exponent, next),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            Ok(poly(&args[0]).map(SymQuadSurd::from_sqrt))
        }
        _ => Ok(None),
    }
}
fn fold(
    items: &[Expr],
    mut total: SymQuadSurd,
    combine: fn(&SymQuadSurd, &SymQuadSurd) -> Result<SymQuadSurd, Unsupported>,
    depth: usize,
) -> Result<Option<SymQuadSurd>, Unsupported> {
    for item in items {
        let Some(value) = parse(item, depth)? else { return Ok(None) };
        total = combine(&total, &value)?;
    }
    Ok(Some(total))
}
fn power(base: &Expr, exponent: &Expr, depth: usize) -> Result<Option<SymQuadSurd>, Unsupported> {
    if let Expr::Rat(value) = exponent
        && value.numer() == Int::one()
        && value.denom() == Int::from_i64(2)
    {
        return Ok(poly(base).map(SymQuadSurd::from_sqrt));
    }
    let Expr::Int(value) = exponent else { return Ok(None) };
    let Some(power) = value.to_i64().and_then(|n| i32::try_from(n).ok()) else {
        return Ok(None);
    };
    let Some(value) = parse(base, depth)? else { return Ok(None) };
    let magnitude = power.unsigned_abs();
    if power >= 0 {
        value.checked_pow(magnitude).map(Some)
    } else {
        SymQuadSurd::one().checked_div(&value.checked_pow(magnitude)?).map(Some)
    }
}
fn poly(expr: &Expr) -> Option<MultiPoly> { MultiPoly::from_expr(expr).ok().flatten() }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sign {
    Positive,
    NonNegative,
    Zero,
    NonPositive,
    Negative,
    NonZero,
}
pub(crate) fn negate(sign: Sign) -> Sign {
    match sign {
        Sign::Positive => Sign::Negative,
        Sign::NonNegative => Sign::NonPositive,
        Sign::Zero => Sign::Zero,
        Sign::NonPositive => Sign::NonNegative,
        Sign::Negative => Sign::Positive,
        Sign::NonZero => Sign::NonZero,
    }
}
pub(crate) fn holds(op: RelOp, sign: Sign) -> bool {
    match op {
        RelOp::Eq => sign == Sign::Zero,
        RelOp::Neq => matches!(sign, Sign::NonZero | Sign::Positive | Sign::Negative),
        RelOp::Gt => sign == Sign::Positive,
        RelOp::Ge => matches!(sign, Sign::Positive | Sign::NonNegative | Sign::Zero),
        RelOp::Lt => sign == Sign::Negative,
        RelOp::Le => matches!(sign, Sign::Negative | Sign::NonPositive | Sign::Zero),
    }
}
#[rustfmt::skip]
pub(crate) fn divisible(dividend: &MultiPoly, divisor: &MultiPoly) -> bool {
    if divisor.is_zero() { return false; }
    if dividend.is_zero() || dividend.exact_div_by(divisor).ok().flatten().is_some() { return true; }
    let Some((lead, lead_coeff)) = lead_term(divisor) else { return false };
    let mut remainder = dividend.clone();
    for _ in 0..4096 {
        if remainder.is_zero() { return true; }
        let Some((monomial, coefficient)) = remainder.terms().iter()
            .find(|(monomial, _)| divides(&lead, monomial))
            .map(|(monomial, coefficient)| (monomial.clone(), coefficient.clone()))
        else { return false; };
        let Some(quotient_mono) = subtract_monomial(&monomial, &lead) else { return false };
        let Ok(quotient_coeff) = coefficient.checked_div(&lead_coeff) else { return false };
        let Some(quotient) = monomial_term(&quotient_mono, &quotient_coeff) else { return false };
        let Ok(product) = quotient.checked_mul(divisor) else { return false };
        let Ok(next) = remainder.checked_sub(&product) else { return false };
        remainder = next;
    }
    false
}
#[rustfmt::skip]
fn lead_term(poly: &MultiPoly) -> Option<(crate::poly::multivar::Monomial, Rat)> {
    poly.terms().iter().max_by_key(|(monomial, _)| (total_degree(monomial), (*monomial).clone()))
        .map(|(monomial, coefficient)| (monomial.clone(), coefficient.clone()))
}
#[rustfmt::skip]
fn total_degree(monomial: &crate::poly::multivar::Monomial) -> u32 {
    monomial.values().fold(0, |total, exponent| total.saturating_add(*exponent))
}
#[rustfmt::skip]
fn divides(divisor: &crate::poly::multivar::Monomial, target: &crate::poly::multivar::Monomial) -> bool {
    divisor.iter().all(|(var, exponent)| target.get(var).is_some_and(|available| available >= exponent))
}
#[rustfmt::skip]
fn subtract_monomial(target: &crate::poly::multivar::Monomial, divisor: &crate::poly::multivar::Monomial) -> Option<crate::poly::multivar::Monomial> {
    let mut result = target.clone();
    for (var, exponent) in divisor {
        let remaining = result.get(var)?.checked_sub(*exponent)?;
        if remaining == 0 { result.remove(var); } else { result.insert(var.clone(), remaining); }
    }
    Some(result)
}
#[rustfmt::skip]
pub(crate) fn monomial_term(monomial: &crate::poly::multivar::Monomial, coefficient: &Rat) -> Option<MultiPoly> {
    let mut term = MultiPoly::constant(coefficient.clone());
    for (var, exponent) in monomial {
        term = term.checked_mul(&MultiPoly::var(var.clone()).checked_pow(*exponent).ok()?).ok()?;
    }
    Some(term)
}
pub(crate) fn sign_of(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    if poly.is_zero() {
        return Some(Sign::Zero);
    }
    if let Some(value) = poly.as_constant() {
        return Some(if value.is_positive() { Sign::Positive } else { Sign::Negative });
    }
    for constraint in &domain.constraints {
        let (expr, base) = match constraint {
            crate::ast::Constraint::Zero(expr) => (expr, Sign::Zero),
            crate::ast::Constraint::NonZero(expr) => (expr, Sign::NonZero),
            crate::ast::Constraint::Positive(expr) => (expr, Sign::Positive),
            crate::ast::Constraint::NonNegative(expr) => (expr, Sign::NonNegative),
            crate::ast::Constraint::Negative(expr) => (expr, Sign::Negative),
        };
        let Some(known) = poly_of(expr) else { continue };
        if known == *poly {
            return Some(base);
        }
        if let Ok(Some(quotient)) = poly.exact_div_by(&known)
            && let Some(scale) = quotient.as_constant()
        {
            if scale.is_positive() {
                return Some(base);
            }
            if scale.is_negative() {
                return Some(negate(base));
            }
        }
    }
    None
}
pub(crate) fn nonzero(domain: &Domain, poly: &MultiPoly) -> bool {
    matches!(sign_of(domain, poly), Some(Sign::Positive | Sign::Negative | Sign::NonZero))
}
pub(crate) fn coeff(coeffs: &BTreeMap<u32, MultiPoly>, degree: u32) -> MultiPoly {
    coeffs.get(&degree).cloned().unwrap_or_else(MultiPoly::zero)
}
pub(crate) fn discriminant(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    let square = b.checked_mul(b)?;
    let product = a.checked_mul(c)?;
    let four_ac = MultiPoly::constant(Rat::from_i64(4)).checked_mul(&product)?;
    square.checked_sub(&four_ac)
}
pub(crate) fn equation_coeffs(
    problem: &Expr,
    var: &SymbolId,
) -> Option<BTreeMap<u32, MultiPoly>> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else { return None };
    let poly = poly_of(&difference(left, right))?;
    Some(poly.coeffs_in(var))
}
pub(crate) fn inequality_coeffs(
    problem: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, BTreeMap<u32, MultiPoly>)> {
    let Expr::Rel(op, left, right) = problem else { return None };
    Some((*op, poly_of(&difference(left, right))?.coeffs_in(var)))
}
pub(crate) fn zero_constraints(domain: &Domain) -> Vec<MultiPoly> {
    domain
        .constraints
        .iter()
        .filter_map(|constraint| match constraint {
            crate::ast::Constraint::Zero(expr) => poly_of(expr),
            _ => None,
        })
        .collect()
}
pub(crate) fn sym_expr(expr: &Expr) -> Option<SymQuadSurd> {
    SymQuadSurd::from_expr(expr).ok().flatten()
}
pub(crate) fn sym_of(poly: &MultiPoly) -> SymQuadSurd {
    SymQuadSurd::from_poly(poly.clone())
}
pub(crate) fn residual_at(coeffs: &BTreeMap<u32, MultiPoly>, point: &SymQuadSurd) -> Result<SymQuadSurd, Unsupported> {
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    let mut value = SymQuadSurd::zero();
    for current in (0..=degree).rev() {
        value = value.checked_mul(point)?;
        if let Some(poly) = coeffs.get(&current) { value = value.checked_add(&SymQuadSurd::from_poly(poly.clone()))?; }
    }
    Ok(value)
}
pub(crate) fn check_roots(problem: &Expr, domain: &Domain, var: &SymbolId, roots: &[Root]) -> Option<VerifyFailure> {
    roots_inner(problem, domain, var, roots).err()
}
#[rustfmt::skip]
fn roots_inner(problem: &Expr, domain: &Domain, var: &SymbolId, roots: &[Root]) -> Result<(), VerifyFailure> {
    let coeffs = equation_coeffs(problem, var).ok_or(VerifyFailure::NonZeroResidual)?;
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    if degree > 2 { return Err(VerifyFailure::NonZeroResidual); }
    let zeros = zero_constraints(domain);
    let mut values = Vec::new();
    for root in roots {
        if has_negative_radicand(&root.expr, domain) {
            return Err(VerifyFailure::InvalidRoot(root.expr.clone()));
        }
        let value = sym_expr(&root.expr).ok_or_else(|| VerifyFailure::InvalidRoot(root.expr.clone()))?;
        let residual = residual_at(&coeffs, &value).map_err(|_| VerifyFailure::NonZeroResidual)?;
        if !residual.is_zero_mod(&zeros).unwrap_or(false) { return Err(VerifyFailure::NonZeroResidual); }
        for _ in 0..root.multiplicity { values.push(value.clone()); }
    }
    match degree {
        1 if values.len() == 1 && roots.len() == 1 && roots[0].multiplicity == 1 =>
            if nonzero(domain, &coeff(&coeffs, 1)) { Ok(()) } else { Err(VerifyFailure::NonZeroResidual) },
        2 => quadratic_certificate(domain, &coeffs, roots, &values),
        _ => Err(VerifyFailure::VietaMismatch),
    }
}
#[rustfmt::skip]
fn quadratic_certificate(domain: &Domain, coeffs: &BTreeMap<u32, MultiPoly>, roots: &[Root], values: &[SymQuadSurd]) -> Result<(), VerifyFailure> {
    let (a, b, c) = (coeff(coeffs, 2), coeff(coeffs, 1), coeff(coeffs, 0));
    if !nonzero(domain, &a) { return Err(VerifyFailure::NonZeroResidual); }
    let total = roots.iter().map(|root| u32::from(root.multiplicity)).sum::<u32>();
    let disc = discriminant(&a, &b, &c).map_err(|_| VerifyFailure::NonZeroResidual)?;
    match sign_of(domain, &disc) {
        Some(Sign::Positive) => {
            let distinct = !args_same(values, values.first());
            (total == 2 && values.len() == 2 && distinct && vieta(&a, &b, &c, values))
                .then_some(())
                .ok_or(VerifyFailure::VietaMismatch)
        }
        Some(Sign::Zero) => {
            let two_a = sym_of(&a).checked_mul(&sym_of(&MultiPoly::constant(Rat::from_i64(2))));
            let expected = two_a.ok().and_then(|d| sym_of(&b).checked_neg().and_then(|v| v.checked_div(&d)).ok());
            let double_root = roots.len() == 1 && roots[0].multiplicity == 2;
            (total == 2 && double_root && values.len() == 2 && args_same(values, expected.as_ref()))
                .then_some(())
                .ok_or(VerifyFailure::VietaMismatch)
        }
        _ => Err(VerifyFailure::VietaMismatch),
    }
}
#[rustfmt::skip]
fn has_negative_radicand(expr: &Expr, domain: &Domain) -> bool {
    let negative = |radicand: &Expr| {
        poly_of(radicand).is_some_and(|rad| sign_of(domain, &rad) == Some(Sign::Negative))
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
#[rustfmt::skip]
fn args_same(values: &[SymQuadSurd], expected: Option<&SymQuadSurd>) -> bool {
    let (Some(first), Some(second), Some(expected)) = (values.first(), values.get(1), expected) else { return false; };
    matches!((first.checked_sub(second), first.checked_sub(expected)), (Ok(a), Ok(b)) if a.is_zero() && b.is_zero())
}
#[rustfmt::skip]
fn vieta(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly, values: &[SymQuadSurd]) -> bool {
    let (Ok(sum), Ok(product)) = (values[0].checked_add(&values[1]), values[0].checked_mul(&values[1])) else { return false; };
    let expected_sum = sym_of(b).checked_neg().and_then(|v| v.checked_div(&sym_of(a)));
    let expected_product = sym_of(c).checked_div(&sym_of(a));
    let (Ok(s), Ok(p)) = (expected_sum, expected_product) else { return false };
    matches!((sum.checked_sub(&s), product.checked_sub(&p)), (Ok(ds), Ok(dp)) if ds.is_zero() && dp.is_zero())
}
fn difference(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![left.clone(), Expr::mul(vec![Expr::int(-1), right.clone()])])
}
fn poly_of(expr: &Expr) -> Option<MultiPoly> { MultiPoly::from_expr(expr).ok().flatten() }

#[cfg(test)]
#[rustfmt::skip]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn x() -> SymbolId { SymbolId::new("x") }
    fn sq() -> Expr { Expr::pow(Expr::sym("x"), Expr::int(2)) }
    fn equals_zero(left: Expr) -> Expr { Expr::rel(RelOp::Eq, left, Expr::int(0)) }
    fn root(expr: Expr, multiplicity: u8) -> Root { Root { expr, multiplicity } }
    fn zero_domain(expr: Expr) -> Domain {
        let mut domain = Domain::real();
        domain.insert(crate::ast::Constraint::zero(expr));
        domain
    }
    fn positive_domain(expr: Expr) -> Domain {
        let mut domain = Domain::real();
        domain.insert(crate::ast::Constraint::positive(expr));
        domain
    }
    fn sqrt(inner: Expr) -> Expr { Expr::func(FuncKind::Sqrt, vec![inner]) }
    fn x_squared_plus_one() -> Expr { equals_zero(Expr::add(vec![sq(), Expr::int(1)])) }

    #[test]
    fn rejects_sqrt_of_negative_one_as_root() {
        let roots = [root(sqrt(Expr::int(-1)), 1)];
        assert!(check_roots(&x_squared_plus_one(), &Domain::real(), &x(), &roots).is_some());
    }

    #[test]
    fn rejects_root_set_for_negative_discriminant() {
        let p = Expr::sym("p");
        let domain = zero_domain(Expr::add(vec![Expr::pow(p.clone(), Expr::int(2)), Expr::int(1)]));
        let roots = [root(p, 1)];
        assert!(check_roots(&x_squared_plus_one(), &domain, &x(), &roots).is_some());
    }

    #[test]
    fn rejects_unknown_discriminant_sign() {
        let p = Expr::sym("p");
        let problem = equals_zero(Expr::add(vec![sq(), Expr::mul(vec![Expr::int(-1), p.clone()])]));
        let roots = [root(Expr::mul(vec![Expr::int(-1), sqrt(p.clone())]), 1), root(sqrt(p), 1)];
        assert!(check_roots(&problem, &Domain::real(), &x(), &roots).is_some());
    }

    #[test]
    fn accepts_symbolic_roots_with_positive_discriminant() {
        let p = Expr::sym("p");
        let problem = equals_zero(Expr::add(vec![sq(), Expr::mul(vec![Expr::int(-1), p.clone()])]));
        let roots = [root(Expr::mul(vec![Expr::int(-1), sqrt(p.clone())]), 1), root(sqrt(p.clone()), 1)];
        assert!(check_roots(&problem, &positive_domain(p), &x(), &roots).is_none());
    }

    #[test]
    fn accepts_zero_discriminant_double_root() {
        let roots = [root(Expr::int(0), 2)];
        assert!(check_roots(&equals_zero(sq()), &Domain::real(), &x(), &roots).is_none());
    }

    #[test]
    fn discriminant_reports_overflow_instead_of_zero() {
        let base = Expr::pow(Expr::sym("x"), Expr::int(3_000_000_000));
        let Some(b) = MultiPoly::from_expr(&base).ok().flatten() else {
            panic!("expected polynomial");
        };
        assert!(discriminant(&MultiPoly::one(), &b, &MultiPoly::zero()).is_err());
    }
}
}
pub(crate) use dense::*;
