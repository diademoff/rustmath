//! Series arithmetic and finite-point limit extraction.

use crate::ast::{Expr, LimitDir, SymbolId};
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::taylor::{MAX_TAYLOR_ORDER, series_of};

/// A power series truncated to a fixed coefficient count.
#[derive(Clone, Debug)]
pub(crate) struct Series {
    pub(crate) coeffs: Vec<Rat>,
}

/// Exact answer shape produced by a formal-series limit.
#[derive(Clone, Debug)]
pub(crate) enum SeriesLimit {
    /// Finite exact value.
    Finite(Rat),
    /// Diverges to positive infinity.
    PosInfinity,
    /// Diverges to negative infinity.
    NegInfinity,
    /// Two-sided values disagree.
    DoesNotExist,
}

impl Series {
    pub(crate) fn zero(count: usize) -> Self {
        Self {
            coeffs: vec![Rat::zero(); count],
        }
    }

    pub(crate) fn constant(value: Rat, count: usize) -> Self {
        let mut series = Self::zero(count);
        if let Some(first) = series.coeffs.first_mut() {
            *first = value;
        }
        series
    }

    pub(crate) fn coeff(&self, index: usize) -> Rat {
        self.coeffs.get(index).cloned().unwrap_or_else(Rat::zero)
    }

    pub(crate) fn add(&self, other: &Self) -> Option<Self> {
        let count = self.coeffs.len().min(other.coeffs.len());
        let mut out = Vec::with_capacity(count);
        for index in 0..count {
            out.push(self.coeffs[index].checked_add(&other.coeffs[index]).ok()?);
        }
        Some(Self { coeffs: out })
    }

    pub(crate) fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.scale(&Rat::from_i64(-1))?)
    }

    pub(crate) fn scale(&self, value: &Rat) -> Option<Self> {
        let coeffs = self
            .coeffs
            .iter()
            .map(|coeff| coeff.checked_mul(value).ok())
            .collect::<Option<Vec<_>>>()?;
        Some(Self { coeffs })
    }

    pub(crate) fn mul(&self, other: &Self) -> Option<Self> {
        let count = self.coeffs.len().min(other.coeffs.len());
        let mut out = vec![Rat::zero(); count];
        for left in 0..count {
            if self.coeffs[left].is_zero() {
                continue;
            }
            for right in 0..count - left {
                let term = self.coeffs[left].checked_mul(&other.coeffs[right]).ok()?;
                out[left + right] = out[left + right].checked_add(&term).ok()?;
            }
        }
        Some(Self { coeffs: out })
    }

    pub(crate) fn recip(&self) -> Option<Self> {
        let first = self.coeffs.first()?;
        if first.is_zero() {
            return None;
        }
        let inverse = first.checked_recip().ok()?;
        let count = self.coeffs.len();
        let mut out = vec![Rat::zero(); count];
        out[0] = inverse.clone();
        for index in 1..count {
            let mut sum = Rat::zero();
            for k in 1..=index {
                let term = self.coeffs[k].checked_mul(&out[index - k]).ok()?;
                sum = sum.checked_add(&term).ok()?;
            }
            out[index] = sum.checked_mul(&inverse).ok()?.neg_val();
        }
        Some(Self { coeffs: out })
    }

    pub(crate) fn div(&self, other: &Self) -> Option<Self> {
        self.mul(&other.recip()?)
    }

    pub(crate) fn pow_int(&self, power: u32) -> Option<Self> {
        let mut result = Self::constant(Rat::one(), self.coeffs.len());
        for _ in 0..power {
            result = result.mul(self)?;
        }
        Some(result)
    }

    pub(crate) fn compose(&self, inner: &Series) -> Option<Self> {
        let count = self.coeffs.len().min(inner.coeffs.len());
        let mut result = Self::zero(count);
        for index in (0..count).rev() {
            result = result.mul(inner)?;
            result.coeffs[0] = result.coeffs[0].checked_add(&self.coeffs[index]).ok()?;
        }
        Some(result)
    }

    pub(crate) fn leading(&self) -> Option<usize> {
        self.coeffs.iter().position(|coeff| !coeff.is_zero())
    }
}

pub(crate) fn fraction(expr: &Expr) -> (Expr, Expr) {
    match expr {
        Expr::Add(items) => items
            .iter()
            .fold((Expr::int(0), Expr::int(1)), |(num, den), item| {
                let (item_num, item_den) = fraction(item);
                (
                    Expr::add(vec![
                        Expr::mul(vec![num, item_den.clone()]),
                        Expr::mul(vec![item_num, den.clone()]),
                    ]),
                    Expr::mul(vec![den, item_den]),
                )
            }),
        Expr::Mul(items) => items
            .iter()
            .fold((Expr::int(1), Expr::int(1)), |(num, den), item| {
                let (item_num, item_den) = fraction(item);
                (
                    Expr::mul(vec![num, item_num]),
                    Expr::mul(vec![den, item_den]),
                )
            }),
        Expr::Pow(base, exponent) => {
            match as_rat(exponent).and_then(|value| value.numer().to_i64()) {
                Some(power)
                    if as_rat(exponent).is_some_and(|value| value.is_integer()) && power > 0 =>
                {
                    (
                        Expr::pow(base.as_ref().clone(), Expr::int(power)),
                        Expr::int(1),
                    )
                }
                Some(power)
                    if as_rat(exponent).is_some_and(|value| value.is_integer()) && power < 0 =>
                {
                    (
                        Expr::int(1),
                        Expr::pow(base.as_ref().clone(), Expr::int(-power)),
                    )
                }
                _ => (expr.clone(), Expr::int(1)),
            }
        }
        _ => (expr.clone(), Expr::int(1)),
    }
}

/// Returns the coefficient of `var^-1` in a Laurent expansion at zero, when
/// only that leading singular term is relevant.
pub(crate) fn laurent_minus_one(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let (num, den) = fraction(expr);
    let numerator = series_of(&num, var, &Rat::zero(), 2)?;
    let denominator = series_of(&den, var, &Rat::zero(), 2)?;
    let q = denominator.leading()?;
    let Some(p) = numerator.leading() else {
        return is_literal_zero(&num).then_some(Rat::zero());
    };
    if p >= q {
        return Some(Rat::zero());
    }
    if q - p != 1 {
        return None;
    }
    numerator.coeff(p).checked_div(&denominator.coeff(q)).ok()
}

/// Computes the exact limit of `body` as `var -> x0` from the requested side.
pub(crate) fn limit_at_finite(
    body: &Expr,
    var: &SymbolId,
    x0: &Rat,
    dir: LimitDir,
) -> Option<SeriesLimit> {
    let (num, den) = fraction(body);
    let numerator = series_of(&num, var, x0, MAX_TAYLOR_ORDER)?;
    let denominator = series_of(&den, var, x0, MAX_TAYLOR_ORDER)?;
    let q = denominator.leading()?;
    let Some(p) = numerator.leading() else {
        return is_literal_zero(&num).then_some(SeriesLimit::Finite(Rat::zero()));
    };
    if p == q {
        let value = numerator.coeff(p).checked_div(&denominator.coeff(q)).ok()?;
        return Some(SeriesLimit::Finite(value));
    }
    if p > q {
        return Some(SeriesLimit::Finite(Rat::zero()));
    }
    let value = numerator.coeff(p).checked_div(&denominator.coeff(q)).ok()?;
    let positive = !value.is_negative();
    let odd = (q - p) % 2 == 1;
    Some(match dir {
        LimitDir::Right => {
            if positive {
                SeriesLimit::PosInfinity
            } else {
                SeriesLimit::NegInfinity
            }
        }
        LimitDir::Left => {
            if positive != odd {
                SeriesLimit::PosInfinity
            } else {
                SeriesLimit::NegInfinity
            }
        }
        LimitDir::Both => {
            if odd {
                SeriesLimit::DoesNotExist
            } else if positive {
                SeriesLimit::PosInfinity
            } else {
                SeriesLimit::NegInfinity
            }
        }
    })
}

fn is_literal_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_zero()) || matches!(expr, Expr::Rat(v) if v.is_zero())
}
