//! A scalar is a sign times |f|^(a/b). The rational function f carries
//! the original poles. Each unary operation acts on the current sign,
//! so reducing exponents cannot turn sqrt(x^2) into x.
use super::{Budget, Cover, Error, Fraction, Item, Q, Result};
use malachite::base::num::arithmetic::traits::Gcd;

pub(super) const MAX_EXPAND_POWER: u32 = 32;
pub(super) const MAX_EXPAND_DEGREE: usize = 64;
const MAX_COMPARE_CONST_POWER: u64 = 64;

pub(super) fn can_expand_power(deg: usize, exp: u32) -> bool {
    exp <= 1
        || deg == 0
        || (exp <= MAX_EXPAND_POWER && deg.saturating_mul(exp as usize) <= MAX_EXPAND_DEGREE)
}

pub(super) fn fraction_degree(f: &Fraction) -> usize {
    f.numerator()
        .degree()
        .unwrap_or(0)
        .max(f.denominator().degree().unwrap_or(0))
}

pub(super) fn is_opaque_scalar(item: &Item) -> bool {
    let Item::Value(form, f) = item else {
        return false;
    };
    *form != Form::PLAIN
        && (!form.b.is_power_of_two() || !can_expand_power(fraction_degree(f), form.a))
}

pub(super) fn same_opaque_scalar(a: &Item, d: &Item) -> bool {
    let (Item::Value(f1, x1), Item::Value(f2, x2)) = (a, d) else {
        return false;
    };
    is_opaque_scalar(a)
        && f1 == f2
        && x1.numerator() == x2.numerator()
        && x1.denominator() == x2.denominator()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Form {
    pub(super) a: u32,
    pub(super) b: u32,
    // Output on negative and positive arguments. Zero means excluded.
    pub(super) signs: [i8; 2],
}

fn reduced(a: u64, b: u64) -> (u64, u64) {
    let g = a.gcd(b);
    (a / g, b / g)
}

impl Form {
    pub(super) const PLAIN: Self = Self {
        a: 1,
        b: 1,
        signs: [-1, 1],
    };

    pub(super) fn abs(self) -> Self {
        Self {
            signs: self.signs.map(i8::abs),
            ..self
        }
    }

    pub(super) fn neg(self) -> Self {
        Self {
            signs: self.signs.map(|s| -s),
            ..self
        }
    }

    fn compose(self, p: u32, q: u32) -> Result<Self> {
        let (a, b) = reduced(
            u64::from(self.a) * u64::from(p),
            u64::from(self.b) * u64::from(q),
        );
        let part = |n| {
            u32::try_from(n)
                .map_err(|_| Error::Unsupported("composed power exceeds the exponent range"))
        };
        let signs = self.signs.map(|s| {
            if s < 0 && q.is_multiple_of(2) {
                0
            } else if p.is_multiple_of(2) {
                s.abs()
            } else {
                s
            }
        });
        Ok(Self {
            a: part(a)?,
            b: part(b)?,
            signs,
        })
    }

    /// If this is ±f^a for every allowed sign, materialize it for
    /// subsequent arithmetic. All sign guards remain in the cover.
    fn rational_sign(self) -> Option<i8> {
        let [l, r] = self.signs;
        let l = if self.a % 2 == 1 { -l } else { l };
        (self.b == 1 && l * r >= 0).then_some(if l < 0 || r < 0 { -1 } else { 1 })
    }

    fn relative(self, other: Self) -> (u64, u64) {
        reduced(
            u64::from(self.a) * u64::from(other.b),
            u64::from(other.a) * u64::from(self.b),
        )
    }
}

/// Compare |x|^a with |c|^d at the smallest exponent of the same
/// parity when |c| has the required exact root. Keep the signs used
/// to select the two possible comparison polynomials.
fn level(f: &Fraction, across: &mut u64, b: &mut Budget) -> Result<Option<Fraction>> {
    if *across <= 2 {
        return Ok(None);
    }
    let Some(c) = f.as_scalar(b)? else {
        return Ok(None);
    };
    let k = if across.is_multiple_of(2) { 2 } else { 1 };
    let Some(r) = c.abs().exact_root(*across / k, b)? else {
        return Ok(None);
    };
    *across = k;
    Ok(Some(Fraction::constant(if c.sign().is_lt() {
        r.neg()
    } else {
        r
    })))
}

/// On the original domain, powers of the same or reciprocal magnitude
/// can only exchange order at |x| = 1 or at a zero of a base. The reduced
/// denominators are monic, so a reciprocal is determined up to one unit.
fn shared_magnitude(x: &Fraction, y: &Fraction, b: &mut Budget) -> Result<bool> {
    let (p, q) = (x.numerator(), x.denominator());
    let (r, s) = (y.numerator(), y.denominator());
    if q == s && (p == r || *p == r.neg(b)?) {
        return Ok(true);
    }
    if p.degree() != s.degree() || q.degree() != r.degree() {
        return Ok(false);
    }
    let Some(c) = p.leading() else {
        return Ok(false);
    };
    if *p != s.scale(c, b)? {
        return Ok(false);
    }
    let scaled = r.scale(c, b)?;
    Ok(scaled == *q || scaled == q.neg(b)?)
}

impl Cover {
    pub(super) fn raise(&mut self, base: &Item, power: &Q, b: &mut Budget) -> Result<Item> {
        if let Item::SameBase(sb) = base {
            let (p, q) = power.exponent().ok_or(Error::Unsupported(
                "exponent outside the rational power range",
            ))?;
            if let Some(next) = sb.duplicate(b)?.power(p, q, b)? {
                return Ok(Item::SameBase(Box::new(next)));
            }
            let x = self.extend(base, b)?;
            return self.raise_sum(&x, power, b);
        }
        if let Item::Quadratic(x) = base {
            return self.raise_sum(x, power, b);
        }
        let Item::Value(form, f) = base else {
            return Err(Error::Unsupported("expected a scalar base"));
        };
        let (p, q) = power.exponent().ok_or(Error::Unsupported(
            "exponent outside the rational power range",
        ))?;
        if p == 0 {
            return Ok(Item::Value(Form::PLAIN, f.pow(0, b)?));
        }
        let next = form.compose(p.unsigned_abs() as u32, q)?;
        if q.is_multiple_of(2) {
            self.domain(f, b)?;
            self.add(f.numerator(), b)?;
            self.needs_sign_domain |= form.signs.contains(&-1);
        }
        let inverse = p < 0;
        let deg = fraction_degree(f);
        if let Some(sign) = next.rational_sign()
            && can_expand_power(deg, next.a)
        {
            let n = i64::from(next.a);
            let f = f.pow(if inverse { -n } else { n }, b)?;
            return Ok(Item::Value(
                Form::PLAIN,
                if sign < 0 { f.neg(b)? } else { f },
            ));
        }
        if inverse {
            self.domain(f, b)?;
            self.add(f.numerator(), b)?;
        }
        let value = if inverse {
            f.pow(-1, b)?
        } else {
            f.duplicate(b)?
        };
        Ok(Item::Value(next, value))
    }

    /// Only signs that can agree and be nonzero need a magnitude
    /// comparison. The critical polynomials are U-V and/or U+V.
    pub(super) fn magnitudes(
        &mut self,
        left: (Form, &Fraction),
        right: (Form, &Fraction),
        b: &mut Budget,
    ) -> Result<()> {
        let ((f, x), (g, y)) = (left, right);
        self.add(x.numerator(), b)?;
        self.add(y.numerator(), b)?;
        let (mut a, mut d) = f.relative(g);
        let mut sum = false;
        let mut difference = false;
        for (i, s) in f.signs.into_iter().enumerate() {
            for (j, t) in g.signs.into_iter().enumerate() {
                if s != 0 && s == t {
                    let opposite = (i == 0 && a % 2 == 1) != (j == 0 && d % 2 == 1);
                    sum |= opposite;
                    difference |= !opposite;
                }
            }
        }
        if !(sum || difference) || x.numerator().is_zero() || y.numerator().is_zero() {
            return Ok(());
        }
        if a != d && shared_magnitude(x, y, b)? {
            self.add(&x.numerator().sub(x.denominator(), b)?, b)?;
            return self.add(&x.numerator().add(x.denominator(), b)?, b);
        }
        let l = level(x, &mut d, b)?;
        let r = level(y, &mut a, b)?;
        let x = l.as_ref().unwrap_or(x);
        let y = r.as_ref().unwrap_or(y);
        let (a, d) = checked_compare_exponents(x, y, a, d, b)?;
        let u = x
            .numerator()
            .pow(a, b)?
            .mul(&y.denominator().pow(d, b)?, b)?;
        let v = y
            .numerator()
            .pow(d, b)?
            .mul(&x.denominator().pow(a, b)?, b)?;
        if sum {
            self.add(&u.add(&v, b)?, b)?;
        }
        if difference {
            self.add(&u.sub(&v, b)?, b)?;
        }
        Ok(())
    }
}

fn checked_compare_exponents(
    x: &Fraction,
    y: &Fraction,
    mut a: u64,
    mut d: u64,
    b: &mut Budget,
) -> Result<(u64, u64)> {
    if a > 2 && x.as_scalar(b)?.is_some_and(|c| c.abs().is_one()) {
        a = if a % 2 == 1 { 1 } else { 2 };
    }
    if d > 2 && y.as_scalar(b)?.is_some_and(|c| c.abs().is_one()) {
        d = if d % 2 == 1 { 1 } else { 2 };
    }
    let (x_deg, y_deg) = (fraction_degree(x), fraction_degree(y));
    let (Ok(au), Ok(du)) = (u32::try_from(a), u32::try_from(d)) else {
        return Err(Error::Unsupported(
            "power comparison exponent exceeds limit",
        ));
    };
    if !can_expand_power(x_deg, au)
        || !can_expand_power(y_deg, du)
        || (x_deg == 0 && a > MAX_COMPARE_CONST_POWER)
        || (y_deg == 0 && d > MAX_COMPARE_CONST_POWER)
    {
        return Err(Error::Unsupported(
            "power comparison exponent exceeds limit",
        ));
    }
    Ok((a, d))
}
