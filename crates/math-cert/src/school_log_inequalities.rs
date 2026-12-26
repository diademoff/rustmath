//! Exact replay of bounded real logarithmic inequalities. All roots are principal.

use super::{fraction, gcd};
use crate::{CertBound, CertError, CertInterval, CertRat, Conclusion};
use serde::{Deserialize, Serialize};

/// `b` is an integer base greater than one. Signed shifts may be zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "family", rename_all = "snake_case", deny_unknown_fields)]
pub enum SchoolLogInequality {
    /// `sqrt(n-log_b(x²))+log_b(x⁴)>r`, `r<2n`, `1+8(2n-r)` square.
    RadicalLog { b: u8, n: u8, r: u8 },
    /// `log_{sqrt(m)-sqrt(n)}(x²+2hx+c-2sqrt(mn))<2`, n positive,
    /// base > 1, argument everywhere positive, integral radius if nonempty.
    SurdBase { m: u8, n: u8, h: i8, c: u8 },
    /// `log_b(1-(p/q)x)/log_{b²}(kx)>=1`, positive reduced p/q and k>0,
    /// with `kq(kq+4p)` square.
    LogRatio { b: u8, p: u8, q: u8, k: u8 },
    /// `log_{1/2}(log_b(x-shift))>=1`.
    NestedHalf { b: u8, shift: i8 },
    /// `log_b(ax²-cx)-1<=log_b(bax-bc)-log_b(x)²`, a,c positive.
    SharedFactor { b: u8, a: u8, c: u8 },
}

pub(super) fn solve(eq: SchoolLogInequality) -> Result<Conclusion, CertError> {
    use SchoolLogInequality::*;
    match eq {
        SurdBase { m, n, h, c } => surd_base(m.into(), n.into(), h.into(), c.into()),
        RadicalLog { b, n, r } if b > 1 => {
            // z=sqrt(n-log_b(x²)) >= 0. The quadratic 2z²-z+r-2n
            // is negative from zero up to (but excluding) its positive root.
            let gap = 2 * i64::from(n) - i64::from(r);
            if gap <= 0 {
                return Err(CertError::UnsupportedOperator);
            }
            let t = 1 + square_root(1 + 8 * gap)?;
            Ok(Conclusion::LogSquareBand {
                base: b.into(),
                lower: fraction(16 * i64::from(n) - t * t, 16),
                upper: n.into(),
            })
        }
        LogRatio { b, p, q, k } if b > 1 && p > 0 && q > 0 && k > 0 => {
            log_ratio(p.into(), q.into(), k.into())
        }
        NestedHalf { b, shift } if b > 1 => {
            // Decreasing outer log requires 0 < log_b(x-shift) <= 1/2.
            let (s, b) = (i64::from(shift), i64::from(b));
            let root = b.isqrt();
            if root * root == b {
                Ok(interval(
                    fraction(s + 1, 1),
                    false,
                    fraction(s + root, 1),
                    true,
                ))
            } else {
                Ok(Conclusion::ShiftedSqrtBand {
                    shift: s,
                    radicand: b,
                })
            }
        }
        SharedFactor { b, a, c } if b > 1 && a > 0 && c > 0 => {
            Ok(shared_factor(b.into(), a.into(), c.into()))
        }
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn interval(lo: CertRat, left: bool, hi: CertRat, right: bool) -> Conclusion {
    let bound = |v, closed| CertBound {
        value: Some(v),
        closed,
    };
    Conclusion::IntervalSet {
        intervals: vec![CertInterval {
            lower: bound(lo, left),
            upper: bound(hi, right),
        }],
    }
}

// All callers supply nonnegative integers below 2^33.
fn square_root(n: i64) -> Result<i64, CertError> {
    let root = n.isqrt();
    if root * root != n {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(root)
}

fn surd_base(m: i64, n: i64, h: i64, c: i64) -> Result<Conclusion, CertError> {
    let d = m - n - 1;
    let min_offset = c - h * h;
    // Check sqrt(m)>1+sqrt(n) and min_offset>2sqrt(mn) before cancellation.
    if n == 0 || d <= 0 || d * d <= 4 * n || min_offset <= 0 || min_offset * min_offset <= 4 * m * n
    {
        return Err(CertError::UnsupportedOperator);
    }
    // Compare the argument with the base squared: (x+h)² < m+n-min_offset.
    let radius_sq = m + n - min_offset;
    if radius_sq <= 0 {
        return Ok(Conclusion::IntervalSet { intervals: vec![] });
    }
    let radius = square_root(radius_sq)?;
    Ok(interval(
        fraction(-h - radius, 1),
        false,
        fraction(-h + radius, 1),
        false,
    ))
}

fn log_ratio(p: i64, q: i64, k: i64) -> Result<Conclusion, CertError> {
    if gcd(p, q) != 1 {
        return Err(CertError::UnsupportedOperator);
    }
    // On (0,q/p) the numerator is negative, so kx<1 is necessary.
    // Then (1-px/q)² <= kx. The left side decreases to zero; only the
    // smaller root lies in the domain. Rationalize to avoid subtraction.
    let t = k * q;
    let disc = t * (t + 4 * p);
    let lo = fraction(2 * q, 2 * p + t + square_root(disc)?);
    let hi = if t < p {
        fraction(q, p)
    } else {
        fraction(1, k)
    };
    Ok(interval(lo, true, hi, false))
}

fn shared_factor(b: i64, a: i64, c: i64) -> Conclusion {
    // x>c/a ensures both factors are positive. Cancelling log_b(ax-c)
    // leaves (y+2)(y-1)<=0 for y=log_b(x), hence b^-2 <= x <= b.
    if c >= a * b {
        return Conclusion::IntervalSet { intervals: vec![] };
    }
    let closed = c * b * b < a;
    let lo = if closed {
        fraction(1, b * b)
    } else {
        fraction(c, a)
    };
    interval(lo, closed, fraction(b, 1), true)
}
