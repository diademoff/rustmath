//! Exact real absolute-value equations and principal-root inequalities.

use super::{fraction, rational_roots};
use crate::{CertBound, CertError, CertInterval, CertRat, Conclusion};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "family", rename_all = "snake_case", deny_unknown_fields)]
pub enum SchoolAbsolute {
    /// `||2x-a|-b| + x = |c-x|`, with positive b and c.
    Nested { a: i8, b: u8, c: u8 },
    /// `|mx-a| = r - |mx-b|`, with positive slope m and nonnegative r.
    DistanceSum { m: u8, a: i8, b: i8, r: u8 },
    /// `a + b|c-sqrt(x+d)| > x`, b positive, c nonnegative, a+d > c².
    /// The upper endpoint in sqrt coordinates must be rational.
    Radical { a: i8, b: u8, c: u8, d: i8 },
}

pub(super) fn solve(eq: SchoolAbsolute) -> Result<Conclusion, CertError> {
    use SchoolAbsolute::*;
    match eq {
        Nested { a, b, c } if b > 0 && c > 0 => Ok(nested(a.into(), b.into(), c.into())),
        DistanceSum { m, a, b, r } if m > 0 => {
            let (m, a, b, r) = (i64::from(m), i64::from(a), i64::from(b), i64::from(r));
            // In mx coordinates the sum is |a-b| on the segment and
            // increases by twice the distance from it on either side.
            let gap = (a - b).abs();
            if gap == r && gap > 0 {
                return Ok(interval(
                    Some(fraction(a.min(b), m)),
                    fraction(a.max(b), m),
                    true,
                ));
            }
            let mut roots = vec![];
            if r >= gap {
                roots.push(fraction(a + b - r, 2 * m));
                if r > 0 {
                    roots.push(fraction(a + b + r, 2 * m));
                }
            }
            Ok(Conclusion::RootSet { roots })
        }
        Radical { a, b, c, d } if b > 0 => radical(a.into(), b.into(), c.into(), d.into()),
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn nested(a: i64, b: i64, c: i64) -> Conclusion {
    // x >= c would require a negative absolute value -c. Otherwise
    // y=2x-a gives ||y|-b|+y=c-a, which itself implies x <= c/2.
    // From left to right at -b, 0, b the pieces are -b, 2y+b, b, 2y-b.
    let k = c - a;
    if k == -b {
        return interval(None, fraction(a - b, 2), true);
    }
    if k == b {
        return interval(Some(fraction(a, 2)), fraction(a + b, 2), true);
    }
    let roots = if k < -b {
        vec![]
    } else if k < b {
        vec![fraction(a + c - b, 4)]
    } else {
        vec![fraction(a + c + b, 4)]
    };
    Conclusion::RootSet { roots }
}

fn radical(a: i64, b: i64, c: i64, d: i64) -> Result<Conclusion, CertError> {
    // t=sqrt(x+d) maps x>=-d bijectively to t>=0. On [0,c],
    // t² <= c² < a+d, so even the constant term suffices.
    if a + d <= c * c {
        return Err(CertError::UnsupportedOperator);
    }
    // Above c we need t²-bt+bc-a-d < 0. Its value at c is negative,
    // so only the larger root is on this branch, and equality is excluded.
    let t = rational_roots(1, -b, b * c - a - d)?
        .pop()
        .filter(|t| t.num > c * t.den)
        .ok_or(CertError::UnsupportedOperator)?;
    let den = t.den * t.den;
    Ok(interval(
        Some(fraction(-d, 1)),
        fraction(t.num * t.num - d * den, den),
        false,
    ))
}

fn interval(lo: Option<CertRat>, hi: CertRat, closed: bool) -> Conclusion {
    Conclusion::IntervalSet {
        intervals: vec![CertInterval {
            lower: CertBound {
                closed: lo.is_some(),
                value: lo,
            },
            upper: CertBound {
                value: Some(hi),
                closed,
            },
        }],
    }
}
