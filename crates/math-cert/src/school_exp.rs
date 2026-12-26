//! Real exponential substitutions with bounded integer parameters.
use super::{fraction, interval};
use crate::{CertBound, CertError, CertInterval, CertRat, Conclusion};
use serde::{Deserialize, Serialize};

/// Bases b and d (in reciprocal surds) are integers greater than one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "family", rename_all = "snake_case", deny_unknown_fields)]
pub enum SchoolExponential {
    /// `log_b(b^x-1) log_b(b^(x+1)-b)=n(n+1)`, n positive.
    LogProduct { b: u8, n: u8 },
    /// `sqrt(1+log_b x)+sqrt(4 log_(b²) x-2)=r`, integral log solution.
    RadicalLogSum { b: u8, r: u8 },
    /// `sqrt(d-√(d²-1))^x+sqrt(d+√(d²-1))^x=sum`, even integer roots.
    ReciprocalSurds { d: u8, sum: u16 },
    /// `x² b^(x-d)+b^(√x+d)=b^x+x² b^√x`, positive `d=n(n-1)`.
    Balance { b: u8, d: u8 },
    /// `1/(b^x-1)>1/(1-b^(x-1))`.
    ReciprocalDifference { b: u8 },
    /// `b^(x+p)-x^p b^x <= b^(p+r)-b^r x^p`, p positive and odd.
    SignProduct { b: u8, p: u8, r: u8 },
}

use SchoolExponential::*;

pub(super) fn exponent(eq: SchoolExponential) -> u32 {
    match eq {
        LogProduct { n, .. } => u32::from(n) + 1,
        Balance { d, .. } => d.into(),
        SignProduct { p, r, .. } => u32::from(p) + u32::from(r),
        _ => 0,
    }
}

pub(super) fn solve(eq: SchoolExponential, limit: u32) -> Result<Conclusion, CertError> {
    match eq {
        LogProduct { b, n } if b > 1 && n > 0 => {
            // On x>0 put t=log_b(b^x-1). The other factor is t+1,
            // so t=-n-1 or t=n. Each has exactly one inverse image.
            let b = i64::from(b);
            let small = power(b, u32::from(n) + 1)?;
            let large = small / b;
            Ok(Conclusion::LogRoots {
                base: CertRat::from_int(b),
                arguments: vec![fraction(small + 1, small), CertRat::from_int(large + 1)],
            })
        }
        RadicalLogSum { b, r } if b > 1 => radical_log_sum(b.into(), r.into(), limit),
        ReciprocalSurds { d, sum } if d > 1 => reciprocal_surds(d.into(), sum.into()),
        Balance { b, d } if b > 1 && d > 0 => balance(b.into(), d.into()),
        ReciprocalDifference { b } if b > 1 => Ok(reciprocal_difference(b.into())),
        SignProduct { b, p, r } if b > 1 && p % 2 == 1 => Ok(sign_product(b.into(), r.into())),
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn power(b: i64, exponent: u32) -> Result<i64, CertError> {
    b.checked_pow(exponent)
        .filter(|x| *x < i64::MAX)
        .ok_or(CertError::UnsupportedOperator)
}

fn roots(xs: &[i64]) -> Conclusion {
    Conclusion::RootSet {
        roots: xs.iter().copied().map(CertRat::from_int).collect(),
    }
}

fn radical_log_sum(b: i64, r: i64, limit: u32) -> Result<Conclusion, CertError> {
    // Both radicals increase on log_b(x)>=1; the minimum is √2.
    if r < 2 {
        return Ok(roots(&[]));
    }
    // u=√(1+log_b x) gives (u+r)²=2r²+4, with r-u >= 0.
    let d = 2 * r * r + 4;
    let u = d.isqrt() - r;
    if (u + r).pow(2) != d || u > r || u * u < 2 {
        return Err(CertError::UnsupportedOperator);
    }
    let exponent = u32::try_from(u * u - 1).map_err(|_| CertError::UnsupportedOperator)?;
    if exponent > limit {
        return Err(CertError::BudgetExceeded("school_algebra"));
    }
    Ok(roots(&[power(b, exponent)?]))
}

fn reciprocal_surds(d: i64, sum: i64) -> Result<Conclusion, CertError> {
    // For z=d+√(d²-1)>1, z^k+z^-k is strictly increasing on k>=0.
    // The recurrence reaches any u16 bound in at most 16 steps for d>=2.
    if sum < 2 {
        return Ok(roots(&[]));
    }
    if sum == 2 {
        return Ok(roots(&[0]));
    }
    let (mut prev, mut now, mut k) = (2, 2 * d, 1);
    while now < sum {
        (prev, now, k) = (now, 2 * d * now - prev, k + 1);
    }
    if now != sum {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(roots(&[-2 * k, 2 * k]))
}

fn balance(b: i64, d: i64) -> Result<Conclusion, CertError> {
    // (x²-b^d)(b^(x-d)-b^√x)=0 on x>=0. Only the positive
    // solution of t²-t-d=0 can equal t=√x.
    let n = (1 + (1 + 4 * d).isqrt()) / 2;
    if n * (n - 1) != d {
        return Err(CertError::UnsupportedOperator);
    }
    let first = power(
        b,
        u32::try_from(d / 2).map_err(|_| CertError::UnsupportedOperator)?,
    )?;
    let second = n * n;
    Ok(if first == second {
        roots(&[first])
    } else {
        roots(&[first.min(second), first.max(second)])
    })
}

fn reciprocal_difference(b: i64) -> Conclusion {
    // t=b^x>0 gives (2b-(b+1)t)/((t-1)(b-t))>0; 1<2b/(b+1)<b.
    let open = |value| CertBound {
        value,
        closed: false,
    };
    Conclusion::ExponentialIntervals {
        base: b,
        intervals: vec![
            CertInterval {
                lower: open(Some(CertRat::from_int(1))),
                upper: open(Some(fraction(2 * b, b + 1))),
            },
            CertInterval {
                lower: open(Some(CertRat::from_int(b))),
                upper: open(None),
            },
        ],
    }
}

fn sign_product(b: i64, r: i64) -> Conclusion {
    // (b^p-x^p)(b^x-b^r) <= 0. For odd p both individual powers are increasing.
    let mut first = interval(None, b.min(r), false);
    let inf = CertBound {
        value: None,
        closed: false,
    };
    if b == r {
        first.upper = inf;
        return Conclusion::IntervalSet {
            intervals: vec![first],
        };
    }
    first.upper.closed = true;
    let lower = CertBound {
        value: Some(CertRat::from_int(b.max(r))),
        closed: true,
    };
    Conclusion::IntervalSet {
        intervals: vec![first, CertInterval { lower, upper: inf }],
    }
}
