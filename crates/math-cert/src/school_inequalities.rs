//! Exact sign partitions and principal square roots for the school algebra route.

use super::{fraction, gcd};
use crate::{CertBound, CertError, CertInterval, CertRat, Conclusion};

// Each cut is excluded by a domain condition or strict comparison. Cuts are 2*x;
// use 4*x for an exact interior probe. None denotes the corresponding infinity.
fn open_cells(cuts: &[Option<i64>], positive: impl Fn(i64) -> bool) -> Conclusion {
    let bound = |v: Option<i64>| CertBound {
        value: v.map(|t| fraction(t, 2)),
        closed: false,
    };
    let mut intervals = Vec::new();
    for pair in cuts.windows(2) {
        let (left, right) = (pair[0], pair[1]);
        let probe = match (left, right) {
            (Some(l), Some(r)) => l + r,
            (None, Some(r)) => 2 * r - 1,
            (Some(l), None) => 2 * l + 1,
            (None, None) => 0,
        };
        if positive(probe) {
            intervals.push(CertInterval {
                lower: bound(left),
                upper: bound(right),
            });
        }
    }
    Conclusion::IntervalSet { intervals }
}

pub(super) fn nested_log(n: u8) -> Result<Conclusion, CertError> {
    if n < 2 {
        return Err(CertError::UnsupportedOperator);
    }
    let n = i64::from(n);
    let a = n * (n + 1);
    // Both log bases and the radical argument require 0<x<A, x!=1. Since
    // x/A<1, the inner log must be in (0,1). Its endpoints occur at
    // A-x=1 or A-x=x², where x²+x-A=(x-n)(x+n+1).
    let cuts = [0, 1, n, a - 1, a].map(|x| Some(2 * x));
    Ok(open_cells(&cuts, |t| {
        let rad = 16 * a - 4 * t;
        if t < 4 {
            t * t < rad && rad < 16
        } else {
            16 < rad && rad < t * t
        }
    }))
}

pub(super) fn power(b: u8) -> Result<Conclusion, CertError> {
    if b < 3 {
        return Err(CertError::UnsupportedOperator);
    }
    let k = 2 * i64::from(b);
    // Exponent zeros: 0, b+1/2. Unit base: b±1. At x=b the exponent is
    // negative, so the zero base is a pole even though its neighbors solve.
    let cuts = [
        None,
        Some(0),
        Some(k - 2),
        Some(k),
        Some(k + 1),
        Some(k + 2),
        None,
    ];
    Ok(open_cells(&cuts, |t| {
        let base = (t - 2 * k).abs();
        let exponent = t * (t - 2 * (k + 1));
        base > 0 && (base - 4) * exponent > 0
    }))
}

// Return (s,r) with n=s²*r, r square-free. After removing all smaller factors,
// a remainder below p³ is prime or a product of two primes.
fn square_parts(mut n: i64) -> (i64, i64) {
    let (mut s, mut r, mut p) = (1, 1, 2);
    while p * p * p <= n {
        while n % (p * p) == 0 {
            s *= p;
            n /= p * p;
        }
        if n % p == 0 {
            r *= p;
            n /= p;
        }
        p += 1;
    }
    let root = n.isqrt();
    if root * root == n {
        (s * root, r)
    } else {
        (s, r * n)
    }
}

pub(super) fn surd_roots(p: i64, q: i64, disc: i64, u: i64, v: i64) -> Conclusion {
    let (s, radicand) = square_parts(disc);
    let den = 2 * p.abs();
    let offset = -q * p.signum();
    let g = gcd(gcd(offset.abs(), s), den);
    // At a root, A=B². Irrational B cannot equal 0 or 1, so only B>0 remains.
    let left = u * offset + v * den;
    let mut coefficients = Vec::new();
    for sign in [-1, 1] {
        let right = sign * u * s;
        let positive = if right > 0 {
            left >= 0 || left * left < right * right * radicand
        } else {
            left > 0 && left * left > right * right * radicand
        };
        if positive {
            coefficients.push(sign * s / g);
        }
    }
    if coefficients.is_empty() {
        return Conclusion::RootSet { roots: vec![] };
    }
    Conclusion::SurdRoots {
        offset: offset / g,
        coefficients,
        radicand,
        den: den / g,
    }
}

pub(super) fn radical_difference(a: u8, b: u8) -> Result<Conclusion, CertError> {
    if a == 0 || b == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    let (a, b) = (i64::from(a), i64::from(b));
    // On [-b,1/a] the difference strictly decreases from sqrt(1+ab)>1.
    // With y=sqrt(b+x)>=0, equality requires (a+1)y²+2y=ab.
    let d = a + 1;
    let disc = 1 + a * b * d;
    let den = d * d;
    let offset = 2 - b * d;
    // Only y=(sqrt(disc)-1)/d is positive. For x=(offset-2sqrt(disc))/den
    // check b+x=y² and 1-ax=(1+y)² in the basis (1,sqrt(disc)), scaled by den.
    let x = (offset, -2);
    if disc <= 1
        || (b * den + x.0, x.1) != (disc + 1, -2)
        || (den - a * x.0, -a * x.1) != (disc + a * a, 2 * a)
    {
        return Err(CertError::ConclusionMismatch);
    }
    let (s, radicand) = square_parts(disc);
    if radicand == 1 {
        let lower = CertBound {
            value: Some(CertRat::from_int(-b)),
            closed: true,
        };
        let upper = CertBound {
            value: Some(fraction(offset - 2 * s, den)),
            closed: false,
        };
        return Ok(Conclusion::IntervalSet {
            intervals: vec![CertInterval { lower, upper }],
        });
    }
    let g = gcd(gcd(offset.abs(), 2 * s), den);
    Ok(Conclusion::SurdInterval {
        lower: -b,
        offset: offset / g,
        coefficient: -2 * s / g,
        radicand,
        den: den / g,
    })
}
