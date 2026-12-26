//! Exact periodic solutions. Angles are in radians; k is always positive.
use super::{CertError, Conclusion, fraction, rational_roots};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "family", rename_all = "snake_case", deny_unknown_fields)]
pub enum SchoolTrig {
    /// `|1-cos t| sin t/(1-cos t) = 4 sin²t cos t`, t=kx.
    CosHole { k: u8 },
    /// `log₂(a sin x-b cos x)+log₂(cos x)=0`, rational tangent roots.
    LogProduct { a: i8, b: i8 },
    /// `4^(sin x)+2^(n-2 sin x)=b`, n<=15; in-range roots in 4^(sin x)
    /// must be powers of two, and the quadratic must have no irrational roots.
    ExpSine { n: u8, b: u8 },
    /// `(sin x+√3 cos x) sin(kx)=2`.
    PeakProduct { k: u8 },
    /// `√(1+a²+sin²(kx))=sin x+a cos x`, a>=2.
    RadicalBound { a: u8, k: u8 },
    /// `sin(k cos x)=1/2`.
    SineCosine { k: u8 },
    /// `a-tan²(10π/3) cos(4(x-7π/2))+b sin(5π/2-2x)/cos²(9π/4)=0`,
    /// rational roots in cos(2x).
    ShiftedCosine { a: i8, b: i8 },
    /// `a+b sin x+c cos²x=0`, cos x>=0; rational roots in sin x.
    SineHalfPlane { a: i8, b: i8, c: i8 },
    /// `tan x tan z=a`, `tan y tan z=b`, `x+y+z=π`, a,b positive.
    TanSum { a: u8, b: u8 },
}

pub(super) fn solve(eq: SchoolTrig) -> Result<Conclusion, CertError> {
    use SchoolTrig::*;
    Ok(match eq {
        CosHole { k } if k > 0 => {
            // Exclude t=0 mod 2π. Then sin t=0 or sin(2t)=1/2.
            let mut offsets = vec![12];
            for base in [1, 5] {
                offsets.extend([base, base + 12]);
            }
            offsets.sort_unstable();
            Conclusion::PiGrid {
                den: 12 * i64::from(k),
                period: 24,
                offsets,
            }
        }
        LogProduct { a, b } => {
            // Positive cosine and product one imply both log guards.
            // Divide by cos²x to get tan²x-a tan x+b+1=0.
            Conclusion::AtanGrid {
                values: rational_roots(1, -i64::from(a), i64::from(b) + 1)?,
            }
        }
        ExpSine { n, b } if n <= 15 => exp_sine(n, b)?,
        PeakProduct { k } if k > 0 => {
            // sin(x+π/3) and sin(kx) must attain the same signed extremum.
            let offsets = [1, 7]
                .into_iter()
                .filter(|&r| (r * i64::from(k)) % 12 == r + 2)
                .collect();
            Conclusion::PiGrid {
                den: 6,
                period: 12,
                offsets,
            }
        }
        RadicalBound { a, k } if a >= 2 && k > 0 => {
            // Cauchy equality forces cos(2x)=(a²-1)/(a²+1) in (1/2,1).
            // But sin(kx)=0 makes exp(2ix) a root of unity, so rational
            // 2cos(2x) is an algebraic integer and hence an integer.
            Conclusion::RootSet { roots: vec![] }
        }
        SineCosine { k } if k > 0 => sine_cosine(i64::from(k))?,
        ShiftedCosine { a, b } => shifted_cosine(a, b)?,
        SineHalfPlane { a, b, c } => sine_half_plane(a, b, c)?,
        TanSum { a, b } if a > 0 && b > 0 => {
            // With t=tan z, sin(x+y+z)=0 iff a/t+b/t+t=ab/t.
            // Thus t²=ab-a-b. All signs agree; fixing z=π-x-y selects
            // the unique lift of z modulo π with the required tangent.
            tan_sum(i64::from(a), i64::from(b))
        }
        _ => return Err(CertError::UnsupportedOperator),
    })
}

fn tan_sum(a: i64, b: i64) -> Conclusion {
    let d = a * b - a - b;
    if d <= 0 {
        return Conclusion::TanSumGrid { squares: vec![] };
    }
    Conclusion::TanSumGrid {
        squares: vec![[fraction(a * a, d), fraction(b * b, d)]],
    }
}

fn exp_sine(n: u8, b: u8) -> Result<Conclusion, CertError> {
    // t=4^(sin x) lies in [1/4,4]. Match 4t=2^j so 2 sin x=j-2.
    let mut offsets = Vec::new();
    for t in rational_roots(1, -i64::from(b), 1_i64 << n)? {
        if 4 * t.num < t.den || t.num > 4 * t.den {
            continue;
        }
        let j = (0..=4)
            .find(|&j| 4 * t.num == t.den << j)
            .ok_or(CertError::UnsupportedOperator)?;
        let r: i64 = [-3, -1, 0, 1, 3][j];
        offsets.extend([r.rem_euclid(12), 6 - r]);
    }
    offsets.sort_unstable();
    offsets.dedup();
    Ok(Conclusion::PiGrid {
        den: 6,
        period: 12,
        offsets,
    })
}

fn sine_cosine(k: i64) -> Result<Conclusion, CertError> {
    // k cos x=rπ/6. Use 333/106 < π < 355/113, refusing ambiguous cuts.
    let den = 6 * k;
    let mut offsets = Vec::new();
    for r in -den..=den {
        if !matches!(r.rem_euclid(12), 1 | 5) || r.abs() * 333 >= den * 106 {
            continue;
        }
        if r.abs() * 355 > den * 113 {
            return Err(CertError::UnsupportedOperator);
        }
        offsets.push(r);
    }
    Ok(Conclusion::AcosPiGrid { den, offsets })
}

fn shifted_cosine(a: i8, b: i8) -> Result<Conclusion, CertError> {
    // The squared constants are 3 and 1/2; cos(4x)=2cos²(2x)-1.
    let mut values = rational_roots(-6, 2 * i64::from(b), i64::from(a) + 3)?;
    values.retain(|v| v.num.abs() <= v.den);
    Ok(Conclusion::AcosHalfGrid { values })
}

fn sine_half_plane(a: i8, b: i8, c: i8) -> Result<Conclusion, CertError> {
    // On the closed right semicircle principal asin is the unique inverse.
    let c = i64::from(c);
    let mut values = rational_roots(-c, b.into(), i64::from(a) + c)?;
    values.retain(|v| v.num.abs() <= v.den);
    Ok(Conclusion::AsinGrid { values })
}
