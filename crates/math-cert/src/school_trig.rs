//! Exact residues for principal radicals and inverse cosine.
use super::{CertError, Conclusion, gcd};

pub(super) fn guarded_product(k: u8, p: u8, q: u8) -> Result<Conclusion, CertError> {
    let (p, q) = (i64::from(p), i64::from(q));
    if k == 0 || q == 0 || p >= 2 * q || gcd(p, q) != 1 {
        return Err(CertError::UnsupportedOperator);
    }
    // Measure kx in π/d ticks. The radical vanishes at shifted angles 0 and π.
    let d = 3 * q / gcd(3, q);
    let period = 2 * d;
    let shift = p * (d / q);
    let mut offsets = vec![(-shift).rem_euclid(period), (d - shift).rem_euclid(period)];
    for r in [2 * d / 3, 4 * d / 3] {
        // A zero of the cosine factor is legal only on the closed upper semicircle.
        if (r + shift) % period <= d {
            offsets.push(r);
        }
    }
    offsets.sort_unstable();
    offsets.dedup();
    Ok(Conclusion::PiGrid {
        den: d * i64::from(k),
        period,
        offsets,
    })
}

pub(super) fn radical_sine(k: u8, a: u8) -> Result<Conclusion, CertError> {
    if k == 0 || a == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    // With c=cos(kx), squaring gives (1-c)(2+2c-a)=0.
    // sin(kx)>=0 selects the unique angle in [0,π] for each admissible c.
    let offsets = match a {
        1 => vec![0, 4],
        2 => vec![0, 3],
        3 => vec![0, 2],
        _ => vec![0], // a=4 repeats c=1; larger a gives c>1.
    };
    Ok(Conclusion::PiGrid {
        den: 6 * i64::from(k),
        period: 12,
        offsets,
    })
}

pub(super) fn acos_sine(k: u8) -> Result<Conclusion, CertError> {
    if k == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    // acos is bijective onto [0,π]. Neither endpoint gives sine 1/2.
    let den = 6 * i64::from(k);
    let offsets = (1..den).filter(|r| matches!(r % 12, 1 | 5)).collect();
    Ok(Conclusion::CosGrid { den, offsets })
}

pub(super) fn radical_cos_system(k: u8, l: u8) -> Result<Conclusion, CertError> {
    if k == 0 || l == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    // sin(kx)=0 would force cos(2ly)=-2. Thus cos(ly)=0, so cos(2ly)=-1
    // and sin²(kx)=1/2. The radical requires the positive sine.
    Ok(Conclusion::PiPairGrid {
        dens: [4 * i64::from(k), 2 * i64::from(l)],
        periods: [8, 2],
        pairs: vec![[1, 1], [3, 1]],
    })
}
