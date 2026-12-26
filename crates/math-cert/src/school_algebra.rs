//! Complete real solution sets for fixed school algebra forms, without solver evidence.
use crate::{
    BaseSet, Budget, CertBound, CertError, CertInterval, CertRat, Claim, Completeness, Conclusion,
    Verdict, Witness,
};
use serde::{Deserialize, Serialize};

#[path = "school_inequalities.rs"]
mod inequalities;

/// Positive byte parameters except for signed polynomial coefficients. Targets are
/// exactly `["x"]` or, for `SinTan`, `["x","y"]`. All angles are in radians.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "family", rename_all = "snake_case", deny_unknown_fields)]
pub enum SchoolEquation {
    /// `log_{x/A}(log_x(sqrt(A-x))) > 0`, A=n(n+1), n >= 2.
    NestedLog { n: u8 },
    /// `|x-b|^(2x²-(2b+1)x) > 1`, b >= 3.
    Power { b: u8 },
    /// `sqrt(1-a*x)-sqrt(b+x) > 1`.
    RadicalDifference { a: u8, b: u8 },
    /// `c*u^(2x)+b*(uv)^x+a*v^(2x)=0`, coefficients [c,b,a], a != 0,
    /// 0 < u < v. The substituted quadratic must have no irrational real roots.
    ExpQuadratic { u: u8, v: u8, coeffs: [i8; 3] },
    /// `x^log_{√x}(a*x) = b²`.
    LogPower { a: u8, b: u8 },
    /// `log_B(A)=2`, A and B in ascending powers of x. B must be nonconstant;
    /// A-B² must be nonzero with no irrational real roots.
    LogSquare { arg: [i8; 3], base: [i8; 2] },
    /// `a^(x-1)/(b^x-1) < 0`, b > 1.
    ExpRatio { a: u8, b: u8 },
    /// `(a+x)^(1/4)+(a-x)^(1/4)=b`, principal roots; excludes `2a < b⁴ < 16a`.
    FourthSum { a: u8, b: u8 },
    /// `|x²-a²|+|b²-x²|=b²-a²`, a < b.
    AbsSquares { a: u8, b: u8 },
    /// `|sin(kx)|/sin(kx) = 1-cos(2kx)`.
    SinRatio { k: u8 },
    /// `a√2 cos(x⁸+x⁷+1)=b`, b² > 2a².
    CosBound { a: u8, b: u8 },
    /// `sin(k acot(x))=1` with principal acot in (0,π).
    AcotSine { k: u8 },
    /// `sin(2x)+cos(x)+2sin(x)=-1` on `0 < x < n`.
    SinCosWindow { n: u8 },
    /// `sin(kx)+tan(y)=0`, `sin²(kx)+tan²(y)=1`.
    SinTan { k: u8 },
}

use SchoolEquation::*;

pub(crate) fn verify(
    eq: SchoolEquation,
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(witness, Witness::SchoolAlgebraQ {}) {
        return Err(CertError::RouteMismatch);
    }
    let targets: &[&str] = if matches!(eq, SinTan { .. }) {
        &["x", "y"]
    } else {
        &["x"]
    };
    if claim.targets != targets
        || claim.base_set != BaseSet::Reals
        || claim.completeness != Completeness::Complete
        || !claim.assumptions.is_empty()
        || !claim.domain_restrictions.is_empty()
    {
        return Err(CertError::ProblemConclusionMismatch);
    }
    // Reserve fixed descriptor work plus an upper bound on grid enumeration.
    let nodes = 16
        + match eq {
            AcotSine { k } | SinCosWindow { n: k } => 2 * usize::from(k),
            // Cube-root trial division on a < 2^24 radicand, plus repeated factors.
            RadicalDifference { .. } => 256 + 24,
            _ => 0,
        };
    if budget.max_nodes < nodes
        || budget.max_depth < 2
        || budget.max_int_bits < 64
        || budget.max_degree < 8
        || budget.max_exponent < 8
    {
        return Err(CertError::BudgetExceeded("school_algebra"));
    }
    let answer = match eq {
        NestedLog { n } => inequalities::nested_log(n)?,
        Power { b } => inequalities::power(b)?,
        RadicalDifference { a, b } => inequalities::radical_difference(a, b)?,
        ExpQuadratic { u, v, coeffs } => exp_quadratic(u, v, coeffs.map(i64::from))?,
        LogSquare { arg, base } => log_square(arg.map(i64::from), base.map(i64::from))?,
        LogPower { a, b }
        | ExpRatio { a, b }
        | FourthSum { a, b }
        | AbsSquares { a, b }
        | CosBound { a, b } => algebra(eq, a.into(), b.into())?,
        SinRatio { k } | AcotSine { k } | SinCosWindow { n: k } | SinTan { k } => {
            trig(eq, k.into())?
        }
    };
    if answer != claim.conclusion {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(Verdict::Accepted)
}

fn interval(lo: Option<i64>, hi: i64, closed: bool) -> CertInterval {
    CertInterval {
        lower: CertBound {
            value: lo.map(CertRat::from_int),
            closed,
        },
        upper: CertBound {
            value: Some(CertRat::from_int(hi)),
            closed,
        },
    }
}

fn algebra(eq: SchoolEquation, a: i64, b: i64) -> Result<Conclusion, CertError> {
    if a == 0 || b == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    let roots = match eq {
        // On x>0, x!=1 the left side equals (ax)² by change of base.
        LogPower { .. } if a != b => vec![fraction(b, a)],
        LogPower { .. } => vec![],
        // Positive numerator; strictly increasing denominator vanishes at zero.
        ExpRatio { .. } if b > 1 => {
            return Ok(Conclusion::IntervalSet {
                intervals: vec![interval(None, 0, false)],
            });
        }
        // Equality in the triangle inequality iff x² lies between a² and b².
        AbsSquares { .. } if a < b => {
            return Ok(Conclusion::IntervalSet {
                intervals: vec![interval(Some(-b), -a, true), interval(Some(a), b, true)],
            });
        }
        // Strict concavity and symmetry on [-a,a]: minimum at ±a, maximum at 0.
        FourthSum { .. } if b.pow(4) == 2 * a => vec![CertRat::from_int(-a), CertRat::from_int(a)],
        FourthSum { .. } if b.pow(4) == 16 * a => vec![CertRat::from_int(0)],
        FourthSum { .. } if b.pow(4) < 2 * a || b.pow(4) > 16 * a => vec![],
        CosBound { .. } if b * b > 2 * a * a => vec![],
        _ => return Err(CertError::UnsupportedOperator),
    };
    Ok(Conclusion::RootSet { roots })
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

// Nonzero denominator by construction. Reduce before structural comparison.
fn fraction(n: i64, d: i64) -> CertRat {
    let a = gcd(n.abs(), d.abs());
    CertRat::new(n * d.signum() / a, d.abs() / a)
}

fn rational_roots(p: i64, q: i64, r: i64) -> Result<Vec<CertRat>, CertError> {
    // Signed byte inputs keep coefficients below 2^16 and discriminant below 2^35;
    // candidate numerator/denominator below 2^19 leave room for exact substitution.
    if p == 0 && q == 0 && r == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    let disc = q * q - 4 * p * r;
    let mut roots = if p == 0 {
        if q == 0 {
            vec![]
        } else {
            vec![fraction(-r, q)]
        }
    } else if disc < 0 {
        vec![]
    } else {
        let s = disc.isqrt();
        if s * s != disc {
            return Err(CertError::UnsupportedOperator);
        }
        // Order by value, even when p is negative.
        let t = s * p.signum();
        vec![fraction(-q - t, 2 * p), fraction(-q + t, 2 * p)]
    };
    roots.dedup();
    Ok(roots)
}

fn exp_quadratic(u: u8, v: u8, [c, b, a]: [i64; 3]) -> Result<Conclusion, CertError> {
    if u == 0 || u >= v || a == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    // Divide by u^(2x)>0. t=(v/u)^x is an increasing bijection R -> (0,+inf).
    let mut arguments = rational_roots(a, b, c)?;
    arguments.retain(|t| t.num > 0);
    for t in &arguments {
        let (n, d) = (t.num, t.den);
        if c * d * d + b * n * d + a * n * n != 0 {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(Conclusion::LogRoots {
        base: fraction(v.into(), u.into()),
        arguments,
    })
}

fn log_square([c, b, a]: [i64; 3], [v, u]: [i64; 2]) -> Result<Conclusion, CertError> {
    if u == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    let mut roots = rational_roots(a - u * u, b - 2 * u * v, c - v * v)?;
    roots.retain(|x| {
        let (n, d) = (x.num, x.den);
        let arg = a * n * n + b * n * d + c * d * d;
        let base = u * n + v * d;
        arg > 0 && base > 0 && base != d && arg == base * base
    });
    Ok(Conclusion::RootSet { roots })
}

fn trig(eq: SchoolEquation, k: i64) -> Result<Conclusion, CertError> {
    if k == 0 {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(match eq {
        // RHS is nonnegative, so sin(kx)>0 and 2sin²(kx)=1.
        SinRatio { .. } => Conclusion::PiGrid {
            den: 4 * k,
            period: 8,
            offsets: vec![1, 3],
        },
        // 2k*acot(x)/π = 1 mod 4, strictly between 0 and 2k.
        AcotSine { .. } => Conclusion::CotGrid {
            den: 2 * k,
            offsets: (1..2 * k).step_by(4).collect(),
        },
        // tan(y)=-sin(kx), hence 2sin²(kx)=1. atan gives no tangent poles.
        SinTan { .. } => Conclusion::SinTanGrid {
            den: 4 * k,
            x_period: 8,
            y_period: 1,
            pairs: vec![[1, -1], [3, -1], [5, 1], [7, 1]],
        },
        SinCosWindow { .. } => {
            // (2sin(x)+1)(cos(x)+1)=0. π>3 bounds the search by 2k ticks.
            let mut offsets = Vec::new();
            for i in (1..2 * k).filter(|i| matches!(i % 12, 6 | 7 | 11)) {
                // 333/106 < π < 355/113; reject any inconclusive comparison.
                if 355 * i <= 6 * k * 113 {
                    offsets.push(i);
                } else if 333 * i < 6 * k * 106 {
                    return Err(CertError::UnsupportedOperator);
                }
            }
            Conclusion::PiGrid {
                den: 6,
                period: 0,
                offsets,
            }
        }
        _ => return Err(CertError::UnsupportedOperator),
    })
}
