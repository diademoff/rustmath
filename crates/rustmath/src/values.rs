//! Exact values at the boundary between two checked questions.
//! The proof covers the partition. Comparison and point lookup are
//! budgeted library computations on that partition.

use crate::{
    Budget, Checked, Enclosure, Error, Goal, Order, Rational, Result, State, Status, latex,
    present::coefficient,
};
use math_algebra::Poly;
use math_cert::real::{Location, Point};
use std::cmp::Ordering;

/// An exact real algebraic number. The same number can have many valid
/// definitions. Use `try_cmp` for mathematical equality.
#[derive(Clone, Debug)]
pub struct ExactReal(pub(crate) math_algebra::ExactReal);

impl From<Rational> for ExactReal {
    fn from(value: Rational) -> Self {
        Self(math_algebra::ExactReal::rational(value))
    }
}

impl ExactReal {
    pub fn as_rational(&self) -> Option<&Rational> {
        self.0.as_rational()
    }

    /// A monic square-free polynomial in `t` for an irrational root.
    /// Additional factors are permitted. Use `isolator` to select the root.
    pub fn defining_polynomial(&self, b: &mut Budget) -> Result<Option<String>> {
        b.check()?;
        self.0
            .defining_polynomial()
            .map(|p| Ok(latex(&p.to_expr("t", b)?, b)?))
            .transpose()
    }

    /// A singleton for a rational or strict bounds for an irrational.
    pub fn isolator(&self) -> Enclosure {
        self.0.isolator()
    }

    /// Width at most 2^-bits whenever refinement succeeds.
    pub fn enclose(&self, bits: u32, b: &mut Budget) -> Result<Enclosure> {
        Ok(self.0.enclose(bits, b)?)
    }

    pub fn sign(&self, b: &mut Budget) -> Result<Ordering> {
        Ok(self.0.sign(b)?)
    }

    pub fn try_cmp(&self, other: &Self, b: &mut Budget) -> Result<Ordering> {
        Ok(self.0.try_cmp(&other.0, b)?)
    }

    pub fn neg(&self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.neg(b)?))
    }

    pub fn abs(&self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.abs(b)?))
    }

    pub fn inv(&self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.inv(b)?))
    }

    pub fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.add(&other.0, b)?))
    }

    pub fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.sub(&other.0, b)?))
    }

    pub fn mul(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.mul(&other.0, b)?))
    }

    pub fn div(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.div(&other.0, b)?))
    }

    pub fn pow(&self, exponent: i64, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.pow(exponent, b)?))
    }

    pub fn sqrt(&self, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.sqrt(b)?))
    }

    pub fn nth_root(&self, degree: u64, b: &mut Budget) -> Result<Self> {
        Ok(Self(self.0.nth_root(degree, b)?))
    }

    pub(crate) fn from_point(point: &Point, b: &mut Budget) -> Result<Self> {
        match point {
            Point::Rational { value } => Ok(coefficient(value, b)?.into()),
            Point::Isolated {
                polynomial,
                lower,
                upper,
            } => {
                b.reserve(polynomial.len().saturating_mul(size_of::<Rational>()))?;
                let coeff = polynomial
                    .iter()
                    .map(|q| coefficient(q, b))
                    .collect::<Result<Vec<_>>>()?;
                let range = Enclosure::new(coefficient(lower, b)?, coefficient(upper, b)?)?;
                Ok(Self(math_algebra::ExactReal::isolated(
                    &Poly::from_coefficients(coeff),
                    range,
                    b,
                )?))
            }
        }
    }
}

/// Values of the checked operands at the requested point. Outside the
/// premises there is no assertion, even if an expression is defined there.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AtPoint {
    OutsideAssumptions,
    Admitted {
        left: State,
        right: State,
        order: Order,
    },
}

impl Checked {
    /// Distinct solutions in increasing order for a certified solve query.
    /// `None` denotes an infinite set. The empty set is `Some(vec![])`.
    pub fn finite_solutions(&self, b: &mut Budget) -> Result<Option<Vec<ExactReal>>> {
        self.finite(b, ExactReal::from_point)
    }

    /// The same finite solution set as copyable point descriptors. This
    /// projection does not isolate roots again or run algebraic search.
    pub fn solution_points(&self, b: &mut Budget) -> Result<Option<Vec<String>>> {
        self.finite(b, |point, b| {
            let text = crate::present::descriptor(point, b)?;
            b.output(text.len())?;
            Ok(text)
        })
    }

    fn finite<T>(
        &self,
        b: &mut Budget,
        mut project: impl FnMut(&Point, &mut Budget) -> Result<T>,
    ) -> Result<Option<Vec<T>>> {
        b.check()?;
        let proof = self.certificate();
        if proof.request.goal != Goal::Solve || self.conclusion().status != Status::Certified {
            return Err(Error::Invalid("requires a certified solve result"));
        }
        let solutions = proof
            .report
            .cells
            .iter()
            .filter(|c| c.admitted && c.left == State::True);
        b.work(proof.report.cells.len() as u64)?;
        if solutions
            .clone()
            .any(|c| matches!(c.location, Location::Interior { .. }))
        {
            return Ok(None);
        }
        let mut values = Vec::new();
        for cell in solutions {
            let Location::Boundary { index } = cell.location else {
                return Err(Error::Invariant("unexpected interval in finite set"));
            };
            let point = proof
                .witness
                .points
                .get(index)
                .ok_or(Error::Invariant("missing root"))?;
            b.reserve(size_of::<T>())?;
            values.push(project(point, b)?);
        }
        Ok(Some(values))
    }

    /// Locate an exact real on an independently replayed partition. A
    /// boundary belongs to its own cell, including a hole in the domain.
    pub fn at(&self, x: &ExactReal, b: &mut Budget) -> Result<AtPoint> {
        let proof = self.certificate();
        let index = cell_index(&proof.witness.points, x, b)?;
        let cell = proof
            .report
            .cells
            .get(index)
            .ok_or(Error::Invariant("missing cell"))?;
        if !cell.admitted {
            return Ok(AtPoint::OutsideAssumptions);
        }
        Ok(AtPoint::Admitted {
            left: cell.left,
            right: cell.right,
            order: cell.order,
        })
    }
}

/// Index of the open interval or boundary containing an exact real.
pub(crate) fn cell_index(points: &[Point], x: &ExactReal, b: &mut Budget) -> Result<usize> {
    b.work(1)?;
    let (mut lo, mut hi) = (0, points.len());
    let index = loop {
        if lo == hi {
            break 2 * lo;
        }
        let mid = lo + (hi - lo) / 2;
        let y = ExactReal::from_point(&points[mid], b)?;
        match x.try_cmp(&y, b)? {
            Ordering::Less => hi = mid,
            Ordering::Greater => lo = mid + 1,
            Ordering::Equal => break 2 * mid + 1,
        }
    };
    Ok(index)
}
