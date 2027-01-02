//! Exact graph samples. Only the presentation adapter may round coordinates.

use super::{Answer, QuadraticAnswer};
use rustmath::{
    Affine, AffineEquation, Budget, Enclosure, Error, Quadratic, QuadraticEquation, Rational as Q,
    Result,
};
use std::collections::BTreeSet;

const PARABOLA_STEPS: i64 = 16;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Point {
    pub x: Q,
    pub y: Q,
}

impl Point {
    fn on(line: &Affine, x: &Q, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            x: x.clone(),
            y: line.at(x, b)?,
        })
    }

    fn on_quadratic(curve: &Quadratic, x: &Q, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            x: x.clone(),
            y: curve.at(x, b)?,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Graph {
    pub horizontal: (Q, Q),
    pub vertical: (Q, Q),
    pub left: Vec<Point>,
    pub right: Vec<Point>,
    pub intersection: Option<Point>,
}

impl Graph {
    pub(crate) fn new(eq: &AffineEquation, answer: &Answer, b: &mut Budget) -> Result<Self> {
        let intersection = if let Answer::Unique { root, .. } = answer {
            let at = Point::on(&eq.left, root, b)?;
            if at.y != eq.right.at(root, b)? {
                return Err(Error::Invariant("intersection is off the second line"));
            }
            Some(at)
        } else {
            None
        };
        let radius = if let Some(at) = &intersection {
            at.x.abs().mul(&Q::ratio(3, 2)?, b)?.add(&Q::one(), b)?
        } else {
            Q::from(2)
        };
        let horizontal = (radius.neg(), radius);
        let sample = |line: &Affine, b: &mut Budget| -> Result<Vec<Point>> {
            let mut segment = vec![Point::on(line, &horizontal.0, b)?];
            segment.extend(intersection.iter().cloned());
            segment.push(Point::on(line, &horizontal.1, b)?);
            Ok(segment)
        };
        let left = sample(&eq.left, b)?;
        let right = sample(&eq.right, b)?;
        let vertical = vertical_bounds(&left, &right, b)?;
        Ok(Self {
            horizontal,
            vertical,
            left,
            right,
            intersection,
        })
    }
}

/// Exact rational samples of both quadratic/affine operands over a window
/// containing all vertices and real roots (including irrational root brackets).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuadraticGraph {
    pub horizontal: (Q, Q),
    pub vertical: (Q, Q),
    pub left: Vec<Point>,
    pub right: Vec<Point>,
    pub left_vertex: Option<Point>,
    pub right_vertex: Option<Point>,
    pub intersections: Vec<Point>,
}

impl QuadraticGraph {
    pub(crate) fn new(
        eq: &QuadraticEquation,
        answer: &QuadraticAnswer,
        b: &mut Budget,
    ) -> Result<Self> {
        let intersections = rational_intersections(eq, answer, b)?;
        let left_vertex = eq
            .left
            .vertex_x(b)?
            .map(|x| Point::on_quadratic(&eq.left, &x, b))
            .transpose()?;
        let right_vertex = eq
            .right
            .vertex_x(b)?
            .map(|x| Point::on_quadratic(&eq.right, &x, b))
            .transpose()?;
        let delta_vertex = eq.left.difference(&eq.right, b)?.vertex_x(b)?;
        let horizontal = horizontal_window(
            &intersections,
            left_vertex.as_ref(),
            right_vertex.as_ref(),
            delta_vertex.as_ref(),
            answer,
            b,
        )?;
        let xs = sample_grid(
            &horizontal,
            &intersections,
            left_vertex.as_ref(),
            right_vertex.as_ref(),
            delta_vertex.as_ref(),
            b,
        )?;
        let left = xs
            .iter()
            .map(|x| Point::on_quadratic(&eq.left, x, b))
            .collect::<Result<Vec<_>>>()?;
        let right = xs
            .iter()
            .map(|x| Point::on_quadratic(&eq.right, x, b))
            .collect::<Result<Vec<_>>>()?;
        let vertical = vertical_bounds(&left, &right, b)?;
        Ok(Self {
            horizontal,
            vertical,
            left,
            right,
            left_vertex,
            right_vertex,
            intersections,
        })
    }
}

fn point_on_both(eq: &QuadraticEquation, x: &Q, b: &mut Budget) -> Result<Point> {
    let at = Point::on_quadratic(&eq.left, x, b)?;
    if at.y != eq.right.at(x, b)? {
        return Err(Error::Invariant("intersection is off the second curve"));
    }
    Ok(at)
}

fn rational_intersections(
    eq: &QuadraticEquation,
    answer: &QuadraticAnswer,
    b: &mut Budget,
) -> Result<Vec<Point>> {
    match answer {
        QuadraticAnswer::TwoRational {
            roots: [r1, r2], ..
        } => Ok(vec![point_on_both(eq, r1, b)?, point_on_both(eq, r2, b)?]),
        QuadraticAnswer::Double { root, .. }
        | QuadraticAnswer::Linear(Answer::Unique { root, .. }) => {
            Ok(vec![point_on_both(eq, root, b)?])
        }
        QuadraticAnswer::TwoRadical { .. }
        | QuadraticAnswer::NoRealRoots { .. }
        | QuadraticAnswer::Linear(Answer::AllReals | Answer::Empty) => Ok(vec![]),
    }
}

fn horizontal_window(
    intersections: &[Point],
    left_vertex: Option<&Point>,
    right_vertex: Option<&Point>,
    delta_vertex: Option<&Q>,
    answer: &QuadraticAnswer,
    b: &mut Budget,
) -> Result<(Q, Q)> {
    let mut keys = Vec::new();
    keys.extend(intersections.iter().map(|p| p.x.clone()));
    if let Some(p) = left_vertex {
        keys.push(p.x.clone());
    }
    if let Some(p) = right_vertex {
        keys.push(p.x.clone());
    }
    if let Some(x) = delta_vertex {
        keys.push(x.clone());
    }
    if let QuadraticAnswer::TwoRadical {
        midpoint, radicand, ..
    } = answer
    {
        let bound = Enclosure::point(radicand.clone())
            .sqrt(4, b)?
            .upper()
            .clone();
        keys.push(midpoint.sub(&bound, b)?);
        keys.push(midpoint.add(&bound, b)?);
    }
    let first = keys
        .first()
        .ok_or(Error::Invariant("missing quadratic graph anchors"))?;
    let (lo, hi) = keys
        .iter()
        .fold((first, first), |(lo, hi), x| (lo.min(x), hi.max(x)));
    let span = hi.sub(lo, b)?;
    let pad = if span.is_zero() {
        Q::from(2)
    } else {
        span.div(&Q::from(2), b)?
    };
    Ok((lo.sub(&pad, b)?, hi.add(&pad, b)?))
}

fn sample_grid(
    horizontal: &(Q, Q),
    intersections: &[Point],
    left_vertex: Option<&Point>,
    right_vertex: Option<&Point>,
    delta_vertex: Option<&Q>,
    b: &mut Budget,
) -> Result<BTreeSet<Q>> {
    let mut xs = BTreeSet::new();
    let width = horizontal.1.sub(&horizontal.0, b)?;
    for k in 0..=PARABOLA_STEPS {
        let step = width.mul(&Q::ratio(k, PARABOLA_STEPS)?, b)?;
        xs.insert(horizontal.0.add(&step, b)?);
    }
    xs.extend(intersections.iter().map(|p| p.x.clone()));
    if let Some(p) = left_vertex {
        xs.insert(p.x.clone());
    }
    if let Some(p) = right_vertex {
        xs.insert(p.x.clone());
    }
    if let Some(x) = delta_vertex {
        xs.insert(x.clone());
    }
    Ok(xs)
}

fn vertical_bounds(left: &[Point], right: &[Point], b: &mut Budget) -> Result<(Q, Q)> {
    let mut ys = left.iter().chain(right).map(|p| &p.y);
    let first = ys
        .next()
        .ok_or(Error::Invariant("missing graph endpoints"))?;
    let (min, max) = ys.fold((first, first), |(lo, hi), y| (lo.min(y), hi.max(y)));
    let gap = if min == max {
        Q::one()
    } else {
        max.sub(min, b)?.div(&Q::from(8), b)?
    };
    Ok((min.sub(&gap, b)?, max.add(&gap, b)?))
}
