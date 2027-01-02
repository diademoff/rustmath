use math_tutor::{Presentation, QuadraticAnswer, QuadraticLesson, quadratic};
use rustmath::{Budget, Enclosure, Error, Limits, Rational as Q, Result, Status};

#[test]
fn coefficient_grid_checks_answers_previews_steps_and_parabola_plots() -> Result<()> {
    let mut count = 0;
    for a1 in [-2, 0, 1, 2] {
        for a2 in [-1, 0, 1] {
            if a1 == 0 && a2 == 0 {
                continue;
            }
            for b1 in [-3, 0, 2] {
                for c1 in [-2, 1] {
                    for c2 in [-1, 3] {
                        check_grid_case(a1, b1, c1, a2, 1, c2)?;
                        count += 1;
                    }
                }
            }
        }
    }
    assert_eq!(count, 132);
    Ok(())
}

fn check_grid_case(a1: i64, b1: i64, c1: i64, a2: i64, b2: i64, c2: i64) -> Result<()> {
    let source =
        format!(r"\frac{{{a1}x^2+({b1})x+({c1})}}{{2}}=\frac{{{a2}x^2+({b2})x+({c2})}}{{3}}");
    let mut b = Budget::new(Limits::MOBILE);
    let lesson = quadratic(&source, Presentation::Full, &mut b)?
        .ok_or(Error::Invalid("expected quadratic lesson"))?;
    let preview = quadratic(&source, Presentation::Preview, &mut b)?
        .ok_or(Error::Invalid("expected quadratic preview"))?;
    assert_eq!(preview.answer(), lesson.answer(), "{source}");
    assert!(preview.graph().is_none() && preview.steps().is_empty());
    assert_eq!(preview.endpoint(), lesson.endpoint());
    assert_eq!(lesson.endpoint().conclusion().status, Status::Certified);

    let mut current = lesson.source();
    for step in lesson.steps() {
        assert_eq!(step.before(), current);
        assert!(step.proof().accepted());
        assert_ne!(step.before(), step.after());
        current = step.after();
    }

    let graph = lesson.graph().ok_or(Error::Invalid("missing graph"))?;
    assert_eq!(graph.left.len(), graph.right.len());
    assert!(graph.left.len() >= 17);
    assert_eq!(graph.left.first().map(|p| &p.x), Some(&graph.horizontal.0));
    assert_eq!(graph.left.last().map(|p| &p.x), Some(&graph.horizontal.1));
    for pair in graph.left.windows(2) {
        assert!(pair[0].x < pair[1].x);
    }
    for (curve, a, lin, c, scale) in [(&graph.left, a1, b1, c1, 2), (&graph.right, a2, b2, c2, 3)] {
        for p in curve {
            let x2 = p.x.mul(&p.x, &mut b)?;
            let at = x2
                .mul(&Q::from(a), &mut b)?
                .add(&p.x.mul(&Q::from(lin), &mut b)?, &mut b)?
                .add(&Q::from(c), &mut b)?;
            assert_eq!(at, p.y.mul(&Q::from(scale), &mut b)?, "{source}");
            assert!(graph.vertical.0 < p.y && p.y < graph.vertical.1);
        }
    }
    if a1 != 0 {
        let v = graph
            .left_vertex
            .as_ref()
            .ok_or(Error::Invalid("missing left vertex"))?;
        assert!(graph.left.contains(v));
    } else {
        assert!(graph.left_vertex.is_none());
    }
    if a2 != 0 {
        let v = graph
            .right_vertex
            .as_ref()
            .ok_or(Error::Invalid("missing right vertex"))?;
        assert!(graph.right.contains(v));
    } else {
        assert!(graph.right_vertex.is_none());
    }
    check_grid_answer(&lesson, &mut b, a1, b1, c1, a2, b2, c2)
}

#[allow(clippy::too_many_arguments)]
fn check_grid_answer(
    lesson: &QuadraticLesson,
    b: &mut Budget,
    a1: i64,
    b1: i64,
    c1: i64,
    a2: i64,
    b2: i64,
    c2: i64,
) -> Result<()> {
    let graph = lesson.graph().ok_or(Error::Invalid("missing graph"))?;
    let a = 3 * a1 - 2 * a2;
    let lin = 3 * b1 - 2 * b2;
    let c = 3 * c1 - 2 * c2;
    if a == 0 {
        assert!(matches!(lesson.answer(), QuadraticAnswer::Linear(_)));
        if lin == 0 {
            assert!(graph.intersections.is_empty());
        } else {
            let root = Q::ratio(-c, lin)?;
            assert_eq!(graph.intersections.len(), 1);
            assert_eq!(graph.intersections[0].x, root);
            assert!(graph.left.contains(&graph.intersections[0]));
            assert!(graph.right.contains(&graph.intersections[0]));
        }
        return Ok(());
    }
    let disc = lin * lin - 4 * a * c;
    match disc.cmp(&0) {
        std::cmp::Ordering::Less => {
            assert!(matches!(
                lesson.answer(),
                QuadraticAnswer::NoRealRoots { .. }
            ));
            assert!(graph.intersections.is_empty());
        }
        std::cmp::Ordering::Equal => {
            let QuadraticAnswer::Double { root, .. } = lesson.answer() else {
                return Err(Error::Invalid("expected double root"));
            };
            assert_eq!(root, &Q::ratio(-lin, 2 * a)?);
            assert_eq!(graph.intersections.len(), 1);
            assert_eq!(&graph.intersections[0].x, root);
        }
        std::cmp::Ordering::Greater => match lesson.answer() {
            QuadraticAnswer::TwoRational {
                roots: [r1, r2], ..
            } => {
                assert!(r1 < r2);
                assert_eq!(graph.intersections.len(), 2);
                assert_eq!(&graph.intersections[0].x, r1);
                assert_eq!(&graph.intersections[1].x, r2);
                assert!(graph.horizontal.0 < *r1 && *r2 < graph.horizontal.1);
            }
            QuadraticAnswer::TwoRadical {
                midpoint, radicand, ..
            } => {
                assert!(graph.intersections.is_empty());
                let bound = Enclosure::point(radicand.clone()).sqrt(8, b)?;
                let low_hi = midpoint.sub(bound.lower(), b)?;
                let low_lo = midpoint.sub(bound.upper(), b)?;
                let high_lo = midpoint.add(bound.lower(), b)?;
                let high_hi = midpoint.add(bound.upper(), b)?;
                assert!(graph.horizontal.0 < low_lo && low_hi < high_lo);
                assert!(high_hi < graph.horizontal.1);
            }
            _ => return Err(Error::Invalid("expected two real roots")),
        },
    }
    Ok(())
}
