//! Exhaustive cell masks on a small exact grid.

use super::num::RadNum;
use super::setop::{Card, RealSet};
use crate::num::Rat;

fn point(x: i64) -> RadNum {
    RadNum::from_rat(&Rat::from_i64(x))
}

#[test]
fn malformed_cell_partitions_are_rejected() {
    for cuts in [[point(2), point(0)], [point(1), point(1)]] {
        assert!(RealSet::from_cells(&cuts, &[true, false], &[false; 3]).is_none());
    }
    assert!(RealSet::from_cells(&[], &[], &[]).is_none());
    assert!(RealSet::from_cells(&[point(0)], &[], &[true, false]).is_none());
    assert_eq!(
        RealSet::from_cells(&[], &[], &[false]),
        Some(RealSet::empty())
    );
    assert_eq!(RealSet::from_cells(&[], &[], &[true]), Some(RealSet::all()));
}

#[test]
fn answer_assembly_rejects_repeated_cuts_even_if_no_cell_is_selected() {
    let zero = crate::canon::surd::QuadSurd::from_rat(&Rat::zero());
    assert!(
        super::roots::assemble_intervals(&[zero.clone(), zero], &[false; 3], &[false; 2]).is_none()
    );
}

#[test]
fn cell_masks_obey_pointwise_set_algebra() -> Result<(), &'static str> {
    for mask in 0_u8..32 {
        let holds = |i| mask & (1_u8 << i) != 0;
        let points = [holds(1), holds(3)];
        let open = [holds(0), holds(2), holds(4)];
        let set = RealSet::from_cells(&[point(-1), point(1)], &points, &open).ok_or("cells")?;
        let complement = set.complement().ok_or("complement")?;
        for i in 0..5 {
            let x = point(i - 2);
            assert_eq!(set.contains(&x), Some(holds(i)));
            assert_eq!(complement.contains(&x), Some(!holds(i)));
        }
        let card = if open.contains(&true) {
            Card::Infinite
        } else {
            Card::Finite(points.iter().filter(|&&b| b).count())
        };
        assert_eq!(set.card(), Some(card));
        if open[0] || open[2] {
            assert_eq!(set.int_card(), Some(Card::Infinite));
            assert!(set.int_members(3).is_none());
        } else {
            let members: Vec<_> = (-1..=1).filter(|x| holds(x + 2)).collect();
            assert_eq!(set.int_card(), Some(Card::Finite(members.len())));
            assert_eq!(set.int_members(3), Some(members));
        }
        assert_eq!(set.union(&complement), Some(RealSet::all()));
        assert_eq!(set.intersect(&complement), Some(RealSet::empty()));
        assert_eq!(set.diff(&complement), Some(set.clone()));
        assert_eq!(complement.complement(), Some(set));
    }
    Ok(())
}

#[test]
fn fractional_limits_and_equal_endpoints_use_exact_order() -> Result<(), &'static str> {
    let half = |n| {
        Rat::from_i64(n)
            .checked_div(&Rat::from_i64(2))
            .map(|r| RadNum::from_rat(&r))
    };
    let cuts = [
        half(-3).map_err(|_| "lower")?,
        half(1).map_err(|_| "upper")?,
    ];
    let set = RealSet::from_cells(&cuts, &[false, true], &[false, true, false]).ok_or("cells")?;
    assert_eq!(set.int_members(2), Some(vec![-1, 0]));
    assert!(set.int_members(1).is_none());
    let mut raw = set.ivs.clone();
    raw.extend(RealSet::point(cuts[0].clone()).ivs);
    raw.reverse();
    let merged = RealSet::from_raw(raw).ok_or("merge")?;
    assert_eq!(merged.ivs.len(), 1);
    assert_eq!(merged.contains(&cuts[0]), Some(true));
    assert_eq!(merged.contains(&cuts[1]), Some(true));
    Ok(())
}

#[test]
fn integer_parts_use_the_full_coordinate_range() {
    use crate::canon::interval::real_set::LatticePoint;
    for n in [i64::MIN, -9_999_999, -1, 0, 1, 9_999_999, i64::MAX] {
        assert_eq!(point(n).integer_part(), Some((n, true)));
    }
}
