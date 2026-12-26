use super::{Answer, Bound, Expr, Interval, LOG, POWER, SymbolId, compare, reject_all, solve};

fn intervals(bounds: Vec<(Bound, Bound)>) -> Answer {
    Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: bounds
            .into_iter()
            .map(|(l, r)| Interval::new(l, r).expect("bounds"))
            .collect(),
    }
}

#[test]
fn normalization_cannot_hide_malformed_interval_answers() {
    let o = |n| Bound::open(Expr::int(n));
    let good = (o(2), o(5));
    let malformed = [
        intervals(vec![good.clone(), (o(6), o(1))]),
        intervals(vec![good.clone(), (o(3), o(3))]),
        intervals(vec![good.clone(), good]),
        intervals(vec![(o(2), o(4)), (o(3), o(5))]),
        intervals(vec![(o(2), Bound::closed(Expr::int(3))), (o(3), o(5))]),
    ];
    reject_all(LOG, malformed);
    let Answer::IntervalSet { var, mut intervals } = solve(POWER) else {
        panic!("intervals")
    };
    intervals.reverse();
    compare(POWER, Answer::IntervalSet { var, intervals }, false);
}

#[test]
fn absolute_value_endpoints_must_be_defined() {
    let span = |input| {
        intervals(vec![(
            Bound::open(super::expr(input)),
            Bound::open(Expr::int(5)),
        )])
    };
    compare(LOG, span("{abs({-2})}"), true);
    compare(LOG, span("{2+0*abs({root2({-1})})}"), false);
}

#[test]
fn strict_log_and_power_boundaries_are_exact() {
    let o = |n| Bound::open(Expr::int(n));
    let c = |n| Bound::closed(Expr::int(n));
    compare(LOG, intervals(vec![(o(2), o(5))]), true);
    reject_all(
        LOG,
        [intervals(vec![(c(2), o(5))]), intervals(vec![(o(2), c(5))])],
    );

    let half = Expr::rat(7, 2);
    let parts = vec![
        (Bound::neg_inf(), o(0)),
        (o(2), o(3)),
        (o(3), Bound::open(half.clone())),
        (o(4), Bound::pos_inf()),
    ];
    compare(POWER, intervals(parts.clone()), true);
    let mut bad = Vec::new();
    for i in 0..parts.len() {
        let mut missing = parts.clone();
        missing.remove(i);
        bad.push(intervals(missing));
    }
    for (i, replacement) in [
        (0, (Bound::neg_inf(), c(0))),
        (1, (c(2), o(3))),
        (2, (o(3), Bound::closed(half.clone()))),
        (3, (c(4), Bound::pos_inf())),
    ] {
        let mut changed = parts.clone();
        changed[i] = replacement;
        bad.push(intervals(changed));
    }
    bad.push(intervals(vec![
        parts[0].clone(),
        (o(2), Bound::open(half)),
        parts[3].clone(),
    ]));
    reject_all(POWER, bad);
}
