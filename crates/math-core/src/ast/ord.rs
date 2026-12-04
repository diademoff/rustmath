//! Pinned total order for [`Expr`] (PLAN §2.2).
//!
//! Rank: `Int < Rat < Const < Symbol < Pow < Mul < Add < Func < Rel < System < Opaque`.

use core::cmp::Ordering;

use super::Expr;

fn rank(expr: &Expr) -> u8 {
    match expr {
        Expr::Int(_) => 0,
        Expr::Rat(_) => 1,
        Expr::Const(_) => 2,
        Expr::Symbol(_) => 3,
        Expr::Pow(_, _) => 4,
        Expr::Mul(_) => 5,
        Expr::Add(_) => 6,
        Expr::Func(_, _) => 7,
        Expr::Rel(_, _, _) => 8,
        Expr::System(_) => 9,
        Expr::Opaque(_) => 10,
    }
}

impl Ord for Expr {
    fn cmp(&self, other: &Self) -> Ordering {
        let by_rank = rank(self).cmp(&rank(other));
        if by_rank != Ordering::Equal {
            return by_rank;
        }
        match (self, other) {
            (Self::Int(left), Self::Int(right)) => left.cmp(right),
            (Self::Rat(left), Self::Rat(right)) => left.cmp(right),
            (Self::Const(left), Self::Const(right)) => left.cmp(right),
            (Self::Symbol(left), Self::Symbol(right)) => left.as_str().cmp(right.as_str()),
            (Self::Pow(lb, le), Self::Pow(rb, re)) => lb.cmp(rb).then_with(|| le.cmp(re)),
            (Self::Mul(left), Self::Mul(right)) => left.cmp(right),
            (Self::Add(left), Self::Add(right)) => left.cmp(right),
            (Self::Func(lk, la), Self::Func(rk, ra)) => lk.cmp(rk).then_with(|| la.cmp(ra)),
            (Self::Rel(lo, ll, lr), Self::Rel(ro, rl, rr)) => {
                lo.cmp(ro).then_with(|| ll.cmp(rl)).then_with(|| lr.cmp(rr))
            }
            (Self::System(left), Self::System(right)) => left.cmp(right),
            (Self::Opaque(left), Self::Opaque(right)) => left.cmp(right),
            _ => Ordering::Equal,
        }
    }
}

impl PartialOrd for Expr {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
