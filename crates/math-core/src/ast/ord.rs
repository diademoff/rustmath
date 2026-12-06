//! Pinned total order for [`Expr`] (PLAN §2.2).
//!
//! Rank: `Int < Rat < Const < Symbol < Pow < Mul < Add < Func < Rel < System
//! < Deriv < Limit < Integral < EvalBar < Sum < Matrix < Det < FuncCall < Opaque`.

use core::cmp::Ordering;

use super::Expr;

pub(crate) fn rank(expr: &Expr) -> u8 {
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
        Expr::Deriv { .. } => 10,
        Expr::Limit { .. } => 11,
        Expr::Integral { .. } => 12,
        Expr::EvalBar { .. } => 13,
        Expr::Sum { .. } => 14,
        Expr::Matrix(_) => 15,
        Expr::Det(_) => 16,
        Expr::FuncCall { .. } => 17,
        Expr::Opaque(_) => 18,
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
            (Self::Matrix(left), Self::Matrix(right)) => left.cmp(right),
            (Self::Det(left), Self::Det(right)) => left.cmp(right),
            (
                Self::FuncCall {
                    name: ln,
                    order: lo,
                    args: la,
                },
                Self::FuncCall {
                    name: rn,
                    order: ro,
                    args: ra,
                },
            ) => ln.cmp(rn).then_with(|| lo.cmp(ro)).then_with(|| la.cmp(ra)),
            (Self::Opaque(left), Self::Opaque(right)) => left.cmp(right),
            _ => cmp_calculus(self, other),
        }
    }
}

fn cmp_calculus(left: &Expr, right: &Expr) -> Ordering {
    debug_assert_eq!(rank(left), rank(right));
    match (left, right) {
        (Expr::Deriv { .. }, Expr::Deriv { .. }) => cmp_deriv(left, right),
        (Expr::Limit { .. }, Expr::Limit { .. }) => cmp_limit(left, right),
        (Expr::Integral { .. }, Expr::Integral { .. }) => cmp_integral(left, right),
        (Expr::EvalBar { .. }, Expr::EvalBar { .. }) => cmp_eval_bar(left, right),
        (Expr::Sum { .. }, Expr::Sum { .. }) => cmp_sum(left, right),
        _ => Ordering::Equal,
    }
}

fn cmp_sum(left: &Expr, right: &Expr) -> Ordering {
    match (left, right) {
        (
            Expr::Sum {
                body: lb,
                var: lv,
                lower: ll,
                upper: lu,
            },
            Expr::Sum {
                body: rb,
                var: rv,
                lower: rl,
                upper: ru,
            },
        ) => lb
            .cmp(rb)
            .then_with(|| lv.cmp(rv))
            .then_with(|| ll.cmp(rl))
            .then_with(|| lu.cmp(ru)),
        _ => Ordering::Equal,
    }
}

fn cmp_deriv(left: &Expr, right: &Expr) -> Ordering {
    match (left, right) {
        (
            Expr::Deriv {
                body: lb,
                var: lv,
                order: lo,
            },
            Expr::Deriv {
                body: rb,
                var: rv,
                order: ro,
            },
        ) => lb.cmp(rb).then_with(|| lv.cmp(rv)).then_with(|| lo.cmp(ro)),
        _ => Ordering::Equal,
    }
}

fn cmp_limit(left: &Expr, right: &Expr) -> Ordering {
    match (left, right) {
        (
            Expr::Limit {
                body: lb,
                var: lv,
                point: lp,
                dir: ld,
            },
            Expr::Limit {
                body: rb,
                var: rv,
                point: rp,
                dir: rd,
            },
        ) => lb
            .cmp(rb)
            .then_with(|| lv.cmp(rv))
            .then_with(|| lp.cmp(rp))
            .then_with(|| ld.cmp(rd)),
        _ => Ordering::Equal,
    }
}

fn cmp_integral(left: &Expr, right: &Expr) -> Ordering {
    match (left, right) {
        (
            Expr::Integral {
                body: lb,
                var: lv,
                bounds: lbounds,
            },
            Expr::Integral {
                body: rb,
                var: rv,
                bounds: rbounds,
            },
        ) => lb
            .cmp(rb)
            .then_with(|| lv.cmp(rv))
            .then_with(|| lbounds.cmp(rbounds)),
        _ => Ordering::Equal,
    }
}

fn cmp_eval_bar(left: &Expr, right: &Expr) -> Ordering {
    match (left, right) {
        (
            Expr::EvalBar {
                body: lb,
                var: lv,
                lower: ll,
                upper: lu,
            },
            Expr::EvalBar {
                body: rb,
                var: rv,
                lower: rl,
                upper: ru,
            },
        ) => lb
            .cmp(rb)
            .then_with(|| lv.cmp(rv))
            .then_with(|| ll.cmp(rl))
            .then_with(|| lu.cmp(ru)),
        _ => Ordering::Equal,
    }
}

impl PartialOrd for Expr {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
