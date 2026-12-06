//! Kani total-order axiom proofs for `Ord` on `Expr` up to bounded tree depth.

use core::cmp::Ordering;

use crate::ast::{
    CoreNode, CoreNodeType, Expr, FuncKind, LimitDir, MathConst, RelOp, SymbolId, rank,
};
use crate::num::Rat;

fn any_const(tag: u8) -> Expr {
    Expr::constant(match tag {
        0 => MathConst::Pi,
        1 => MathConst::E,
        _ => MathConst::I,
    })
}

fn any_rel_op(tag: u8) -> RelOp {
    match tag {
        0 => RelOp::Eq,
        1 => RelOp::Lt,
        2 => RelOp::Le,
        3 => RelOp::Gt,
        4 => RelOp::Ge,
        _ => RelOp::Neq,
    }
}

fn any_limit_dir(tag: u8) -> LimitDir {
    match tag {
        0 => LimitDir::Both,
        1 => LimitDir::Left,
        _ => LimitDir::Right,
    }
}

fn assert_total_order_triple(a: &Expr, b: &Expr, c: &Expr) {
    // Cache each comparison once to keep CBMC symbolic execution linear.
    let aa = a.cmp(a);
    let ab = a.cmp(b);
    let ba = b.cmp(a);
    let bc = b.cmp(c);
    let ac = a.cmp(c);
    assert_eq!(aa, Ordering::Equal);
    assert_eq!(ab, ba.reverse());
    assert_eq!(a.partial_cmp(b), Some(ab));
    assert_eq!(a == b, ab == Ordering::Equal);
    if ab != Ordering::Greater && bc != Ordering::Greater {
        assert_ne!(ac, Ordering::Greater);
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn ord_int_leaves_satisfy_total_order_axioms() {
    let x: i8 = kani::any();
    let y: i8 = kani::any();
    let z: i8 = kani::any();
    kani::assume((-3..=3).contains(&x) && (-3..=3).contains(&y) && (-3..=3).contains(&z));
    let a = Expr::int(i64::from(x));
    let b = Expr::int(i64::from(y));
    let c = Expr::int(i64::from(z));
    assert_total_order_triple(&a, &b, &c);
    assert_eq!(a.cmp(&b), x.cmp(&y));
    core::mem::forget(a);
    core::mem::forget(b);
    core::mem::forget(c);
}

#[kani::proof]
#[kani::unwind(3)]
fn ord_rel_depth2_composites_satisfy_total_order_axioms() {
    let o1: u8 = kani::any();
    let o2: u8 = kani::any();
    let o3: u8 = kani::any();
    let c1: u8 = kani::any();
    let c2: u8 = kani::any();
    let c3: u8 = kani::any();
    kani::assume(o1 < 6 && o2 < 6 && o3 < 6 && c1 < 3 && c2 < 3 && c3 < 3);
    let a = Expr::rel(any_rel_op(o1), any_const(c1), any_const(c2));
    let b = Expr::rel(any_rel_op(o2), any_const(c2), any_const(c3));
    let c = Expr::rel(any_rel_op(o3), any_const(c3), any_const(c1));
    assert_total_order_triple(&a, &b, &c);
    core::mem::forget(a);
    core::mem::forget(b);
    core::mem::forget(c);
}

#[kani::proof]
#[kani::unwind(3)]
fn ord_limit_composites_satisfy_total_order_axioms() {
    let b1: u8 = kani::any();
    let b2: u8 = kani::any();
    let b3: u8 = kani::any();
    let d1: u8 = kani::any();
    let d2: u8 = kani::any();
    let d3: u8 = kani::any();
    kani::assume(b1 < 3 && b2 < 3 && b3 < 3 && d1 < 3 && d2 < 3 && d3 < 3);
    let a = Expr::Limit {
        body: Box::new(any_const(b1)),
        var: None,
        point: Box::new(any_const(d1)),
        dir: any_limit_dir(d1),
    };
    let b = Expr::Limit {
        body: Box::new(any_const(b2)),
        var: None,
        point: Box::new(any_const(d2)),
        dir: any_limit_dir(d2),
    };
    let c = Expr::Limit {
        body: Box::new(any_const(b3)),
        var: None,
        point: Box::new(any_const(d3)),
        dir: any_limit_dir(d3),
    };
    assert_total_order_triple(&a, &b, &c);
    core::mem::forget(a);
    core::mem::forget(b);
    core::mem::forget(c);
}

#[kani::proof]
#[kani::unwind(2)]
fn ord_rank_maps_all_nineteen_variants_injectively() {
    let pi = || Expr::constant(MathConst::Pi);
    let e = || Expr::constant(MathConst::E);
    let tag: u8 = kani::any();
    kani::assume(tag < 19);
    let expr = match tag {
        0 => Expr::int(0),
        1 => Expr::Rat(Rat::zero()),
        2 => pi(),
        3 => Expr::Symbol(SymbolId::new("x")),
        4 => Expr::pow(e(), pi()),
        5 => Expr::mul(vec![pi()]),
        6 => Expr::add(vec![pi()]),
        7 => Expr::func(FuncKind::Sin, vec![pi()]),
        8 => Expr::rel(RelOp::Eq, e(), pi()),
        9 => Expr::system(vec![pi()]),
        10 => Expr::Deriv {
            body: Box::new(pi()),
            var: None,
            order: 1,
        },
        11 => Expr::Limit {
            body: Box::new(pi()),
            var: None,
            point: Box::new(e()),
            dir: LimitDir::Both,
        },
        12 => Expr::Integral {
            body: Box::new(pi()),
            var: None,
            bounds: None,
        },
        13 => Expr::EvalBar {
            body: Box::new(pi()),
            var: None,
            lower: Box::new(e()),
            upper: Box::new(pi()),
        },
        14 => Expr::Sum {
            body: Box::new(pi()),
            var: SymbolId::new("k"),
            lower: Box::new(e()),
            upper: Box::new(pi()),
        },
        15 => Expr::matrix(vec![vec![pi()]]),
        16 => Expr::det(pi()),
        17 => Expr::func_call(SymbolId::new("f"), 0, vec![pi()]),
        _ => Expr::opaque(CoreNode::leaf(CoreNodeType::Variable, "x")),
    };
    assert_eq!(rank(&expr), tag);
    core::mem::forget(expr);
}

#[kani::proof]
#[kani::unwind(2)]
fn ord_cross_rank_is_strictly_antisymmetric_and_transitive() {
    let a = Expr::int(0);
    let b = Expr::constant(MathConst::Pi);
    let c = Expr::pow(Expr::constant(MathConst::E), Expr::constant(MathConst::Pi));
    assert_eq!(a.cmp(&b), Ordering::Less);
    assert_eq!(b.cmp(&a), Ordering::Greater);
    assert_eq!(b.cmp(&c), Ordering::Less);
    assert_eq!(a.cmp(&c), Ordering::Less);
    core::mem::forget(a);
    core::mem::forget(b);
    core::mem::forget(c);
}
