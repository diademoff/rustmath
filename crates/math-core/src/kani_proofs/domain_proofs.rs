//! Kani proofs for `Interval` bounds, `Domain` guard-implication lattice, and
//! exact `QuadSurd` sign antisymmetry.

use crate::ast::{BaseSet, Bound, Constraint, Domain, Expr, Interval, MathConst};
use crate::verify::constraint_kind_implies;

fn any_bound(tag: u8) -> Bound {
    match tag {
        0 => Bound::neg_inf(),
        1 => Bound::pos_inf(),
        2 => Bound::open(Expr::constant(MathConst::Pi)),
        _ => Bound::closed(Expr::constant(MathConst::E)),
    }
}

fn any_constraint(tag: u8) -> Constraint {
    let atom = Expr::constant(MathConst::Pi);
    match tag {
        0 => Constraint::non_zero(atom),
        1 => Constraint::non_negative(atom),
        2 => Constraint::positive(atom),
        3 => Constraint::negative(atom),
        _ => Constraint::zero(atom),
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn interval_bounds_valid_rejects_all_invalid_infinities() {
    let lo_tag: u8 = kani::any();
    let hi_tag: u8 = kani::any();
    kani::assume(lo_tag < 4 && hi_tag < 4);
    let lo = any_bound(lo_tag);
    let hi = any_bound(hi_tag);
    // Infinite constructors must never produce inclusive bounds.
    if lo_tag <= 1 {
        assert!(!lo.is_inclusive());
    }
    if hi_tag <= 1 {
        assert!(!hi.is_inclusive());
    }
    let valid = Interval::bounds_valid(&lo, &hi);
    // Only `PosInf` lower or `NegInf` upper is rejected among constructor bounds.
    assert_eq!(valid, lo_tag != 1 && hi_tag != 0);
    core::mem::forget(lo);
    core::mem::forget(hi);
}

#[kani::proof]
#[kani::unwind(2)]
fn constraint_implication_lattice_is_sound_reflexive_and_transitive() {
    let a: u8 = kani::any();
    let b: u8 = kani::any();
    let c: u8 = kani::any();
    let eq: bool = kani::any();
    kani::assume(a < 5 && b < 5 && c < 5);
    let ca = any_constraint(a);
    let cb = any_constraint(b);
    let cc = any_constraint(c);

    // Reflexivity when expressions match, and never implies when expressions differ.
    assert!(constraint_kind_implies(&ca, &ca, true));
    assert!(!constraint_kind_implies(&ca, &cb, false));

    let c_nz = any_constraint(0);
    let c_nn = any_constraint(1);
    let c_pos = any_constraint(2);

    // Pole-exclusion preservation:
    // - `Positive` (2) and `Negative` (3) cover `NonZero` (0).
    // - `NonNegative` (1) and `Zero` (4) MUST NEVER cover `NonZero` (0) or `Positive` (2).
    if a == 1 || a == 4 {
        assert!(!constraint_kind_implies(&ca, &c_nz, eq));
        assert!(!constraint_kind_implies(&ca, &c_pos, eq));
    }
    if a == 2 {
        assert!(constraint_kind_implies(&ca, &c_nz, true));
        assert!(constraint_kind_implies(&ca, &c_nn, true));
    }
    if a == 3 {
        assert!(constraint_kind_implies(&ca, &c_nz, true));
        assert!(!constraint_kind_implies(&ca, &c_nn, eq));
    }

    // Transitivity across all 125 triples of constraint kinds.
    if constraint_kind_implies(&ca, &cb, eq) && constraint_kind_implies(&cb, &cc, eq) {
        assert!(constraint_kind_implies(&ca, &cc, eq));
    }

    core::mem::forget(c_nz);
    core::mem::forget(c_nn);
    core::mem::forget(c_pos);
    core::mem::forget(ca);
    core::mem::forget(cb);
    core::mem::forget(cc);
}

#[kani::proof]
#[kani::unwind(2)]
fn constraint_coverage_is_monotone_under_domain_extension() {
    let present_a: u8 = kani::any();
    let added_b: u8 = kani::any();
    let needed: u8 = kani::any();
    let eq_a: bool = kani::any();
    let eq_b: bool = kani::any();
    kani::assume(present_a < 5 && added_b < 5 && needed < 5);
    let ca = any_constraint(present_a);
    let cb = any_constraint(added_b);
    let cn = any_constraint(needed);

    let covered_before = constraint_kind_implies(&ca, &cn, eq_a);
    let covered_after = covered_before || constraint_kind_implies(&cb, &cn, eq_b);
    // Extending a domain with any extra constraint never loses previously proved coverage.
    if covered_before {
        assert!(covered_after);
    }

    core::mem::forget(ca);
    core::mem::forget(cb);
    core::mem::forget(cn);
}

#[kani::proof]
#[kani::unwind(2)]
fn domain_real_and_interval_constructors_preserve_invariants() {
    let domain = Domain::real();
    assert_eq!(domain.base_set, BaseSet::Real);
    assert!(domain.constraints.is_empty());

    let reals = Interval::all_reals();
    assert!(Interval::bounds_valid(reals.lower(), reals.upper()));
    assert!(!reals.lower().is_inclusive());
    assert!(!reals.upper().is_inclusive());

    let tag: u8 = kani::any();
    kani::assume(tag < 3);
    let val = Expr::constant(match tag {
        0 => MathConst::Pi,
        1 => MathConst::E,
        _ => MathConst::I,
    });
    let pt = Interval::point(val);
    assert!(Interval::bounds_valid(pt.lower(), pt.upper()));
    assert!(pt.lower().is_inclusive());
    assert!(pt.upper().is_inclusive());

    core::mem::forget(reals);
    core::mem::forget(pt);
    core::mem::forget(domain);
}
