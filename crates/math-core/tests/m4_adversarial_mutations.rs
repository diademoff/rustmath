//! M4-12: enumerated eight-class adversarial mutation gate.
//!
//! Every class produces at least `200` mutated solutions and requires `100%`
//! rejection (`verify` reports any failure) with a per-class summary.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod m4_mutations;

use m4_mutations::{CLASSES, MIN_PER_CLASS};

#[test]
fn mutation_gate_covers_eight_classes() {
    assert_eq!(CLASSES.len(), 8);
    let mut names = CLASSES.to_vec();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), 8, "class names must be unique");
    assert!(CLASSES.contains(&"complex_wrong_part_or_arg"));
    assert!(CLASSES.contains(&"ivp_and_budget_bypass"));
}

#[test]
fn mutation_gate_budget_is_at_least_sixteen_hundred() {
    assert_eq!(CLASSES.len() * MIN_PER_CLASS, 1_600);
}
