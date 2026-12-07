//! Semantic diff annotation coverage for presentation trees.

use math_core::Obligation;
use math_core::display_ast::{
    AtomKind, DiffRole, DisplayNode, DisplayNodeKind, annotate_step_diff,
};

fn atom(text: &str) -> DisplayNode {
    DisplayNode::atom(AtomKind::Symbol, text)
}

fn number(text: &str) -> DisplayNode {
    DisplayNode::atom(AtomKind::Number, text)
}

fn add(terms: Vec<DisplayNode>) -> DisplayNode {
    DisplayNode::new(DisplayNodeKind::Add { terms })
}

fn mul(factors: Vec<DisplayNode>) -> DisplayNode {
    DisplayNode::new(DisplayNodeKind::Mul { factors })
}

fn frac(num: DisplayNode, den: DisplayNode) -> DisplayNode {
    DisplayNode::new(DisplayNodeKind::Frac {
        num: Box::new(num),
        den: Box::new(den),
    })
}

fn factors(node: &DisplayNode) -> &[DisplayNode] {
    let DisplayNodeKind::Mul { factors } = &node.node else {
        return &[];
    };
    factors
}

fn terms(node: &DisplayNode) -> &[DisplayNode] {
    let DisplayNodeKind::Add { terms } = &node.node else {
        return &[];
    };
    terms
}

fn assert_clean(node: &DisplayNode) {
    assert_eq!(node.diff, None, "unexpected diff on {node:?}");
}

#[test]
fn cancelled_common_fraction_factors_are_marked_on_before() {
    let mut before = frac(mul(vec![number("2"), atom("x")]), number("2"));
    let mut after = atom("x");
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    assert!(matches!(&before.node, DisplayNodeKind::Frac { .. }));
    let DisplayNodeKind::Frac { num, den } = &before.node else {
        return;
    };
    let factors = factors(num);
    assert_eq!(factors[0].diff, Some(DiffRole::Cancelled));
    assert_eq!(factors[1].diff, None);
    assert_eq!(den.diff, Some(DiffRole::Cancelled));
    assert_clean(&after);
}

#[test]
fn added_and_removed_add_terms_get_matching_roles() {
    let mut before = add(vec![atom("x"), number("1")]);
    let mut after = add(vec![atom("x"), number("2")]);
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    let before_terms = terms(&before);
    assert_eq!(before_terms[0].diff, None);
    assert_eq!(before_terms[1].diff, Some(DiffRole::Cancelled));
    let after_terms = terms(&after);
    assert_eq!(after_terms[0].diff, None);
    assert_eq!(after_terms[1].diff, Some(DiffRole::Added));
}

#[test]
fn removed_mul_factor_is_cancelled_and_survivors_stay_clean() {
    let mut before = mul(vec![number("2"), atom("x")]);
    let mut after = mul(vec![atom("x")]);
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    let before_factors = factors(&before);
    assert_eq!(before_factors[0].diff, Some(DiffRole::Cancelled));
    assert_eq!(before_factors[1].diff, None);
    assert_clean(&after);
}

#[test]
fn substitution_obligation_marks_new_terms_substituted() {
    let mut before = add(vec![atom("x"), number("1")]);
    let mut after = add(vec![atom("y"), number("1")]);
    annotate_step_diff(&mut before, &mut after, &Obligation::Substitution);

    assert_eq!(terms(&before)[0].diff, Some(DiffRole::Cancelled));
    assert_eq!(terms(&after)[0].diff, Some(DiffRole::Substituted));
    assert_eq!(terms(&after)[1].diff, None);
}

#[test]
fn system_substitution_also_marks_substituted() {
    let mut before = mul(vec![number("2"), atom("x")]);
    let mut after = mul(vec![atom("x"), atom("y")]);
    annotate_step_diff(&mut before, &mut after, &Obligation::SystemSubstitution);

    assert_eq!(factors(&before)[0].diff, Some(DiffRole::Cancelled));
    assert_eq!(factors(&after)[1].diff, Some(DiffRole::Substituted));
}

#[test]
fn identical_sides_stay_unannotated() {
    let mut before = add(vec![atom("x"), number("1")]);
    let mut after = add(vec![atom("x"), number("1")]);
    let expected = before.clone();
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    assert_eq!(before, expected);
    assert_eq!(after, expected);
}

#[test]
fn changed_atom_is_marked_on_both_sides() {
    let mut before = DisplayNode::new(DisplayNodeKind::Rel {
        op: math_core::display_ast::RelOpDto::Eq,
        left: Box::new(atom("x")),
        right: Box::new(number("1")),
    });
    let mut after = DisplayNode::new(DisplayNodeKind::Rel {
        op: math_core::display_ast::RelOpDto::Eq,
        left: Box::new(atom("x")),
        right: Box::new(number("2")),
    });
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    assert!(matches!(&before.node, DisplayNodeKind::Rel { .. }));
    let DisplayNodeKind::Rel { left, right, .. } = &before.node else {
        return;
    };
    assert_clean(left);
    assert_eq!(right.diff, Some(DiffRole::Changed));
    assert!(matches!(&after.node, DisplayNodeKind::Rel { .. }));
    let DisplayNodeKind::Rel { right, .. } = &after.node else {
        return;
    };
    assert_eq!(right.diff, Some(DiffRole::Changed));
}

#[test]
fn non_cancellation_fraction_evaluation_marks_both_sides_changed() {
    let mut before = frac(number("6"), number("2"));
    let mut after = number("3");
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    assert_eq!(before.diff, Some(DiffRole::Changed));
    assert_eq!(after.diff, Some(DiffRole::Changed));
}

#[test]
fn substitution_inside_power_base_marks_after_substituted() {
    let mut before = DisplayNode::new(DisplayNodeKind::Pow {
        base: Box::new(atom("x")),
        exp: Box::new(number("2")),
    });
    let mut after = DisplayNode::new(DisplayNodeKind::Pow {
        base: Box::new(number("3")),
        exp: Box::new(number("2")),
    });
    annotate_step_diff(&mut before, &mut after, &Obligation::Substitution);

    let DisplayNodeKind::Pow { base: b1, exp: e1 } = &before.node else {
        return;
    };
    let DisplayNodeKind::Pow { base: b2, exp: e2 } = &after.node else {
        return;
    };
    assert_eq!(b1.diff, Some(DiffRole::Changed));
    assert_clean(e1);
    assert_eq!(b2.diff, Some(DiffRole::Substituted));
    assert_clean(e2);
}

#[test]
fn matrix_row_operation_highlights_only_modified_cells() {
    let mat = |r1: [&str; 2], r2: [&str; 2]| {
        DisplayNode::new(DisplayNodeKind::Matrix {
            delim: math_core::display_ast::MatrixDelim::Bracket,
            augmented_col: None,
            rows: vec![
                vec![number(r1[0]), number(r1[1])],
                vec![number(r2[0]), number(r2[1])],
            ],
        })
    };
    let mut before = mat(["1", "2"], ["3", "4"]);
    let mut after = mat(["1", "2"], ["0", "-2"]);
    annotate_step_diff(&mut before, &mut after, &Obligation::ExprIdentity);

    let DisplayNodeKind::Matrix {
        rows: after_rows, ..
    } = &after.node
    else {
        return;
    };
    assert_clean(&after_rows[0][0]);
    assert_clean(&after_rows[0][1]);
    assert_eq!(after_rows[1][0].diff, Some(DiffRole::Changed));
    assert_eq!(after_rows[1][1].diff, Some(DiffRole::Changed));
}
