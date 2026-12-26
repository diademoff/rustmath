//! Adversarial changes to the displayed case tree and its branch evidence.
use super::{nested, solve};
use crate::ast::{Answer, BranchConnector, CaseItem, Expr, RelOp, StepDetail};
use crate::verify;

fn swap_leaves(items: &mut [CaseItem]) {
    for item in items {
        match item {
            CaseItem::Group { children, .. } => swap_leaves(children),
            CaseItem::ConditionalLeaf { branch_index } if *branch_index < 2 => {
                *branch_index = 1 - *branch_index;
            }
            _ => {}
        }
    }
}

#[test]
fn case_tree_matches_guard_paths_and_covers_each_branch_once() {
    for input in ["{(a^2-4)*x^2+12*x+3=0}", "{(a^2-4)*x^2+11*x+3=0}"] {
        check_tree(input);
    }
}

fn check_tree(input: &str) {
    let sol = solve(input);
    assert!(nested(sol.clone()));
    for mode in ["swap", "drop", "dup", "and", "guard"] {
        let mut bad = sol.clone();
        let step = bad.steps.last_mut().expect("step");
        let Some(StepDetail::CaseSplit {
            items, connector, ..
        }) = &mut step.detail
        else {
            panic!("case tree")
        };
        match mode {
            "swap" => swap_leaves(items),
            "drop" => {
                items.pop();
            }
            "dup" => items.push(items[0].clone()),
            "and" => *connector = BranchConnector::And,
            _ => {
                let CaseItem::Group { guard, .. } = &mut items[0] else {
                    panic!("guard")
                };
                *guard = crate::ast::Guard::zero(Expr::int(0));
            }
        }
        assert_ne!(bad.steps, sol.steps, "{mode}");
        assert!(!verify(&bad).passed(), "{input}: {mode}");
        assert!(!nested(bad), "{input}: nested {mode}");
    }
}

#[test]
fn split_step_cannot_introduce_an_unrelated_equation() {
    for input in [
        "{(a^2-4)*x^2+12*x+3=0}",
        "{(a^2-4)*x^2+12*x+3>0}",
        "{(a^2-4)*x^2+11*x+3=0}",
    ] {
        let mut sol = solve(input);
        let split = sol.steps.last_mut().expect("split");
        split.after = Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1));
        assert!(!verify(&sol).passed(), "{input}");
    }
}

#[test]
fn ordinary_symbolic_leaves_cannot_swap_their_answers_inside_a_subproof() {
    let mut sol = solve("{(a^2-4)*x^2+11*x+3=0}");
    assert!(nested(sol.clone()));
    let Answer::Conditional { branches } = &mut sol.answer else {
        panic!("conditional answer")
    };
    let root = branches
        .iter_mut()
        .find_map(|branch| match branch.answer.as_mut() {
            Answer::RootSet { roots, .. } => roots.first_mut(),
            _ => None,
        })
        .expect("symbolic root");
    root.expr = Expr::int(7);
    assert!(!nested(sol));
}
