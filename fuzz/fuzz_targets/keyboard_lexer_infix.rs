//! Fuzz keyboard lexing and infix building over structured inputs.
//!
//! Covers malformed braces, nested groups, keywords, huge digits, and
//! Unicode. Extends `protocol_to_expr` with canonicalization, which must
//! never panic or loop on adversarial input.

#![no_main]

use libfuzzer_sys::fuzz_target;
use math_core::{MAX_EXPR_DEPTH, MAX_EXPR_NODES, canon, parse_protocol, to_expr};

fn core_depth(node: &math_core::CoreNode) -> usize {
    let mut best = 1;
    let mut stack = vec![(node, 1)];
    while let Some((node, depth)) = stack.pop() {
        best = best.max(depth);
        for child in &node.children {
            stack.push((child, depth + 1));
        }
    }
    best
}

fuzz_target!(|data: &[u8]| {
    let text = String::from_utf8_lossy(data);
    let Ok(node) = parse_protocol(&text) else {
        return;
    };
    if core_depth(&node) > MAX_EXPR_DEPTH + 1 {
        assert!(to_expr(&node).is_err(), "depth budget bypass");
        return;
    }
    let Ok(expr) = to_expr(&node) else {
        return;
    };
    assert!(expr.node_count() <= MAX_EXPR_NODES, "node budget bypass");
    let _ = canon(&expr);
});
