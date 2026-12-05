//! Fuzz the protocol-to-IR pipeline over arbitrary bytes.
//!
//! Extends `parse_protocol` with `to_expr` and the `to_core_node` wire
//! round trip. Converted expressions must respect the node budget, and the
//! wire form must convert back without error.

#![no_main]

use libfuzzer_sys::fuzz_target;
use math_core::{MAX_EXPR_DEPTH, MAX_EXPR_NODES, parse_protocol, to_core_node, to_expr};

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
    let wired = to_core_node(&expr);
    assert!(to_expr(&wired).is_ok(), "wire round trip");
});
