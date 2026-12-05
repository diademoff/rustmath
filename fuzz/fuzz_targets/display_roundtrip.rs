//! Fuzz the display round trip over arbitrary bytes.
//!
//! Parses, converts, and formats each input. Formatting must never panic,
//! must stay bounded relative to the input, and must never emit `+ -`.

#![no_main]

use libfuzzer_sys::fuzz_target;
use math_core::{MAX_EXPR_DEPTH, MAX_EXPR_NODES, parse_protocol, to_expr};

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
    let shown = expr.to_string();
    assert!(!shown.contains("+ -"), "display keeps '+ -'");
    assert!(shown.len() <= 16 * text.len() + 256, "display unbounded");
});
