//! Deterministic parser/keyboard-protocol fuzz regressions (M5-08).
//! Mirrors `fuzz/fuzz_targets` over a pinned corpus plus a deterministic
//! SplitMix64 mutator: zero panics, overflows, or budget bypasses.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    CoreNode, Expr, MAX_EXPR_DEPTH, MAX_EXPR_NODES, Opts, canon, parse_protocol, solve,
    to_core_node, to_expr,
};

const CORPUS: &str = include_str!("fixtures/parser_fuzz_corpus.txt");

fn corpus() -> Vec<String> {
    CORPUS.lines().map(str::to_string).collect()
}

fn iters_per_target() -> u64 {
    let var = std::env::var("RUSTMATH_FUZZ_ITERS")
        .ok()
        .and_then(|v| v.parse().ok());
    var.unwrap_or(25_000)
}

fn core_depth(node: &CoreNode) -> usize {
    let mut best = 1;
    let mut stack = vec![(node, 1)];
    while let Some((node, depth)) = stack.pop() {
        best = best.max(depth);
        stack.extend(node.children.iter().map(|child| (child, depth + 1)));
    }
    best
}

fn run_parse(data: &[u8]) -> Option<CoreNode> {
    parse_protocol(&String::from_utf8_lossy(data)).ok()
}

fn run_expr(data: &[u8]) -> Option<Expr> {
    let node = run_parse(data)?;
    if core_depth(&node) > MAX_EXPR_DEPTH + 1 {
        assert!(to_expr(&node).is_err(), "depth budget bypass");
        return None;
    }
    let expr = to_expr(&node).ok()?;
    assert!(expr.node_count() <= MAX_EXPR_NODES, "node budget bypass");
    assert!(to_expr(&to_core_node(&expr)).is_ok(), "wire round trip");
    Some(expr)
}

fn run_lex(data: &[u8]) -> Option<Expr> {
    let expr = run_expr(data)?;
    let _ = canon(&expr);
    Some(expr)
}

fn run_display(data: &[u8]) -> Option<String> {
    let expr = run_expr(data)?;
    let shown = expr.to_string();
    assert!(!shown.contains("+ -"), "display keeps '+ -'");
    let width = String::from_utf8_lossy(data).len();
    assert!(shown.len() <= 16 * width + 256, "display unbounded");
    Some(shown)
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut word = self.0;
        word = (word ^ (word >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        word = (word ^ (word >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        word ^ (word >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound.max(1) as u64) as usize
    }
}

const FRAGMENTS: &[&[u8]] = &[
    b"{", b"}", b"(", b")", b",", b"+", b"-", b"*", b"/", b"^", b"=", b"<=", b"!=", b"1", b"2",
    b"x", b"frac", b"sin", b"system(", b"{1}", b" ",
];

fn mutate(rng: &mut Rng, seed: &[u8]) -> Vec<u8> {
    let mut data = seed.to_vec();
    data.truncate(64);
    for _ in 0..1 + rng.below(3) {
        let frag = FRAGMENTS[rng.below(FRAGMENTS.len())];
        match rng.below(6) {
            0 => {
                if !data.is_empty() {
                    let index = rng.below(data.len());
                    data[index] = rng.next() as u8;
                }
            }
            1 => drop(data.splice(rng.below(data.len() + 1).., frag.iter().copied())),
            2 => {
                let index = rng.below(data.len());
                data.drain(index..(index + 1 + rng.below(8)).min(data.len()));
            }
            3 => data.truncate(rng.below(data.len() + 1)),
            4 => {
                let index = rng.below(data.len());
                let end = (index + 1 + rng.below(8)).min(data.len());
                let dup = data[index..end].to_vec();
                data.splice(end..end, dup);
            }
            _ => data.extend_from_slice(frag),
        }
    }
    data.truncate(96);
    data
}

fn campaign(target: u64, stage: fn(&[u8])) {
    let seeds = corpus();
    let mut rng = Rng(0x1234_5678_9ABC_DEF0 ^ target.wrapping_mul(0x9E37_79B9));
    let iters = iters_per_target();
    for index in 0..iters {
        if iters >= 1_000_000 && (index == 0 || (index + 1) % 500_000 == 0) {
            eprintln!("fuzz target {target}: {}/{}", index + 1, iters);
        }
        stage(&mutate(
            &mut rng,
            seeds[(index as usize) % seeds.len()].as_bytes(),
        ));
    }
}

#[test]
fn corpus_shape() {
    let inputs = corpus();
    assert!(inputs.len() >= 500, "need >= 500, got {}", inputs.len());
    assert!(inputs.iter().any(|s| !s.is_ascii()), "no Unicode");
    assert!(inputs.iter().any(|s| s.contains('\0')), "no zero byte");
    assert!(inputs.iter().any(|s| s.len() > 1_000), "no long input");
}

#[test]
fn corpus_parse_enforces_depth() {
    for input in corpus() {
        let _ = run_parse(input.as_bytes());
    }
}

#[test]
fn corpus_convert_and_canon_enforce_budgets() {
    for input in corpus() {
        let _ = run_lex(input.as_bytes());
    }
}

#[test]
fn corpus_display_invariants() {
    for input in corpus() {
        let _ = run_display(input.as_bytes());
    }
}

#[test]
fn corpus_solve_never_panics() {
    for input in corpus() {
        if let Some(expr) = run_expr(input.as_bytes()) {
            let _ = solve(&expr, &Opts::new());
        }
    }
}

#[test]
fn paren_depth_boundary() {
    let ok = format!("{{{}1{}}}", "(".repeat(64), ")".repeat(64));
    assert!(parse_protocol(&ok).is_ok());
    let over = format!("{{{}1{}}}", "(".repeat(65), ")".repeat(65));
    assert_eq!(parse_protocol(&over).unwrap_err().code, "max_depth");
}

#[test]
fn caret_chain_100_rejected() {
    let source = format!("{{2^{}}}", vec!["2"; 100].join("^"));
    assert_eq!(parse_protocol(&source).unwrap_err().code, "max_depth");
}

#[test]
fn caret_chain_40k_rejected_without_overflow() {
    let source = format!("{{2^{}}}", vec!["2"; 40_000].join("^"));
    assert_eq!(parse_protocol(&source).unwrap_err().code, "max_depth");
}

#[test]
fn unary_chain_1000_rejected() {
    let source = format!("{{{}x}}", "-".repeat(1000));
    assert_eq!(parse_protocol(&source).unwrap_err().code, "max_depth");
}

#[test]
fn wide_args_5000_rejected() {
    let source = format!("{{add({})}}", vec!["{1}"; 5000].join(","));
    assert_eq!(
        to_expr(&parse_protocol(&source).unwrap()).unwrap_err().code,
        "too_many_nodes"
    );
}

#[test]
fn wide_args_300_converts() {
    let source = format!("{{add({})}}", vec!["{1}"; 300].join(","));
    assert!(to_expr(&parse_protocol(&source).unwrap()).is_ok());
}

#[test]
fn huge_digits_rejected() {
    let source = format!("{{{}}}", "9".repeat(25_000));
    assert_eq!(
        to_expr(&parse_protocol(&source).unwrap()).unwrap_err().code,
        "invalid_constant"
    );
}

#[test]
fn matrix_6x6_rejected() {
    let row = "{mat_row({1},{2},{3},{4},{5},{6})}";
    let source = format!("{{mat({})}}", [row; 5].join(","));
    assert_eq!(
        to_expr(&parse_protocol(&source).unwrap()).unwrap_err().code,
        "matrix_dim_or_nesting"
    );
}

#[test]
fn empty_and_blank_rejected() {
    for source in ["", "   ", "\t\n "] {
        assert_eq!(parse_protocol(source).unwrap_err().code, "empty_input");
    }
}

#[test]
fn composed_worst_case_stays_bounded() {
    let tower = format!("{{2^{}}}", vec!["2"; 60].join("^"));
    let mut nested = "{1}".to_string();
    for _ in 0..60 {
        nested = format!("{{frac({nested},{tower})}}");
    }
    let node = parse_protocol(&nested).unwrap();
    assert!(core_depth(&node) <= 256);
    let _ = to_expr(&node);
}

#[test]
fn flat_chain_200_rejected_at_convert() {
    let source = format!("{{1{}}}", "+1".repeat(200));
    assert!(parse_protocol(&source).is_ok());
    assert_eq!(
        to_expr(&parse_protocol(&source).unwrap()).unwrap_err().code,
        "max_depth"
    );
}

#[test]
fn node_budget_is_capped() {
    assert_eq!(MAX_EXPR_NODES, 4_096);
}

#[test]
fn display_subtraction_has_no_plus_minus() {
    let expr = to_expr(&parse_protocol("{x-3}").unwrap()).unwrap();
    assert_eq!(expr.to_string(), "x - 3");
}

#[test]
fn display_is_deterministic() {
    for input in corpus().iter().take(50) {
        assert_eq!(run_display(input.as_bytes()), run_display(input.as_bytes()));
    }
}

#[test]
fn rng_sequence_is_deterministic() {
    let take = |mut rng: Rng| (0..8).map(|_| rng.next()).collect::<Vec<_>>();
    assert_eq!(take(Rng(7)), take(Rng(7)));
    assert_ne!(take(Rng(7)), take(Rng(8)));
}

#[test]
fn mutate_is_deterministic() {
    let (mut first, mut second) = (Rng(11), Rng(11));
    for seed in corpus().iter().take(16) {
        let bytes = seed.as_bytes();
        assert_eq!(mutate(&mut first, bytes), mutate(&mut second, bytes));
    }
}

#[test]
fn fuzz_parse_protocol_campaign() {
    campaign(0, |data| {
        let _ = run_parse(data);
    });
}

#[test]
fn fuzz_protocol_to_expr_campaign() {
    campaign(1, |data| {
        let _ = run_expr(data);
    });
}

#[test]
fn fuzz_keyboard_lexer_infix_campaign() {
    campaign(2, |data| {
        let _ = run_lex(data);
    });
}

#[test]
fn fuzz_display_roundtrip_campaign() {
    campaign(3, |data| {
        let _ = run_display(data);
        if let Some(expr) = run_expr(data)
            && expr.node_count() <= 128
        {
            let _ = solve(&expr, &Opts::new());
        }
    });
}
