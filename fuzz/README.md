# Parser & keyboard-protocol fuzzing (M5-08)

Dev-only harness. `fuzz/` is excluded from the workspace
(`exclude = ["fuzz"]` in the root `Cargo.toml`), so it never adds
dependencies to the library crates.

## Targets

| Target | Pipeline |
|---|---|
| `parse_protocol` | arbitrary bytes `-> parse_protocol`, depth-budget check |
| `protocol_to_expr` | `parse_protocol -> to_expr -> to_core_node`, node-budget and wire round-trip checks |
| `keyboard_lexer_infix` | braces, groups, keywords, huge digits, Unicode `-> parser + canon` |
| `display_roundtrip` | `parse_protocol -> to_expr -> Display`, bounded length and no `+ -` checks |

## Deterministic regression (CI)

```sh
cargo test -p math-core --test parser_fuzz_regression
```

Runs the pinned `>= 500`-input adversarial corpus
(`crates/math-core/tests/fixtures/parser_fuzz_corpus.txt`) plus
`100_000` deterministic SplitMix64 mutations with zero panics,
zero stack overflows, and zero budget bypasses.

## Release campaign (10,000,000 executions)

```sh
RUSTMATH_FUZZ_ITERS=2500000 cargo test --release -p math-core \
    --test parser_fuzz_regression -- --nocapture
```

Runs `2_500_000` mutations per target (`10_000_000` aggregate).

## LibFuzzer campaign

```sh
cargo install cargo-fuzz
cargo fuzz run parse_protocol
cargo fuzz run protocol_to_expr
cargo fuzz run keyboard_lexer_infix
cargo fuzz run display_roundtrip
```

Seed the corpus directory with the deterministic fixture for continuity
between the pinned regression and open-ended fuzzing.
