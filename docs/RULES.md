# Rule DSL and M1 Rule Registry

Rules are declarative YAML documents embedded at compile time by
`crates/math-core/src/rules/registry.rs` (`include_str!`, no `build.rs`, no
runtime filesystem access). `RuleRegistry::builtin()` parses, validates and
sorts them deterministically.

## Schema

A rule mirrors `docs/PLAN.md` §3.1:

```yaml
id: move_const_right          # unique snake_case id
version: 1
topic: linear_equations       # arithmetic | linear_equations | quadratic_equations
phase: move_consts_right      # closed PhaseId
methods: [linear_standard]    # arithmetic_standard | linear_standard |
                              # quadratic_formula | quadratic_factoring
priority: 100
match: "$lhs + $c = $rhs"     # pattern, mutually exclusive with kernel
rewrite: "$lhs = $rhs - $c"
kernel: null                  # optional Rust hook instead of match/rewrite
require: []                   # predicates, all ANDed
domain_add: []                # guards added by the rule
obligation: { kind: eq_add_sub }
explain_key: rel_move_right_const_eq
explain_args: ["$c"]
tests:
  positive: []                # must be non-empty
  negative: []                # must be non-empty
  domain_boundary: []         # must be non-empty
```

`validate()` rejects duplicate ids, `version != 1`, empty `methods`, empty test
sections, malformed patterns, a missing kernel/match+rewrite body, and any
metavariable in `rewrite`, `explain_args`, `domain_add` or `obligation`
templates that is not bound by `match` (or by the implicit `$target`).

## Pattern language

```ebnf
pattern  := expr_pat ("=" | "!=" | "<" | "<=" | ">" | ">=") expr_pat
          | expr_pat
expr_pat := term_pat (("+" | "-") term_pat)*
term_pat := factor_pat (("*" | "/") factor_pat)*
factor_pat := atom_pat ("^" factor_pat)?
atom_pat := METAVAR | INT | ("sqrt" | "abs") "(" expr_pat ")" | "(" expr_pat ")"
```

`-` desugars to `+ (-1) *` and `/` to `* (...)^(-1)`, matching canonical
`Expr`. Sums and products match as canonical n-ary nodes: a binary pattern is
tried against every ordered partition of the actual terms in canonical index
order, capped at `MAX_BINDINGS_PER_RULE = 32`. Repeated metavariables require
structural equality. `Expr::Opaque` is never matched.

## Closed predicate vocabulary (11)

| Predicate | Arity | Semantics |
|---|---|---|
| `is_integer` | 1 | expression is `Expr::Int` |
| `is_rational` | 1 | expression is `Expr::Int` or `Expr::Rat` |
| `is_constant` | 1 | contains no symbol and no opaque subtree |
| `is_zero` | 1 | `canon(expr) == Int(0)` |
| `is_nonzero` | 1 | nonzero numeric value or a matching domain guard |
| `is_free_of` | 2 | variable does not occur in the expression |
| `contains_var` | 2 | variable occurs at least once |
| `gcd_gt_one` | 2 | both integers and `gcd(abs(a), abs(b)) > 1` |
| `is_perfect_square` | 1 | non-negative integer/rational with exact root |
| `degree_eq` | 3 | polynomial degree in the variable equals a `u8` literal |
| `has_rational_roots` | 3 | discriminant `b^2 - 4ac` is a non-negative rational square |

## Built-in spike rules

| Rule | Topic / phase | Pattern | Rewrite |
|---|---|---|---|
| `reduce_fraction` | arithmetic / reduce_fractions | `$p / $p` | `1`, with `domain_add: $p != 0` |
| `move_const_right` | linear_equations / move_consts_right | `$lhs + $c = $rhs` | `$lhs = $rhs - $c` |
| `quad_standard_form` | quadratic_equations / normalize_standard_form | `$lhs = $rhs` | `$lhs - $rhs = 0` |

Each rule ships positive, negative and domain-boundary matrices, executed by
`crates/math-core/tests/rules_dsl.rs`.

## Test execution contract

The test matrices use the same basis as the planner: protocol input is parsed
and converted to `Expr` (`parse_protocol` -> `to_expr`), one rule is applied
before canonicalization, and results are compared structurally. Negative and
boundary cases assert that no binding survives the rule's `require` predicates.
