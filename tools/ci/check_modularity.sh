#!/usr/bin/env bash
set -euo pipefail

# Enforces production file LOC limits and strict crate dependency boundaries locally.
# Note: unsafe/unwrap/expect/panic and function-length <= 60 LOC are enforced by
# workspace rustc/clippy lints (`forbid(unsafe_code)`, `deny(unwrap_used/expect_used/panic)`,
# and `clippy.toml: too-many-lines-threshold = 60`).

SOFT_LOC=350
HARD_LOC=500
FAIL=0

SCAN_DIRS=()
[[ -d crates ]] && SCAN_DIRS+=(crates)
[[ -d tools ]] && SCAN_DIRS+=(tools)

if (( ${#SCAN_DIRS[@]} > 0 )); then
  # 1. File size limits across all Rust sources (excluding generated files and data tables)
  while IFS= read -r -d '' f; do
    [[ "$f" == *"generated"* || "$f" == *"tables"* || "$f" == *"fixtures"* ]] && continue
    LINES=$(wc -l < "$f")
    if (( LINES > HARD_LOC )); then
      echo "ERROR: ${f} has ${LINES} LOC (hard cap: ${HARD_LOC})" >&2
      FAIL=1
    elif (( LINES > SOFT_LOC )); then
      echo "WARN:  ${f} has ${LINES} LOC (soft cap: ${SOFT_LOC})"
    fi
  done < <(find "${SCAN_DIRS[@]}" -name '*.rs' -print0)
fi

if [[ -d crates ]]; then

  # 2. verify/ trust boundary: no dependence on rules, engine, parser, poly::factor, or canon (except surd/interval).
  if [[ -d crates/math-core/src/verify ]]; then
    while IFS= read -r -d '' f; do
      if awk '
        /#\[cfg\(test\)\]/ { exit }
        /crate::(poly::factor|rules|engine|parser|display_ast)/ {
          print FILENAME ":" FNR ": " $0
          found = 1
        }
        /crate::canon/ && !/crate::canon::(surd|interval)/ {
          print FILENAME ":" FNR ": " $0
          found = 1
        }
        END { if (found) exit 1 }
      ' "$f"; then
        :
      else
        echo "ERROR: forbidden import in ${f} (verify/ may only use num, ast, canon::surd, canon::interval, poly::unipoly, poly::multivar)" >&2
        FAIL=1
      fi
    done < <(find crates/math-core/src/verify -name '*.rs' -print0)
  fi

  # 3. Strict crate dependency boundaries (matches both inline and [dependencies.<name>] tables)
  if [[ -f crates/math-core/Cargo.toml ]]; then
    if grep -qE '(^\s*|\[dependencies\.)(math-steps|math-ffi|math-oracle|flutter_rust_bridge|reqwest|tokio)\b' crates/math-core/Cargo.toml; then
      echo "ERROR: Boundary violation in crates/math-core/Cargo.toml" >&2
      FAIL=1
    fi
  fi
  if [[ -f crates/math-steps/Cargo.toml ]]; then
    if grep -qE '(^\s*|\[dependencies\.)(math-ffi|math-oracle|flutter_rust_bridge|reqwest|tokio)\b' crates/math-steps/Cargo.toml; then
      echo "ERROR: Boundary violation in crates/math-steps/Cargo.toml" >&2
      FAIL=1
    fi
  fi
  if [[ -f crates/math-ffi/Cargo.toml ]]; then
    if grep -qE '(^\s*|\[dependencies\.)(math-oracle|reqwest|tokio)\b' crates/math-ffi/Cargo.toml; then
      echo "ERROR: Boundary violation in crates/math-ffi/Cargo.toml" >&2
      FAIL=1
    fi
  fi
fi

# 4. seedgen oracle trust boundary: zero imports/calls to math_core solver, parser, or verifier.
if [[ -d tools/seedgen/src ]]; then
  while IFS= read -r -d '' f; do
    if awk '
      /#\[cfg\(test\)\]/ { exit }
      {
        line = $0
        sub(/\/\/.*$/, "", line)
        if (line ~ /math_core::(verify|engine|parser|canon|rules|poly)/ ||
            line ~ /(^|[^A-Za-z0-9_])(solve|solve_with_report|verify|parse_protocol|to_expr|to_expr_for_solve)([^A-Za-z0-9_]|$)/) {
          print FILENAME ":" FNR ": " $0
          found = 1
        }
      }
      END { if (found) exit 1 }
    ' "$f"; then
      :
    else
      echo "ERROR: forbidden solver/verifier dependency in ${f}" >&2
      FAIL=1
    fi
  done < <(find tools/seedgen/src -maxdepth 1 \( -name 'truth.rs' -o -name 'oracle_*.rs' \) -print0)
fi

if (( FAIL != 0 )); then
  exit 1
fi

echo "Modularity and boundary checks passed."
