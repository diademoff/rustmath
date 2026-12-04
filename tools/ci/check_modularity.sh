#!/usr/bin/env bash
set -euo pipefail

# Enforces production modularity, safety, and crate boundary invariants locally.

SOFT_LOC=350
HARD_LOC=500
FAIL=0

# 1. File size limits (no god-classes / giant files)
if [[ -d crates ]]; then
  while IFS= read -r -d '' f; do
    [[ "$f" == *"generated"* || "$f" == *"tables"* ]] && continue
    LINES=$(wc -l < "$f")
    if (( LINES > HARD_LOC )); then
      echo "ERROR: ${f} has ${LINES} LOC (hard cap: ${HARD_LOC})" >&2
      FAIL=1
    elif (( LINES > SOFT_LOC )); then
      echo "WARN:  ${f} has ${LINES} LOC (soft cap: ${SOFT_LOC})"
    fi
  done < <(find crates -path '*/src/*.rs' -print0)

  # 2. Zero unwrap/expect/panic/unsafe in library crates outside #[cfg(test)]
  for crate in math-core math-steps math-ffi; do
    [[ ! -d "crates/${crate}/src" ]] && continue
    while IFS= read -r -d '' f; do
      if awk '/#\[cfg\(test\)\]/ {exit} {print}' "$f" | grep -nE '(\.unwrap\s*\(|\.expect\s*\(|panic!\s*\(|\bunsafe\b)' >/dev/null; then
        echo "ERROR: Forbidden unwrap/expect/panic/unsafe outside tests in ${f}" >&2
        awk '/#\[cfg\(test\)\]/ {exit} {print}' "$f" | grep -nE '(\.unwrap\s*\(|\.expect\s*\(|panic!\s*\(|\bunsafe\b)' >&2
        FAIL=1
      fi
    done < <(find "crates/${crate}/src" -name '*.rs' -print0)
  done

  # 3. Strict crate dependency boundaries
  if [[ -f crates/math-core/Cargo.toml ]]; then
    if grep -qE '^\s*(math-steps|math-ffi|math-oracle|flutter_rust_bridge|reqwest|tokio)\b' crates/math-core/Cargo.toml; then
      echo "ERROR: Boundary violation in crates/math-core/Cargo.toml" >&2
      FAIL=1
    fi
  fi
  if [[ -f crates/math-steps/Cargo.toml ]]; then
    if grep -qE '^\s*(math-ffi|math-oracle|flutter_rust_bridge)\b' crates/math-steps/Cargo.toml; then
      echo "ERROR: Boundary violation in crates/math-steps/Cargo.toml" >&2
      FAIL=1
    fi
  fi
fi

if (( FAIL != 0 )); then
  exit 1
fi

echo "Modularity and boundary checks passed."
