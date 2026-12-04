# License & Dependency Policy Decision

## Decision

RustMath (`rustmath`) is licensed under the **GNU General Public License v3.0 (GPL-3.0)**.

## Rationale

1. **Copyleft license continuity**: Licensing the solver, wire protocol definitions, and test corpora under GNU GPL v3.0 ensures consistent copyleft terms across all project components.
2. **Freedom in choosing Rust math dependencies**: Static linking of LGPL-3.0 libraries into an Android `cdylib` (`.so`) is legally frictionless under GPL-3.0 (no dynamic-relinking burden). This allows using best-in-class pure-Rust arbitrary-precision arithmetic crates without C/NDK toolchain complexity.
3. **No copyleft contamination from dev tools**: Offline verification tools (`math-oracle` with SymPy BSD-3-Clause) live strictly outside the release artifact and are never bundled into mobile release builds.

## Arbitrary-Precision Arithmetic Backend (`math_core::num`)

| Crate | License | Android NDK Build | Performance | Unsafe / C FFI | Decision |
|---|---|---|---|---|---|
| **`malachite`** | LGPL-3.0 | 100% pure Rust (zero C toolchain) | ~2–5x faster than `num-bigint`, near-GMP | Zero C FFI | **Selected** |
| `rug` (GMP/MPFR) | LGPL-3.0 | Requires cross-compiling C/GMP + `m4` for ARM64/ARMv7 | Fastest | Heavy C FFI (`unsafe`) | Rejected (NDK complexity & FFI risk) |
| `num-bigint` + `num-rational` | MIT / Apache-2.0 | 100% pure Rust | Good for small numbers, slower on large integers | None | Fallback if permissive relicensing is ever needed |

### Lock-In Mitigation

All `malachite` types are encapsulated inside `crates/math-core/src/num/` behind opaque domain newtypes (`Int`, `Rat`). No public API of `math-core`, `math-steps`, or `math-ffi` exposes `malachite` types directly.

## Dependency Allowlist Policy (`deny.toml`)

- **Allowed licenses for runtime crates (`math-core`, `math-steps`, `math-ffi`)**: `MIT`, `Apache-2.0`, `BSD-2-Clause`, `BSD-3-Clause`, `ISC`, `Unicode-3.0`, `Zlib`, `LGPL-3.0`, `GPL-3.0`.
- **Forbidden**: Unlicensed crates, proprietary blobs, network-capable runtime dependencies (`reqwest`, `hyper`, `tokio` in `math-core`).
- **Rule of minimality**: No speculative dependencies ("for the future"). Every new crate requires an explicit justification in its PR description.
