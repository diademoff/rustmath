//! Extended compact TCB decision gates for `v2.1`–`v2.6` obligations.
//!
//! Kept allocation-free and dependency-free so Kani verifies every predicate
//! directly while the production verifiers call the exact same functions.

use crate::ast::{DecompKind, FuncKind};

/// Validates mixed-fraction parts `(whole, numer, denom)` and computes the exact
/// sign-preserving improper fraction `(improper_numer, denom)`.
///
/// Rejects `denom <= 0` and negative fractional numerators (`numer < 0`).
#[allow(dead_code)]
pub(crate) fn mixed_fraction_improper_i128(
    whole: i64,
    numer: i64,
    denom: i64,
) -> Option<(i128, i128)> {
    if denom <= 0 || numer < 0 {
        return None;
    }
    let w = i128::from(whole);
    let n = i128::from(numer);
    let d = i128::from(denom);
    let prod = w.checked_mul(d)?;
    let improper = if w < 0 {
        prod.checked_sub(n)?
    } else {
        prod.checked_add(n)?
    };
    Some((improper, d))
}

/// Gate for `TrigEquationProof` and `TrigInequalityProof`: rejects empty
/// periodic sets, mutated step terms (`before != after`), and non-positive periods.
pub(crate) fn periodic_family_gate_ok(
    items_empty: bool,
    before_eq_after: bool,
    period_is_positive: bool,
) -> bool {
    !items_empty && before_eq_after && period_is_positive
}

/// Structural gate for `NonlinearSystemProof`: rejects empty variable/tuple lists,
/// mismatched tuple keys, symbolic entries, and duplicate tuples.
pub(crate) fn nonlinear_tuple_gate_ok(
    var_count: usize,
    tuple_count: usize,
    keys_match_vars: bool,
    has_free_symbol: bool,
    is_duplicate: bool,
) -> bool {
    var_count > 0 && tuple_count > 0 && keys_match_vars && !has_free_symbol && !is_duplicate
}

/// Gate for `TaylorCheck`: requires bounded expansion order and vanishing
/// `(n + 1)`-th derivative of the claimed polynomial (`P^(n+1)(x) == 0`).
pub(crate) fn taylor_degree_gate_ok(
    order: usize,
    max_order: usize,
    excess_deriv_zero: bool,
) -> bool {
    order <= max_order && excess_deriv_zero
}

/// Gate for `ImplicitDerivCheck`: `H_y` must not vanish identically.
pub(crate) fn implicit_deriv_hy_nonzero_ok(hy_is_zero: bool) -> bool {
    !hy_is_zero
}

/// Closed whitelist of trigonometric/hyperbolic functions handled by the
/// independent Laplace transform certificate table.
pub(crate) fn laplace_func_kind_allowed(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin | FuncKind::Cos | FuncKind::Sinh | FuncKind::Cosh
    )
}

/// Maximum differentiation depth allowed for `t^n * f(t)` Laplace frequency-domain shifts.
pub(crate) fn laplace_power_shift_ok(power: u32) -> bool {
    power <= 12
}

/// Structural gate for `MatrixDecompCheck`: enforces exact factor counts,
/// valid canonical labels (`L/U/P`, `Q/R`, basis vectors), and `step.args == after`.
pub(crate) fn decomp_shape_gate_ok(
    kind: DecompKind,
    factor_count: usize,
    args_empty: bool,
    args_match_after: bool,
    labels_valid: bool,
) -> bool {
    let count_ok = match kind {
        DecompKind::Lu => factor_count == 3,
        DecompKind::Qr => factor_count == 2,
        DecompKind::Nullspace | DecompKind::Colspace => factor_count >= 1,
    };
    count_ok && labels_valid && (args_empty || args_match_after)
}

/// Euclidean `mod` divisor gate (`m > 0`) and `gcd` non-both-zero gate.
#[allow(dead_code)]
pub(crate) fn number_theory_mod_divisor_ok(divisor: i64) -> bool {
    divisor > 0
}

/// Rejects `gcd(0, 0)` while allowing all other integer pairs.
#[allow(dead_code)]
pub(crate) fn number_theory_gcd_args_ok(a: i64, b: i64) -> bool {
    a != 0 || b != 0
}
