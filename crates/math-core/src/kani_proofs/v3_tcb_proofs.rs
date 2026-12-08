//! Kani soundness proofs for `v2.1`–`v2.6` TCB verifier gates:
//! mixed fractions, number theory, periodic trig solutions, nonlinear tuples,
//! Taylor/implicit calculus checks, Laplace table whitelist, and matrix decompositions.

use crate::ast::{
    Confidence, DecompKind, Expr, FuncKind, MathConst, Obligation, RuleId, Step, StepKind,
    VerifyFailure,
};
use crate::verify::{
    calc_gate, conclusion_obligation_allowed, decomp_shape_gate_ok, implicit_deriv_hy_nonzero_ok,
    laplace_func_kind_allowed, laplace_power_shift_ok, mixed_fraction_improper_i128,
    nonlinear_tuple_gate_ok, number_theory_gcd_args_ok, number_theory_mod_divisor_ok,
    periodic_family_gate_ok, taylor_degree_gate_ok,
};

fn probe_step(confidence: Confidence) -> Step {
    Step {
        rule: RuleId::new("kani_v3_probe"),
        args: Vec::new(),
        before: Expr::constant(MathConst::Pi),
        after: Expr::constant(MathConst::Pi),
        obligation: Obligation::ExprIdentity,
        confidence,
        kind: StepKind::Conclusion,
        detail: None,
        substeps: Vec::new(),
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn v3_mixed_fraction_gate_rejects_bad_denom_and_preserves_signed_value() {
    let whole: i8 = kani::any();
    let numer: i8 = kani::any();
    let denom: i8 = kani::any();
    kani::assume(
        (-8..=8).contains(&whole) && (-4..=8).contains(&numer) && (-4..=8).contains(&denom),
    );
    let res = mixed_fraction_improper_i128(i64::from(whole), i64::from(numer), i64::from(denom));
    if denom <= 0 || numer < 0 {
        assert!(res.is_none());
    } else if let Some((improper, d)) = res {
        let w = i128::from(whole);
        let n = i128::from(numer);
        assert_eq!(d, i128::from(denom));
        assert!(d > 0);
        if w < 0 {
            assert_eq!(improper, w * d - n);
            assert!(improper < 0);
        } else {
            assert_eq!(improper, w * d + n);
            assert!(improper >= 0);
        }
    } else {
        assert!(res.is_some());
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn v3_periodic_solution_gate_and_shift_invariance() {
    let empty: bool = kani::any();
    let same: bool = kani::any();
    let pos_period: bool = kani::any();
    let ok = periodic_family_gate_ok(empty, same, pos_period);
    if empty || !same || !pos_period {
        assert!(!ok);
    } else {
        assert!(ok);
    }
    // Bounded integer periodic shift invariance: `(base + k * p) mod p == base mod p`.
    let base: i8 = kani::any();
    let period: i8 = kani::any();
    let k: i8 = kani::any();
    kani::assume((-6..=6).contains(&base) && (1..=6).contains(&period) && (-2..=2).contains(&k));
    let p = i32::from(period);
    let shifted = i32::from(base) + i32::from(k) * p;
    assert_eq!(shifted.rem_euclid(p), i32::from(base).rem_euclid(p));
}

#[kani::proof]
#[kani::unwind(2)]
fn v3_nonlinear_tuple_gate_forbids_empty_symbolic_and_duplicate_tuples() {
    let var_count: usize = kani::any();
    let tuple_count: usize = kani::any();
    let keys_match: bool = kani::any();
    let has_free_symbol: bool = kani::any();
    let is_duplicate: bool = kani::any();
    kani::assume(var_count <= 4 && tuple_count <= 4);
    let ok = nonlinear_tuple_gate_ok(
        var_count,
        tuple_count,
        keys_match,
        has_free_symbol,
        is_duplicate,
    );
    if var_count == 0 || tuple_count == 0 || !keys_match || has_free_symbol || is_duplicate {
        assert!(!ok);
    } else {
        assert!(ok);
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn v3_taylor_degree_and_implicit_hy_gates() {
    let order: usize = kani::any();
    let max_order: usize = kani::any();
    let excess_zero: bool = kani::any();
    kani::assume(order <= 16 && max_order <= 16);
    let ok = taylor_degree_gate_ok(order, max_order, excess_zero);
    if order > max_order || !excess_zero {
        assert!(!ok);
    } else {
        assert!(ok);
    }
    let hy_is_zero: bool = kani::any();
    assert_eq!(implicit_deriv_hy_nonzero_ok(hy_is_zero), !hy_is_zero);
}

#[kani::proof]
#[kani::unwind(2)]
fn v3_laplace_table_gate_restricts_func_kinds_and_power_bound() {
    let tag: u8 = kani::any();
    kani::assume(tag < 12);
    let kind = match tag {
        0 => FuncKind::Sin,
        1 => FuncKind::Cos,
        2 => FuncKind::Sinh,
        3 => FuncKind::Cosh,
        4 => FuncKind::Tan,
        5 => FuncKind::Cot,
        6 => FuncKind::Ln,
        7 => FuncKind::Sqrt,
        8 => FuncKind::Abs,
        9 => FuncKind::Tanh,
        10 => FuncKind::Laplace,
        _ => FuncKind::InvLaplace,
    };
    let allowed = laplace_func_kind_allowed(kind);
    assert_eq!(allowed, tag < 4);

    let power: u32 = kani::any();
    kani::assume(power <= 20);
    assert_eq!(laplace_power_shift_ok(power), power <= 12);
}

#[kani::proof]
#[kani::unwind(2)]
fn v3_matrix_decomp_and_conclusion_obligations_sound() {
    let kind_tag: u8 = kani::any();
    let factor_count: usize = kani::any();
    let args_empty: bool = kani::any();
    let args_match: bool = kani::any();
    let labels_valid: bool = kani::any();
    kani::assume(kind_tag < 4 && factor_count <= 5);
    let kind = match kind_tag {
        0 => DecompKind::Lu,
        1 => DecompKind::Qr,
        2 => DecompKind::Nullspace,
        _ => DecompKind::Colspace,
    };
    let ok = decomp_shape_gate_ok(kind, factor_count, args_empty, args_match, labels_valid);
    if !labels_valid || (!args_empty && !args_match) {
        assert!(!ok);
    }
    if ok {
        match kind {
            DecompKind::Lu => {
                assert_eq!(factor_count, 3);
            }
            DecompKind::Qr => {
                assert_eq!(factor_count, 2);
            }
            DecompKind::Nullspace | DecompKind::Colspace => {
                assert!(factor_count >= 1);
            }
        }
    }

    // All new v2.3-v2.6 answer obligations are valid conclusions and obey calc_gate.
    let before_eq_after: bool = kani::any();
    let has_detail: bool = kani::any();
    let ob_tag: u8 = kani::any();
    kani::assume(ob_tag < 10);
    let ob = match ob_tag {
        0 => Obligation::NumberTheoryCheck,
        1 => Obligation::TrigEquationProof,
        2 => Obligation::TrigInequalityProof,
        3 => Obligation::NonlinearSystemProof,
        4 => Obligation::ImplicitDerivCheck,
        5 => Obligation::GradientCheck,
        6 => Obligation::TaylorCheck,
        7 => Obligation::OdeSystemCheck,
        8 => Obligation::LaplaceCheck,
        _ => Obligation::MatrixDecompCheck { kind },
    };
    assert!(conclusion_obligation_allowed(
        &ob,
        before_eq_after,
        has_detail
    ));
    core::mem::forget(ob);
    let proved_step = probe_step(Confidence::Proved);
    let verdict = calc_gate(&proved_step, Ok(Confidence::Numeric));
    assert!(matches!(verdict, Some(VerifyFailure::FalseProvedDowngrade)));
    core::mem::forget(verdict);
    core::mem::forget(proved_step);
}

#[kani::proof]
#[kani::unwind(8)]
fn v3_number_theory_euclidean_div_mod_and_gcd_sound() {
    let a: i8 = kani::any();
    let b: i8 = kani::any();
    kani::assume((-8..=8).contains(&a) && (-8..=8).contains(&b));
    let ai = i64::from(a);
    let bi = i64::from(b);
    assert_eq!(number_theory_mod_divisor_ok(bi), bi > 0);
    if number_theory_mod_divisor_ok(bi) {
        let r = ai.rem_euclid(bi);
        let q = ai.div_euclid(bi);
        assert!(r >= 0 && r < bi);
        assert_eq!(q * bi + r, ai);
    }
    assert_eq!(number_theory_gcd_args_ok(ai, bi), ai != 0 || bi != 0);
    if number_theory_gcd_args_ok(ai, bi) {
        let mut x = ai.unsigned_abs();
        let mut y = bi.unsigned_abs();
        while y != 0 {
            let rem = x % y;
            x = y;
            y = rem;
        }
        assert!(x > 0);
        assert_eq!(ai.unsigned_abs() % x, 0);
        assert_eq!(bi.unsigned_abs() % x, 0);
    }
}
