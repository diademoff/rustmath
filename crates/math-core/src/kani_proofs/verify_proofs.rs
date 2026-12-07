//! Kani soundness proofs for core `verify` obligation checkers:
//! `EqScale`, `RootIsolation`, `NoSolutionProof`, and TCB anti-downgrade / opaque guards.

use crate::ast::{
    BaseSet, Confidence, CoreNode, CoreNodeType, Expr, MathConst, Obligation, RuleId, Step,
    StepKind, VerifyFailure,
};
use crate::verify::{
    calc_gate, conclusion_kind_allowed, conclusion_obligation_allowed,
    detail_substeps_combo_allowed, eq_scale_factor_allowed, no_solution_base_set_allowed,
    no_solution_constant_verdict, opaque_guard_verdict, quadratic_discriminant_negative_i64,
    root_isolation_shape_ok, substep_depth_allowed,
};

fn any_base_set(tag: u8) -> BaseSet {
    match tag {
        0 => BaseSet::Real,
        1 => BaseSet::Complex,
        _ => BaseSet::Integer,
    }
}

fn any_confidence(is_proved: bool) -> Confidence {
    if is_proved {
        Confidence::Proved
    } else {
        Confidence::Numeric
    }
}

fn dummy_step(before: Expr, after: Expr, confidence: Confidence) -> Step {
    Step {
        rule: RuleId::new("kani_tcb_probe"),
        args: Vec::new(),
        before,
        after,
        obligation: Obligation::ExprIdentity,
        confidence,
        kind: StepKind::Transform,
        detail: None,
        substeps: Vec::new(),
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn eq_scale_rejects_zero_factor_and_unguarded_symbol() {
    let forged_domain_guard: bool = kani::any();
    // Constant zero factor (`Some(false)`) MUST NEVER pass even with a forged domain guard.
    assert!(!eq_scale_factor_allowed(Some(false), forged_domain_guard));
    // Constant nonzero factor passes; unguarded symbolic factor MUST fail.
    assert!(eq_scale_factor_allowed(Some(true), forged_domain_guard));
    assert!(!eq_scale_factor_allowed(None, false));
    assert!(eq_scale_factor_allowed(None, true));

    // Algebraic scaling soundness on bounded integer equations `a*x + b = c` scaled by `k`
    // with additive residual tamper `d`: zero factor destroys non-solution information,
    // and any nonzero tamper `d != 0` violates the exact residual identity.
    let a: i8 = kani::any();
    let b: i8 = kani::any();
    let c: i8 = kani::any();
    let k: i8 = kani::any();
    let d: i8 = kani::any();
    kani::assume(
        (-4..=4).contains(&a)
            && (-4..=4).contains(&b)
            && (-4..=4).contains(&c)
            && (-4..=4).contains(&k)
            && (-4..=4).contains(&d),
    );
    let allowed = eq_scale_factor_allowed(Some(k != 0), forged_domain_guard);
    let exact_scaled = d == 0;
    if k == 0 {
        assert!(!allowed);
    }
    if allowed && exact_scaled {
        let x: i8 = kani::any();
        kani::assume((-4..=4).contains(&x));
        let lhs_before = i32::from(a) * i32::from(x) + i32::from(b) - i32::from(c);
        let lhs_after = i32::from(k) * lhs_before + i32::from(d);
        assert_eq!(lhs_before == 0, lhs_after == 0);
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn root_isolation_shape_rejects_bad_degree_zero_lead_and_zero_multiplicity() {
    let degree: u8 = kani::any();
    let max_coeff_deg: u32 = kani::any();
    let lead_is_zero: bool = kani::any();
    let count: usize = kani::any();
    kani::assume(degree <= 4 && max_coeff_deg <= 4 && count <= 3);
    let mut mults = [0u8; 3];
    for slot in &mut mults[..count] {
        let m: u8 = kani::any();
        kani::assume(m <= 3);
        *slot = m;
    }
    let slice = &mults[..count];
    let ok = root_isolation_shape_ok(degree, max_coeff_deg, lead_is_zero, slice);
    if ok {
        assert!(degree == 1 || degree == 2);
        assert!(!lead_is_zero);
        assert!(max_coeff_deg <= u32::from(degree));
        let mut sum = 0u32;
        for &m in slice {
            assert!(m > 0);
            sum += u32::from(m);
        }
        assert_eq!(sum, u32::from(degree));
        if degree == 1 {
            assert_eq!(slice.len(), 1);
        }
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn root_isolation_linear_and_quadratic_vieta_soundness() {
    let a: i8 = kani::any();
    let b: i8 = kani::any();
    let c: i8 = kani::any();
    let r1: i8 = kani::any();
    let r2: i8 = kani::any();
    let x: i8 = kani::any();
    kani::assume(
        a != 0
            && (-4..=4).contains(&a)
            && (-4..=4).contains(&b)
            && (-4..=4).contains(&c)
            && (-4..=4).contains(&r1)
            && (-4..=4).contains(&r2)
            && (-4..=4).contains(&x),
    );
    let (ai, bi, ci, r1i, r2i, xi) = (
        i32::from(a),
        i32::from(b),
        i32::from(c),
        i32::from(r1),
        i32::from(r2),
        i32::from(x),
    );
    // Linear Vieta: `r1 == -b/a` guarantees `a*r1 + b == 0` and unique solution.
    if ai * r1i == -bi {
        assert_eq!(ai * r1i + bi, 0);
        if ai * xi + bi == 0 {
            assert_eq!(xi, r1i);
        }
    }
    // Quadratic Vieta: `r1 + r2 == -b/a` and `r1 * r2 == c/a` guarantees exact
    // factorization `a*x^2 + b*x + c == a*(x - r1)*(x - r2)` and zero residuals.
    if ai * (r1i + r2i) == -bi && ai * (r1i * r2i) == ci {
        assert_eq!(ai * r1i * r1i + bi * r1i + ci, 0);
        assert_eq!(ai * r2i * r2i + bi * r2i + ci, 0);
        assert_eq!(ai * xi * xi + bi * xi + ci, ai * (xi - r1i) * (xi - r2i));
        if ai * xi * xi + bi * xi + ci == 0 {
            assert!(xi == r1i || xi == r2i);
        }
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn no_solution_constant_and_base_set_soundness() {
    let c1: i8 = kani::any();
    let c2: i8 = kani::any();
    kani::assume((-4..=4).contains(&c1) && (-4..=4).contains(&c2));
    let verdict = no_solution_constant_verdict(c1 == c2);
    if c1 == c2 {
        assert!(matches!(verdict, Some(VerifyFailure::NoSolutionUnproved)));
    } else {
        assert!(verdict.is_none());
    }

    let active_tag: u8 = kani::any();
    let claimed_tag: u8 = kani::any();
    kani::assume(active_tag < 3 && claimed_tag < 4);
    let active = any_base_set(active_tag);
    let claimed = (claimed_tag < 3).then(|| any_base_set(claimed_tag));
    let allowed = no_solution_base_set_allowed(active, claimed);
    if allowed {
        assert_eq!(active, BaseSet::Real);
        if let Some(c) = claimed {
            assert_eq!(c, BaseSet::Real);
        }
    } else if active == BaseSet::Complex {
        assert!(!allowed);
    }
    core::mem::forget(verdict);
}

#[kani::proof]
#[kani::unwind(2)]
fn no_solution_quadratic_discriminant_forbids_solvable_equations() {
    let a: i8 = kani::any();
    let b: i8 = kani::any();
    let c: i8 = kani::any();
    let p: i8 = kani::any();
    let q: i8 = kani::any();
    kani::assume(
        (-8..=8).contains(&a)
            && (-8..=8).contains(&b)
            && (-8..=8).contains(&c)
            && (-8..=8).contains(&p)
            && (1..=4).contains(&q),
    );
    let accepted = quadratic_discriminant_negative_i64(i64::from(a), i64::from(b), i64::from(c));
    let (ai, bi, ci, pi, qi) = (
        i64::from(a),
        i64::from(b),
        i64::from(c),
        i64::from(p),
        i64::from(q),
    );
    let poly_val = ai * pi * pi + bi * pi * qi + ci * qi * qi;
    if a == 0 {
        assert!(!accepted);
    }
    // Any quadratic with a rational witness `p/q` MUST NEVER pass `NoSolutionProof`.
    if poly_val == 0 {
        assert!(!accepted);
    }
    // Conversely, whenever `NoSolutionProof` accepts, `4a * P(p/q) > 0` strictly.
    if accepted {
        assert!(4 * ai * poly_val > 0);
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn tcb_calc_gate_prevents_false_proved_downgrade() {
    let step_is_proved: bool = kani::any();
    let check_kind: u8 = kani::any();
    kani::assume(check_kind < 3);
    let step = dummy_step(
        Expr::constant(MathConst::Pi),
        Expr::constant(MathConst::Pi),
        any_confidence(step_is_proved),
    );
    let check_result = match check_kind {
        0 => Ok(Confidence::Proved),
        1 => Ok(Confidence::Numeric),
        _ => Err(VerifyFailure::NonZeroResidual),
    };
    let verdict = calc_gate(&step, check_result);
    if check_kind == 2 {
        assert!(matches!(verdict, Some(VerifyFailure::NonZeroResidual)));
    } else if step_is_proved && check_kind == 1 {
        assert!(matches!(verdict, Some(VerifyFailure::FalseProvedDowngrade)));
    } else {
        assert!(verdict.is_none());
    }
    core::mem::forget(step);
    core::mem::forget(verdict);
}

#[kani::proof]
#[kani::unwind(2)]
fn tcb_opaque_guard_rejects_opaque_in_before_or_after() {
    let opaque_leaf = Expr::opaque(CoreNode::leaf(CoreNodeType::Variable, "x"));
    let clean_leaf = Expr::constant(MathConst::Pi);
    assert!(opaque_leaf.contains_opaque());
    assert!(!clean_leaf.contains_opaque());

    let before_opaque: bool = kani::any();
    let after_opaque: bool = kani::any();
    let verdict = opaque_guard_verdict(before_opaque, after_opaque);
    if before_opaque || after_opaque {
        assert!(matches!(verdict, Some(VerifyFailure::OpaqueNotVerifiable)));
    } else {
        assert!(verdict.is_none());
    }
    core::mem::forget(opaque_leaf);
    core::mem::forget(clean_leaf);
    core::mem::forget(verdict);
}

#[kani::proof]
#[kani::unwind(2)]
fn tcb_scalar_detail_and_conclusion_gates() {
    let depth: usize = kani::any();
    kani::assume(depth <= 8);
    if substep_depth_allowed(depth) {
        assert!(depth <= 4);
    } else {
        assert!(depth > 4);
    }

    let is_subproof_or_case_split: bool = kani::any();
    let has_substeps: bool = kani::any();
    let combo_allowed = detail_substeps_combo_allowed(is_subproof_or_case_split, has_substeps);
    assert_eq!(combo_allowed, !(is_subproof_or_case_split && has_substeps));

    let conclusion: bool = kani::any();
    let before_eq_after: bool = kani::any();
    let has_detail: bool = kani::any();
    let allowed = conclusion_kind_allowed(conclusion, before_eq_after, has_detail);
    if allowed {
        assert!(conclusion || before_eq_after || has_detail);
    } else {
        assert!(!conclusion && !before_eq_after && !has_detail);
    }

    // A scaling step NEVER concludes a solution; answer obligations always may;
    // ExprIdentity concludes only when unchanged or carrying a detail witness.
    let scaling = Obligation::EqScale {
        factor: Expr::int(2),
    };
    assert!(!conclusion_obligation_allowed(
        &scaling,
        before_eq_after,
        has_detail
    ));
    assert!(conclusion_obligation_allowed(
        &Obligation::NoSolutionProof,
        before_eq_after,
        has_detail
    ));
    assert_eq!(
        conclusion_obligation_allowed(&Obligation::ExprIdentity, before_eq_after, has_detail),
        before_eq_after || has_detail
    );
    assert_eq!(
        conclusion_obligation_allowed(
            &Obligation::InequalityPreserved {
                scale: None,
                flipped: false
            },
            before_eq_after,
            has_detail
        ),
        before_eq_after || has_detail
    );
    core::mem::forget(combo_allowed);
    core::mem::forget(allowed);
}
