//! Clean-room M3 textbook families for symbolic trig identities, exponential
//! infinity limits, and cyclic sine-cosine substitution integrals.

use math_core::ast::Expr;
use math_core::{DivergenceKind, MethodId};

use crate::families::helpers::{VARS_SINGLE, ast_cos, ast_poly, ast_sin, expr_probes};
use crate::fmt_expr::{frac, linear, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, FD_POINTS_DEFAULT, PlantedTruth};
use crate::types::{Tier, Topic};

/// Safe finite-difference probes for trigonometric identities without poles.
const TRIG_PROBES: &[f64] = &[0.17, 0.29, 0.41, 0.53, -0.23];

/// `T5`/`T6` M3 extra textbook families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m3_trig_symbolic_id",
        tier: Tier::T5,
        topic: Topic::Trigonometry,
        difficulty_weight: 22,
        expected_methods: &[MethodId::TrigStandard],
        tags: &[Tag::Identity],
        allowed_vars: VARS_SINGLE,
        build: build_symbolic_identity,
    },
    FamilySpec {
        id: "m3_limit_exp_inf",
        tier: Tier::T5,
        topic: Topic::Limits,
        difficulty_weight: 84,
        expected_methods: &[MethodId::LimitLHopital, MethodId::LimitTaylor],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_exp_inf,
    },
    FamilySpec {
        id: "m3_int_cyclic_trig",
        tier: Tier::T6,
        topic: Topic::Integrals,
        difficulty_weight: 33,
        expected_methods: &[MethodId::IntegralSubstitution, MethodId::IntegralByParts],
        tags: &[],
        allowed_vars: VARS_SINGLE,
        build: build_cyclic_trig,
    },
];

fn symbol_case(body: &str, truth: PlantedTruth, var: &'static str) -> BuiltCase {
    BuiltCase {
        protocol: wrap(body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth,
        var: Some(var),
        notes: None,
    }
}

fn build_symbolic_identity(ctx: &mut GenCtx) -> BuiltCase {
    let v = ctx.var;
    match ctx.rng.range_usize(0, 9) {
        0..=6 => {
            let k = ctx.rng.range_i64(1, ctx.scaled(40, 120));
            let phase = ctx.rng.range_i64(-ctx.scaled(40, 120), ctx.scaled(40, 120));
            let arg = linear(k, phase, v);
            let body = format!("sin({{{arg}}})^2+cos({{{arg}}})^2");
            symbol_case(&body, expr_probes(TRIG_PROBES, |_| 1.0), v)
        }
        7..=8 => {
            let k = ctx.rng.range_i64(2, ctx.scaled(20, 60));
            let arg = linear(k, 0, v);
            let body = format!("1+tan({{{arg}}})^2");
            symbol_case(
                &body,
                expr_probes(TRIG_PROBES, move |x| 1.0 / (k as f64 * x).cos().powi(2)),
                v,
            )
        }
        _ => {
            // Keep linear slope at 1 so double-angle reduction matches the canonicalized argument.
            let phase = ctx.rng.range_i64(-ctx.scaled(40, 120), ctx.scaled(40, 120));
            let arg = linear(1, phase, v);
            let body = format!("2*sin({{{arg}}})*cos({{{arg}}})");
            symbol_case(
                &body,
                expr_probes(TRIG_PROBES, move |x| (2.0 * (x + phase as f64)).sin()),
                v,
            )
        }
    }
}

fn build_exp_inf(ctx: &mut GenCtx) -> BuiltCase {
    let v = ctx.var;
    if ctx.rng.chance(60) {
        let a = ctx.rng.range_i64(2, ctx.scaled(20, 50));
        let n = ctx.rng.range_i64(2, ctx.scaled(2, 3));
        let c = ctx.rng.range_i64(1, ctx.scaled(10, 30));
        let body = format!(
            "lim({{{v}}},{{inf}},{{{}}})",
            frac(
                &format!("{c}*\\e^({})", linear(a, 0, v)),
                &format!("{v}^{n}")
            )
        );
        BuiltCase {
            protocol: wrap(&body),
            opts: Default::default(),
            expected: ExpectedOutcome::Diverges(DivergenceKind::PosInfinity),
            truth: PlantedTruth::StructuralOnly,
            var: Some(v),
            notes: Some("diverges"),
        }
    } else {
        let b = ctx.rng.range_i64(1, 5);
        // Keep a*b <= 30 so e^(a*b) stays well-conditioned for numeric verification.
        let a_max = match b {
            1 => 14,
            2 => 10,
            3 => 8,
            4 => 6,
            _ => 5,
        };
        let a = ctx.rng.range_i64(1, a_max);
        let body = format!(
            "lim({{{v}}},{{inf}},{{(1+{})^({b}*{v})}})",
            frac(&a.to_string(), v)
        );
        symbol_case(&body, PlantedTruth::ExactValue(((a * b) as f64).exp()), v)
    }
}

fn build_cyclic_trig(ctx: &mut GenCtx) -> BuiltCase {
    let k = ctx.rng.range_i64(1, ctx.scaled(30, 80));
    let a = ctx.rng.range_i64(1, ctx.scaled(12, 25));
    let v = ctx.var;
    let arg = ast_poly(&[a, 0], v);
    let integrand = Expr::mul(vec![Expr::int(k), ast_sin(arg.clone()), ast_cos(arg)]);
    let scaled = linear(a, 0, v);
    let body = format!("integral({{{k}*sin({{{scaled}}})*cos({{{scaled}}})}},{{{v}}})");
    BuiltCase {
        protocol: wrap(&body),
        opts: Default::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Antiderivative),
        truth: PlantedTruth::AntiderivFiniteDiff {
            integrand,
            points: FD_POINTS_DEFAULT.to_vec(),
        },
        var: Some(v),
        notes: None,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests {
    use super::FAMILIES;
    use crate::registry::build_family;

    #[test]
    fn extra_families_generate_solvable_cases() {
        for spec in FAMILIES {
            for seed in 0..8 {
                let (problem, _) =
                    build_family(spec, seed, 5_000, None, None).expect("extra family should build");
                assert!(!problem.protocol.is_empty());
            }
        }
    }
}
