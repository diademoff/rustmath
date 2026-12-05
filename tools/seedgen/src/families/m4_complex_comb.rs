//! `T7` M4 complex-number and combinatorics families with independent planted truth.
//!
//! Every value below is derived from integer generator parameters with plain
//! `f64` arithmetic; nothing here calls the solver, parser, or verifier.

use math_core::MethodId;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::{linear, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

const COMPLEX_ARITH: &[MethodId] = &[MethodId::ComplexArith];

/// All `T7` complex-number and combinatorics families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_complex_addsub",
        tier: Tier::T7,
        topic: Topic::Complex,
        difficulty_weight: 10,
        expected_methods: COMPLEX_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_addsub,
    },
    FamilySpec {
        id: "m4_complex_muldiv",
        tier: Tier::T7,
        topic: Topic::Complex,
        difficulty_weight: 15,
        expected_methods: COMPLEX_ARITH,
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_muldiv,
    },
    FamilySpec {
        id: "m4_complex_polar",
        tier: Tier::T7,
        topic: Topic::Complex,
        difficulty_weight: 20,
        expected_methods: &[MethodId::ComplexPolar],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_polar,
    },
    FamilySpec {
        id: "m4_complex_roots_quad",
        tier: Tier::T7,
        topic: Topic::Complex,
        difficulty_weight: 25,
        expected_methods: &[MethodId::ComplexPolyRoots],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_roots_quad,
    },
    FamilySpec {
        id: "m4_comb_factorial",
        tier: Tier::T7,
        topic: Topic::Combinatorics,
        difficulty_weight: 30,
        expected_methods: &[MethodId::CombinatoricsEval],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_factorial,
    },
    FamilySpec {
        id: "m4_comb_choose_perm",
        tier: Tier::T7,
        topic: Topic::Combinatorics,
        difficulty_weight: 40,
        expected_methods: &[MethodId::CombinatoricsEval],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_choose_perm,
    },
    FamilySpec {
        id: "m4_comb_binomial",
        tier: Tier::T7,
        topic: Topic::Combinatorics,
        difficulty_weight: 50,
        expected_methods: &[MethodId::BinomialExpansion],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_binomial,
    },
    FamilySpec {
        id: "m4_comb_budget",
        tier: Tier::T7,
        topic: Topic::Combinatorics,
        difficulty_weight: 60,
        expected_methods: &[],
        tags: &[Tag::OutOfScope, Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_budget,
    },
];

/// Formats a Gaussian-integer literal in keyboard-protocol syntax.
fn cx(re: i64, im: i64) -> String {
    if im == 0 {
        return re.to_string();
    }
    let term = match im.abs() {
        1 => "imag({})".to_owned(),
        m => format!("{m}*imag({{}})"),
    };
    if re == 0 {
        if im > 0 { term } else { format!("-{term}") }
    } else if im > 0 {
        format!("{re}+{term}")
    } else {
        format!("{re}-{term}")
    }
}

fn complex_case(body: String, re: f64, im: f64) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&body),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ComplexValue { re, im },
        var: None,
        notes: None,
    }
}

fn build_addsub(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(-6, 6);
    let b = ctx.rng.nonzero_i64(-6, 6);
    let c = ctx.rng.range_i64(-6, 6);
    let d = ctx.rng.nonzero_i64(-6, 6);
    if ctx.rng.chance(50) {
        complex_case(
            format!("({})+({})", cx(a, b), cx(c, d)),
            (a + c) as f64,
            (b + d) as f64,
        )
    } else {
        complex_case(
            format!("({})-({})", cx(a, b), cx(c, d)),
            (a - c) as f64,
            (b - d) as f64,
        )
    }
}

fn build_muldiv(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.range_i64(-5, 5);
    let b = ctx.rng.nonzero_i64(-5, 5);
    let c = ctx.rng.range_i64(-5, 5);
    let d = ctx.rng.nonzero_i64(-5, 5);
    match ctx.local_seed % 3 {
        0 => complex_case(
            format!("({})*({})", cx(a, b), cx(c, d)),
            (a * c - b * d) as f64,
            (a * d + b * c) as f64,
        ),
        1 => complex_case(format!("conj({{{}}})", cx(a, b)), a as f64, -(b as f64)),
        _ => {
            let denom = (c * c + d * d) as f64;
            complex_case(
                format!("frac({{{}}},{{{}}})", cx(a, b), cx(c, d)),
                ((a * c + b * d) as f64) / denom,
                ((b * c - a * d) as f64) / denom,
            )
        }
    }
}

fn build_polar(ctx: &mut GenCtx) -> BuiltCase {
    // Only axis/diagonal angles are exactly representable in polar form.
    const SHAPES: [(i64, i64); 6] = [(0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)];
    let (r, i) = SHAPES[(ctx.local_seed % 6) as usize];
    let scale = 1 + (ctx.local_seed / 6 % 9) as i64;
    let (a, b) = (r * scale, i * scale);
    BuiltCase {
        protocol: wrap(&cx(a, b)),
        opts: ProblemOpts {
            analysis_mode: Some(math_core::ast::AnalysisMode::ComplexPolar),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Complex),
        truth: PlantedTruth::ComplexValue {
            re: a as f64,
            im: b as f64,
        },
        var: None,
        notes: None,
    }
}

fn build_roots_quad(ctx: &mut GenCtx) -> BuiltCase {
    // Conjugate pairs and real pairs all keep integer coefficients.
    let (b, c, roots) = if ctx.local_seed.is_multiple_of(2) {
        let h = (ctx.local_seed / 2 % 15) as i64 - 7;
        let k = (ctx.local_seed / 30 % 5) as i64 + 1;
        (
            -2 * h,
            h * h + k * k,
            vec![(h as f64, -(k as f64)), (h as f64, k as f64)],
        )
    } else {
        let span = (ctx.local_seed / 2 % 9) as i64 + 1;
        let mid = (ctx.local_seed / 18 % 9) as i64 - 4;
        let (r1, r2) = (mid - span, mid + span);
        (
            -(r1 + r2),
            r1 * r2,
            vec![(r1 as f64, 0.0), (r2 as f64, 0.0)],
        )
    };
    let mut poly = String::from("x^2");
    if b != 0 {
        poly.push_str(if b > 0 { "+" } else { "-" });
        poly.push_str(&linear(b.abs(), 0, "x"));
    }
    if c != 0 {
        poly.push_str(if c > 0 { "+" } else { "-" });
        poly.push_str(&c.abs().to_string());
    }
    BuiltCase {
        protocol: wrap(&format!("{poly}=0")),
        opts: ProblemOpts {
            allow_complex: true,
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::RootSet),
        truth: PlantedTruth::ComplexRoots(roots),
        var: None,
        notes: None,
    }
}

fn factorial_u64(n: u64) -> u64 {
    (1..=n).fold(1u64, |acc, k| acc.saturating_mul(k))
}

fn build_factorial(ctx: &mut GenCtx) -> BuiltCase {
    let n = ctx.local_seed % 19;
    BuiltCase {
        protocol: wrap(&format!("factorial({{{n}}})")),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(factorial_u64(n) as f64),
        var: None,
        notes: None,
    }
}

fn choose_u64(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc = 1u64;
    for i in 0..k {
        acc = acc.saturating_mul(n - i) / (i + 1);
    }
    acc
}

fn perm_u64(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    ((n - k + 1)..=n).fold(1u64, |acc, v| acc.saturating_mul(v))
}

fn build_choose_perm(ctx: &mut GenCtx) -> BuiltCase {
    if ctx.local_seed.is_multiple_of(2) {
        let n = 5 + ctx.local_seed / 2 % 26;
        let k = 1 + ctx.local_seed / 52 % n;
        BuiltCase {
            protocol: wrap(&format!("choose({{{n}}},{{{k}}})")),
            opts: ProblemOpts::default(),
            expected: ExpectedOutcome::Solved(AnswerKind::Expr),
            truth: PlantedTruth::ExactValue(choose_u64(n, k) as f64),
            var: None,
            notes: None,
        }
    } else {
        let n = 1 + ctx.local_seed / 2 % 12;
        let k = 1 + ctx.local_seed / 24 % n;
        BuiltCase {
            protocol: wrap(&format!("permutation({{{n}}},{{{k}}})")),
            opts: ProblemOpts::default(),
            expected: ExpectedOutcome::Solved(AnswerKind::Expr),
            truth: PlantedTruth::ExactValue(perm_u64(n, k) as f64),
            var: None,
            notes: None,
        }
    }
}

fn build_binomial(ctx: &mut GenCtx) -> BuiltCase {
    let a = ctx.rng.nonzero_i64(-4, 4);
    let b = ctx.rng.nonzero_i64(-5, 5);
    let n = ctx.rng.range_i64(2, 8);
    let base = linear(a, b, "x");
    let points: Vec<(f64, f64)> = crate::truth::FD_POINTS_DEFAULT
        .iter()
        .map(|&x| (x, (a as f64 * x + b as f64).powi(n as i32)))
        .collect();
    BuiltCase {
        protocol: wrap(&format!("({base})^{n}")),
        opts: ProblemOpts {
            forced_method: Some("binomial_expansion"),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExprEquivProbes(points),
        var: Some("x"),
        notes: None,
    }
}

fn build_budget(ctx: &mut GenCtx) -> BuiltCase {
    let n = 501 + (ctx.local_seed % 11);
    BuiltCase {
        protocol: wrap(&format!("factorial({{{n}}})")),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::OutOfScope,
        truth: PlantedTruth::StructuralOnly,
        var: None,
        notes: Some("combinatorics-budget"),
    }
}
