//! Shared deterministic harness for the M4 seven-topic fuzz suite.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

pub mod complex_comb;
pub mod func_ode;
pub mod matrix_vec;
pub mod series_conic;

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, FuncKind, MathConst, Opts, Unsupported,
};
use math_core::{solve, verify};

pub const SEEDS: [u64; 7] = [
    0x5255_5354_4D34_0001,
    0x5255_5354_4D34_0002,
    0x5255_5354_4D34_0003,
    0x5255_5354_4D34_0004,
    0x5255_5354_4D34_0005,
    0x5255_5354_4D34_0006,
    0x5255_5354_4D34_0007,
];
pub const TOPICS: [&str; 7] = [
    "complex",
    "combinatorics",
    "matrix_vector",
    "series",
    "conic",
    "function",
    "ode",
];
pub const SMOKE_PER_TOPIC: usize = 500;
pub const FULL_PER_TOPIC: usize = 10_000;

/// CI smoke count unless the full-fuzz environment switch is set.
#[must_use]
pub fn per_topic() -> usize {
    if std::env::var("RUSTMATH_M4_FULL_FUZZ").ok().as_deref() == Some("1") {
        FULL_PER_TOPIC
    } else {
        SMOKE_PER_TOPIC
    }
}

/// Total case budget across seven topics.
#[must_use]
pub const fn cases_for(full: bool) -> usize {
    if full {
        FULL_PER_TOPIC * 7
    } else {
        SMOKE_PER_TOPIC * 7
    }
}

/// Pinned SplitMix64 generator with zero OS entropy.
pub struct Rng(pub u64);

impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = u64::try_from(hi - lo + 1).unwrap();
        lo + i64::try_from(self.next_u64() % span).unwrap()
    }

    pub fn nonzero(&mut self, lo: i64, hi: i64) -> i64 {
        loop {
            let value = self.range(lo, hi);
            if value != 0 {
                return value;
            }
        }
    }

    pub fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap()).unwrap()
    }
}

/// One generated case and the audit tag it must satisfy.
pub struct CaseSpec {
    pub problem: Expr,
    pub opts: Opts,
    pub expect_reject: bool,
    pub ode_linear: Option<bool>,
}

impl CaseSpec {
    pub fn valid(problem: Expr, opts: Opts) -> Self {
        Self {
            problem,
            opts,
            expect_reject: false,
            ode_linear: None,
        }
    }

    pub fn reject(problem: Expr, opts: Opts) -> Self {
        Self {
            problem,
            opts,
            expect_reject: true,
            ode_linear: None,
        }
    }

    pub fn ode(problem: Expr, linear: bool) -> Self {
        Self {
            problem,
            opts: Opts::new(),
            expect_reject: false,
            ode_linear: Some(linear),
        }
    }
}

/// Counters reported per topic.
#[derive(Clone, Copy, Debug, Default)]
pub struct TopicStats {
    pub generated: usize,
    pub valid: usize,
    pub solved: usize,
    pub out_of_scope: usize,
    pub other_errors: usize,
    pub numeric_checked: usize,
    pub false_proved: usize,
}

/// Tiny expression constructors shared by the topic generators.
pub fn int(value: i64) -> Expr {
    Expr::int(value)
}
pub fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
pub fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
pub fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
pub fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
pub fn func(kind: FuncKind, args: Vec<Expr>) -> Expr {
    Expr::func(kind, args)
}
pub fn sqrt(arg: Expr) -> Expr {
    func(FuncKind::Sqrt, vec![arg])
}
pub fn ln(arg: Expr) -> Expr {
    func(FuncKind::Ln, vec![arg])
}
pub fn exp(arg: Expr) -> Expr {
    pow(Expr::constant(MathConst::E), arg)
}
pub fn sin(arg: Expr) -> Expr {
    func(FuncKind::Sin, vec![arg])
}
pub fn cos(arg: Expr) -> Expr {
    func(FuncKind::Cos, vec![arg])
}
pub fn frac(numer: Expr, denom: Expr) -> Expr {
    mul(vec![numer, pow(denom, int(-1))])
}

/// Runs one deterministic topic plan and enforces every M4 soundness invariant.
pub fn run_cases<F>(seed: u64, count: usize, mut generate: F) -> TopicStats
where
    F: FnMut(&mut Rng, usize) -> CaseSpec,
{
    let mut rng = Rng(seed);
    let mut stats = TopicStats::default();
    for index in 0..count {
        let spec = generate(&mut rng, index);
        stats.generated += 1;
        if !spec.expect_reject {
            stats.valid += 1;
        }
        match solve(&spec.problem, &spec.opts) {
            Ok(solution) => accept_solution(&spec, index, solution, &mut stats),
            Err(Unsupported::OutOfScope(_)) => {
                stats.out_of_scope += 1;
                assert!(
                    spec.expect_reject,
                    "case #{index} valid but out of scope: {}",
                    spec.problem
                );
            }
            Err(other) => {
                stats.other_errors += 1;
                assert!(
                    spec.expect_reject,
                    "case #{index} valid but failed with {other:?}: {}",
                    spec.problem
                );
            }
        }
    }
    assert_eq!(stats.false_proved, 0, "false Proved detected");
    if stats.valid > 0 {
        assert!(
            stats.solved * 100 >= stats.valid * 60,
            "solved rate below 60%: {}/{}",
            stats.solved,
            stats.valid
        );
    }
    stats
}

fn accept_solution(
    spec: &CaseSpec,
    index: usize,
    solution: math_core::Solution,
    stats: &mut TopicStats,
) {
    assert!(
        !spec.expect_reject,
        "case #{index} expected rejection: {}",
        spec.problem
    );
    stats.solved += 1;
    let report = verify(&solution);
    assert!(report.passed(), "verify rejected: {}", spec.problem);
    if audit_confidence(&solution, &report) {
        stats.numeric_checked += 1;
        if solution.confidence == Confidence::Proved
            || report.overall_confidence() == Some(Confidence::Proved)
        {
            stats.false_proved += 1;
        }
    }
    if let Some(linear) = spec.ode_linear
        && let Answer::Ode(ode) = &solution.answer
    {
        assert!(
            linear || ode.completeness != Completeness::Complete,
            "unlicensed ODE completeness: {}",
            spec.problem
        );
    }
}

fn audit_confidence(solution: &math_core::Solution, report: &math_core::Report) -> bool {
    let numeric = solution
        .steps
        .iter()
        .any(|step| step.confidence == Confidence::Numeric)
        || report
            .step_reports
            .iter()
            .any(|step| step.confidence == Some(Confidence::Numeric))
        || report.branch_reports.iter().any(|branch| {
            branch
                .step_reports
                .iter()
                .any(|step| step.confidence == Some(Confidence::Numeric))
        });
    if numeric {
        assert_ne!(report.overall_confidence(), Some(Confidence::Proved));
        assert_ne!(solution.confidence, Confidence::Proved);
    } else if solution.confidence == Confidence::Proved {
        assert_eq!(report.overall_confidence(), Some(Confidence::Proved));
    }
    numeric
}

pub fn report(topic: &str, stats: &TopicStats) {
    println!(
        "m4_fuzz {topic}: generated={} valid={} solved={} out_of_scope={} other_errors={} numeric={} false_proved={}",
        stats.generated,
        stats.valid,
        stats.solved,
        stats.out_of_scope,
        stats.other_errors,
        stats.numeric_checked,
        stats.false_proved,
    );
}
