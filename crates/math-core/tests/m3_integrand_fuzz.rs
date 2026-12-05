//! Milestone 3 flagship soundness gate: 10,000 randomized integrands with
//! double-independent verification and zero-false-Proved auditing.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;
use std::time::Instant;

use math_core::ast::{Answer, Confidence, Expr, FuncKind, MathConst, Opts, SymbolId};
use math_core::verify::fixtures::{verify_diff, verify_eval_real};
use math_core::{solve, verify};

const SEED: u64 = 0x5255_5354_4D33_0001;
const SAMPLE_POINTS: &[f64] = &[
    0.37, 0.73, 1.19, 1.63, 2.27, 2.91, -0.41, -0.89, -1.37, -2.13,
];

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = u64::try_from(hi - lo + 1).unwrap();
        lo + i64::try_from(self.next_u64() % span).unwrap()
    }

    fn nonzero(&mut self, lo: i64, hi: i64) -> i64 {
        loop {
            let v = self.range(lo, hi);
            if v != 0 {
                return v;
            }
        }
    }

    fn usize_below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap()).unwrap()
    }
}

fn coeff(rng: &mut Rng) -> Expr {
    if rng.usize_below(4) == 0 {
        let n = rng.nonzero(-5, 5);
        let d = rng.range(2, 4);
        Expr::rat(n, d)
    } else {
        Expr::int(rng.nonzero(-6, 6))
    }
}

fn linear(rng: &mut Rng, x: &Expr) -> Expr {
    let k = rng.nonzero(-4, 4);
    let b = rng.range(-5, 5);
    Expr::add(vec![Expr::mul(vec![Expr::int(k), x.clone()]), Expr::int(b)])
}

fn gen_poly(rng: &mut Rng, x: &Expr) -> Expr {
    let deg = rng.usize_below(6);
    let mut terms = Vec::with_capacity(deg + 1);
    for p in 0..=deg {
        if p == deg || rng.usize_below(2) == 0 {
            let c = coeff(rng);
            let term = match p {
                0 => c,
                1 => Expr::mul(vec![c, x.clone()]),
                k => Expr::mul(vec![
                    c,
                    Expr::pow(x.clone(), Expr::int(i64::try_from(k).unwrap())),
                ]),
            };
            terms.push(term);
        }
    }
    Expr::add(terms)
}

fn gen_trig(rng: &mut Rng, x: &Expr) -> Expr {
    let a = coeff(rng);
    let c = coeff(rng);
    let t1 = Expr::mul(vec![a, Expr::func(FuncKind::Sin, vec![linear(rng, x)])]);
    let t2 = Expr::mul(vec![c, Expr::func(FuncKind::Cos, vec![linear(rng, x)])]);
    match rng.usize_below(3) {
        0 => t1,
        1 => t2,
        _ => Expr::add(vec![t1, t2]),
    }
}

fn gen_exp_shifted(rng: &mut Rng, x: &Expr) -> Expr {
    let a = coeff(rng);
    let lin = linear(rng, x);
    match rng.usize_below(3) {
        0 => Expr::mul(vec![a, Expr::pow(Expr::Const(MathConst::E), lin)]),
        1 => Expr::mul(vec![a, Expr::pow(lin, Expr::int(-1))]),
        _ => {
            let n = rng.range(2, 4);
            Expr::mul(vec![a, Expr::pow(lin, Expr::int(n))])
        }
    }
}

fn gen_by_parts(rng: &mut Rng, x: &Expr) -> Expr {
    let a = Expr::int(rng.nonzero(-5, 5));
    let k = Expr::mul(vec![Expr::int(rng.nonzero(-3, 3)), x.clone()]);
    match rng.usize_below(4) {
        0 => {
            let m = rng.range(1, 2);
            Expr::mul(vec![
                a,
                Expr::pow(x.clone(), Expr::int(m)),
                Expr::pow(Expr::Const(MathConst::E), k),
            ])
        }
        1 => Expr::mul(vec![a, x.clone(), Expr::func(FuncKind::Sin, vec![k])]),
        2 => Expr::mul(vec![a, x.clone(), Expr::func(FuncKind::Cos, vec![k])]),
        _ => {
            let m = rng.range(0, 2);
            let ln = Expr::func(FuncKind::Ln, vec![x.clone()]);
            if m == 0 {
                Expr::mul(vec![a, ln])
            } else {
                Expr::mul(vec![a, Expr::pow(x.clone(), Expr::int(m)), ln])
            }
        }
    }
}

fn gen_partial_fractions(rng: &mut Rng, x: &Expr) -> Expr {
    let num = linear(rng, x);
    if rng.usize_below(2) == 0 {
        let r1 = rng.range(-4, 4);
        let mut r2 = rng.range(-4, 4);
        if r2 == r1 {
            r2 += 1;
        }
        let d1 = Expr::add(vec![x.clone(), Expr::int(-r1)]);
        let d2 = Expr::add(vec![x.clone(), Expr::int(-r2)]);
        let denom = Expr::mul(vec![d1, d2]);
        Expr::mul(vec![num, Expr::pow(denom, Expr::int(-1))])
    } else {
        let c = rng.range(1, 4);
        let denom = Expr::add(vec![Expr::pow(x.clone(), Expr::int(2)), Expr::int(c * c)]);
        Expr::mul(vec![num, Expr::pow(denom, Expr::int(-1))])
    }
}

fn gen_usub_or_nonelem(rng: &mut Rng, x: &Expr) -> Expr {
    let a = Expr::int(rng.nonzero(-5, 5));
    match rng.usize_below(5) {
        0 => {
            let k = rng.nonzero(-3, 3);
            let exp = Expr::mul(vec![Expr::int(k), Expr::pow(x.clone(), Expr::int(2))]);
            Expr::mul(vec![
                a,
                x.clone(),
                Expr::pow(Expr::Const(MathConst::E), exp),
            ])
        }
        1 => {
            let m = rng.range(1, 3);
            Expr::mul(vec![
                a,
                Expr::pow(Expr::func(FuncKind::Sin, vec![x.clone()]), Expr::int(m)),
                Expr::func(FuncKind::Cos, vec![x.clone()]),
            ])
        }
        2 => Expr::pow(
            Expr::Const(MathConst::E),
            Expr::pow(x.clone(), Expr::int(2)),
        ),
        3 => Expr::mul(vec![
            Expr::func(FuncKind::Sin, vec![x.clone()]),
            Expr::pow(x.clone(), Expr::int(-1)),
        ]),
        _ => {
            let num = Expr::add(vec![Expr::pow(x.clone(), Expr::int(2)), Expr::int(1)]);
            let den = Expr::add(vec![Expr::pow(x.clone(), Expr::int(4)), Expr::int(1)]);
            Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
        }
    }
}

fn eval_at(expr: &Expr, x: &SymbolId, val: f64) -> Option<f64> {
    let mut env = BTreeMap::new();
    env.insert(x.clone(), val);
    verify_eval_real(expr, &env).filter(|v| v.is_finite() && v.abs() < 1e7)
}

/// Independently spot-checks derivative evaluation and central differences across
/// all valid deterministic sample points to guard against false `Proved` labels.
fn independent_proved_audit(integrand: &Expr, primitive: &Expr, x: &SymbolId) -> bool {
    let Ok(deriv) = verify_diff(primitive, x.as_str()) else {
        return false;
    };
    let h = 1e-6;
    let mut matched = 0usize;
    for &p in SAMPLE_POINTS {
        let (Some(f_val), Some(d_val)) = (eval_at(integrand, x, p), eval_at(&deriv, x, p)) else {
            continue;
        };
        if (d_val - f_val).abs() > 1e-6 * (1.0 + f_val.abs()) {
            return false;
        }
        if let (Some(left), Some(right)) =
            (eval_at(primitive, x, p - h), eval_at(primitive, x, p + h))
        {
            let slope = (right - left) / (2.0 * h);
            if (slope - f_val).abs() > 1e-3 * (1.0 + f_val.abs()) {
                return false;
            }
        }
        matched += 1;
    }
    matched >= 3
}

type GenFn = fn(&mut Rng, &Expr) -> Expr;

#[derive(Default)]
struct FuzzStats {
    solved: usize,
    proved: usize,
    numeric: usize,
    rejected: usize,
    false_proved: usize,
}

fn check_case(integrand: &Expr, x_sym: &SymbolId, opts: &Opts, idx: usize, stats: &mut FuzzStats) {
    let problem = Expr::integral(integrand.clone(), Some(x_sym.clone()), None);
    match solve(&problem, opts) {
        Ok(sol) => {
            stats.solved += 1;
            let report = verify(&sol);
            assert!(
                report.passed(),
                "verifier rejected solved integrand #{idx}: {integrand} -> {report:?}"
            );
            assert_eq!(
                report.overall_confidence(),
                Some(sol.confidence),
                "confidence mismatch on {integrand}"
            );
            let Answer::Antiderivative { expr: prim, .. } = &sol.answer else {
                panic!(
                    "expected Antiderivative for {integrand}, got {:?}",
                    sol.answer
                );
            };
            if sol.confidence == Confidence::Proved {
                stats.proved += 1;
                if !independent_proved_audit(integrand, prim, x_sym) {
                    stats.false_proved += 1;
                }
            } else {
                stats.numeric += 1;
            }
        }
        Err(_) => stats.rejected += 1,
    }
}

#[test]
fn ten_thousand_randomized_integrands_have_zero_panics_and_zero_false_proved() {
    let start = Instant::now();
    let mut rng = Rng(SEED);
    let x_sym = SymbolId::new("x");
    let x_expr = Expr::Symbol(x_sym.clone());
    let opts = Opts::new();
    let mut stats = FuzzStats::default();

    let plan: [(usize, GenFn); 6] = [
        (2_500, gen_poly),
        (1_500, gen_trig),
        (1_500, gen_exp_shifted),
        (1_500, gen_by_parts),
        (1_500, gen_partial_fractions),
        (1_500, gen_usub_or_nonelem),
    ];
    for (count, generator) in plan {
        for idx in 0..count {
            let integrand = generator(&mut rng, &x_expr);
            check_case(&integrand, &x_sym, &opts, idx, &mut stats);
        }
    }

    let elapsed = start.elapsed();
    println!(
        "m3_integrand_fuzz: solved={} proved={} numeric={} rejected={} false_proved={} elapsed={elapsed:?}",
        stats.solved, stats.proved, stats.numeric, stats.rejected, stats.false_proved
    );
    assert_eq!(stats.proved + stats.numeric, stats.solved);
    assert_eq!(
        stats.false_proved, 0,
        "CRITICAL: found {} false Confidence::Proved labels across 10,000 integrands",
        stats.false_proved
    );
    assert!(
        stats.solved >= 7_500 && stats.proved >= 7_000,
        "expected >= 7,500 solved and >= 7,000 proved, got solved={} proved={} numeric={} rejected={} elapsed={elapsed:?}",
        stats.solved,
        stats.proved,
        stats.numeric,
        stats.rejected,
    );
}

#[test]
fn proved_primary_is_never_downgraded_by_weaker_alternative() {
    let x = SymbolId::new("x");
    let x_e = Expr::Symbol(x.clone());
    let body = Expr::mul(vec![
        Expr::int(-4),
        Expr::func(FuncKind::Sin, vec![x_e.clone()]),
        Expr::func(FuncKind::Cos, vec![x_e]),
    ]);
    let sol = solve(&Expr::integral(body, Some(x), None), &Opts::new()).unwrap();
    let report = verify(&sol);
    assert!(report.passed());
    assert_eq!(sol.confidence, Confidence::Proved);
    assert_eq!(report.overall_confidence(), Some(Confidence::Proved));
}
