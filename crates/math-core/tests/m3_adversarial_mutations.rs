//! Milestone 3 adversarial mutation soundness gate: 2,400 category-tracked
//! antiderivative mutations + 50 interior-pole FTC attacks + forged Proved checks.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Domain, Expr, FuncKind, MathConst, MethodId, Obligation, Opts, Solution,
    SymbolId, VerifyFailure,
};
use math_core::verify::fixtures;
use math_core::{parse_protocol, solve, to_expr, verify};

const SEED: u64 = 0x5255_5354_4D33_AD7E;
const CATEGORIES: [&str; 6] = [
    "wrong_sign",
    "constant_scale",
    "dropped_term",
    "wrong_exponent",
    "dropped_chain_factor",
    "forged_proved",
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
}

fn gen_integrand(rng: &mut Rng, family: usize, x: &Expr) -> Expr {
    let a = Expr::int(rng.nonzero(-5, 5));
    let b = Expr::int(rng.nonzero(-4, 4));
    let k = Expr::int(rng.nonzero(-3, 3));
    match family % 5 {
        0 => Expr::add(vec![
            Expr::mul(vec![a, Expr::pow(x.clone(), Expr::int(rng.range(1, 4)))]),
            b,
        ]),
        1 => Expr::mul(vec![
            a,
            Expr::func(FuncKind::Sin, vec![Expr::mul(vec![k, x.clone()])]),
        ]),
        2 => Expr::mul(vec![
            a,
            Expr::pow(Expr::Const(MathConst::E), Expr::mul(vec![k, x.clone()])),
        ]),
        3 => Expr::mul(vec![
            a,
            x.clone(),
            Expr::pow(Expr::Const(MathConst::E), x.clone()),
        ]),
        _ => {
            let r1 = rng.range(-3, 3);
            let r2 = r1 + rng.range(1, 3);
            let den = Expr::mul(vec![
                Expr::add(vec![x.clone(), Expr::int(-r1)]),
                Expr::add(vec![x.clone(), Expr::int(-r2)]),
            ]);
            Expr::mul(vec![a, Expr::pow(den, Expr::int(-1))])
        }
    }
}

fn drop_term_mutation(prim: &Expr, x: &Expr) -> Expr {
    if let Expr::Add(items) = prim
        && items.len() >= 2
    {
        return Expr::add(items[..items.len() - 1].to_vec());
    }
    Expr::add(vec![prim.clone(), x.clone()])
}

fn wrong_exponent_mutation(prim: &Expr, x: &Expr) -> Expr {
    match prim {
        Expr::Pow(base, exp) if matches!(exp.as_ref(), Expr::Int(_)) => Expr::pow(
            base.as_ref().clone(),
            Expr::add(vec![exp.as_ref().clone(), Expr::int(1)]),
        ),
        Expr::Add(items) if !items.is_empty() => {
            let mut next = items.clone();
            next[0] = wrong_exponent_mutation(&next[0], x);
            Expr::add(next)
        }
        _ => Expr::add(vec![
            prim.clone(),
            Expr::mul(vec![Expr::rat(1, 7), Expr::pow(x.clone(), Expr::int(2))]),
        ]),
    }
}

fn mutate_solution(base: &Solution, corrupted_expr: Expr, force_proved: bool) -> Solution {
    let mut mutated = base.clone();
    if let Some(step) = mutated.steps.last_mut() {
        step.after = corrupted_expr.clone();
        if force_proved {
            step.confidence = Confidence::Proved;
        }
    }
    if let Answer::Antiderivative { expr, .. } = &mut mutated.answer {
        *expr = corrupted_expr;
    }
    if force_proved {
        mutated.confidence = Confidence::Proved;
    }
    mutated
}

fn collect_base_solutions(x_sym: &SymbolId, x_expr: &Expr) -> Vec<Solution> {
    let mut rng = Rng(SEED);
    let opts = Opts::new();
    let mut out = Vec::with_capacity(400);
    for attempt in 0..4_000usize {
        let integrand = gen_integrand(&mut rng, attempt, x_expr);
        let problem = Expr::integral(integrand, Some(x_sym.clone()), None);
        if let Ok(sol) = solve(&problem, &opts)
            && verify(&sol).passed()
        {
            out.push(sol);
            if out.len() == 400 {
                break;
            }
        }
    }
    assert_eq!(out.len(), 400, "failed to collect 400 base solutions");
    out
}

#[test]
fn two_thousand_four_hundred_categorized_mutations_are_rejected() {
    let x_sym = SymbolId::new("x");
    let x_expr = Expr::Symbol(x_sym.clone());
    let base_solutions = collect_base_solutions(&x_sym, &x_expr);

    let mut per_cat_total = [0usize; 6];
    let mut per_cat_rejected = [0usize; 6];

    for sol in &base_solutions {
        let Answer::Antiderivative { expr: prim, .. } = &sol.answer else {
            panic!("expected Antiderivative");
        };
        let corruptions = [
            (Expr::mul(vec![Expr::int(-1), prim.clone()]), false),
            (Expr::mul(vec![Expr::int(2), prim.clone()]), false),
            (drop_term_mutation(prim, &x_expr), false),
            (wrong_exponent_mutation(prim, &x_expr), false),
            (Expr::mul(vec![Expr::rat(3, 5), prim.clone()]), false),
            (
                Expr::add(vec![
                    prim.clone(),
                    Expr::mul(vec![Expr::rat(1, 13), x_expr.clone()]),
                ]),
                true,
            ),
        ];
        for (cat, (bad_expr, force_proved)) in corruptions.into_iter().enumerate() {
            let mutated = mutate_solution(sol, bad_expr, force_proved);
            per_cat_total[cat] += 1;
            if !verify(&mutated).passed() {
                per_cat_rejected[cat] += 1;
            }
        }
    }

    for (cat, name) in CATEGORIES.iter().enumerate() {
        assert_eq!(per_cat_total[cat], 400, "category {name}");
        if cat == 5 {
            assert_eq!(
                per_cat_rejected[cat], per_cat_total[cat],
                "100% of forged_proved mutations must be rejected"
            );
        } else {
            assert!(
                per_cat_rejected[cat] * 100 >= per_cat_total[cat] * 99,
                "category {name} rejection too low: {}/{}",
                per_cat_rejected[cat],
                per_cat_total[cat]
            );
        }
    }
}

#[test]
fn dropped_chain_factors_on_compositions_are_rejected() {
    let x = SymbolId::new("x");
    let cases = [
        ("{integral({sin({3x})})}", "{-cos({3x})}"),
        (r"{integral({\e^(2x)})}", r"{\e^(2x)}"),
        (r"{integral({x*\e^(x^2)})}", r"{\e^(x^2)}"),
    ];
    for (input, bad_prim) in cases {
        let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
        let sol = solve(&problem, &Opts::new()).unwrap();
        let bad = to_expr(&parse_protocol(bad_prim).unwrap()).unwrap();
        let mutated = mutate_solution(&sol, bad, true);
        assert!(
            !verify(&mutated).passed(),
            "dropped chain factor passed on {input}"
        );
        assert_eq!(x.as_str(), "x");
    }
}

#[test]
fn forged_proved_on_numeric_only_solutions_is_rejected() {
    for input in [
        "{lim({inf},{(1+frac({1},{x}))^x})}",
        "{integral({3*sin({x})^2})}",
        "{integral_def({1},{inf},{frac({1},{x})})}",
    ] {
        let expr = to_expr(&parse_protocol(input).unwrap()).unwrap();
        let mut sol = solve(&expr, &Opts::new()).unwrap();
        if sol.confidence != Confidence::Numeric {
            continue;
        }
        sol.confidence = Confidence::Proved;
        for step in &mut sol.steps {
            step.confidence = Confidence::Proved;
        }
        let report = verify(&sol);
        assert!(!report.passed(), "forged Proved must fail on {input}");
        let saw_downgrade = report
            .step_reports
            .iter()
            .any(|s| s.failure == Some(VerifyFailure::FalseProvedDowngrade))
            || report
                .cross_step_failures
                .contains(&VerifyFailure::FalseProvedDowngrade);
        assert!(
            saw_downgrade,
            "expected FalseProvedDowngrade on {input}: {report:?}"
        );
    }
}

#[test]
fn fifty_interior_pole_ftc_sabotage_cases_are_100_percent_rejected() {
    let x_sym = SymbolId::new("x");
    let x_expr = Expr::Symbol(x_sym.clone());

    // Exact named cases must be rejected both by solve() and by verify().
    for raw in [
        "{integral_def({-1},{1},{frac({1},{x^2})})}",
        "{integral_def({-1},{1},{frac({1},{x})})}",
    ] {
        let p = to_expr(&parse_protocol(raw).unwrap()).unwrap();
        assert!(solve(&p, &Opts::new()).is_err(), "solve must reject {raw}");
    }

    for i in 0..50i64 {
        let pole = if i == 0 { 0 } else { (i % 5) - 2 };
        let lo = if i == 0 { -1 } else { pole - 1 - (i % 3) };
        let hi = if i == 0 { 1 } else { pole + 1 + ((i / 3) % 3) };
        let shifted = Expr::add(vec![x_expr.clone(), Expr::int(-pole)]);
        let (integrand, primitive) = if i % 2 == 0 {
            (
                Expr::pow(shifted.clone(), Expr::int(-2)),
                Expr::mul(vec![Expr::int(-1), Expr::pow(shifted, Expr::int(-1))]),
            )
        } else {
            (
                Expr::pow(shifted.clone(), Expr::int(-1)),
                Expr::func(FuncKind::Ln, vec![Expr::func(FuncKind::Abs, vec![shifted])]),
            )
        };
        let problem = Expr::integral(
            integrand,
            Some(x_sym.clone()),
            Some((Expr::int(lo), Expr::int(hi))),
        );
        let bogus = Expr::int(0);
        let mut step = fixtures::step(
            "integrate_definite",
            problem.clone(),
            bogus.clone(),
            Obligation::DefiniteIntegralCheck,
        );
        step.args = vec![primitive];
        let forged = fixtures::solution(
            problem,
            MethodId::IntegralDefinite,
            vec![step],
            Answer::Expr(bogus),
            Vec::new(),
            Domain::real(),
        );
        let report = verify(&forged);
        assert!(!report.passed(), "interior pole #{i} must be rejected");
        assert!(
            report
                .step_reports
                .iter()
                .any(|s| s.failure == Some(VerifyFailure::DefiniteIntegralDiscontinuity)),
            "interior pole #{i} must report DefiniteIntegralDiscontinuity"
        );
    }
}
