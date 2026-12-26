//! Guards must track the original unknown even inside a compact proof.
use super::{expr, solve};
use math_core::{
    Answer, CaseItem, Expr, Opts, RelOp, StepDetail, SymbolId, num::Rat, poly::UniPoly,
    solve_with_report, verify,
};

fn exchange_leaves(items: &mut [CaseItem]) {
    for item in items {
        match item {
            CaseItem::ConditionalLeaf { branch_index } if *branch_index < 2 => {
                *branch_index = 1 - *branch_index;
            }
            CaseItem::Group { children, .. } => exchange_leaves(children),
            _ => {}
        }
    }
}

#[test]
fn different_guards_cannot_exchange_their_leaf_indices() {
    let mut sol = solve("{system({=({a*x+y},{1})},{=({x+a*y},{2})})}");
    let Some(StepDetail::CaseSplit { items, .. }) = &mut sol.steps[0].detail else {
        unreachable!()
    };
    let original = items.clone();
    exchange_leaves(items);
    assert_ne!(&original, items);
    assert!(!verify(&sol).passed());
}

fn at(e: &Expr, a: &Rat) -> Rat {
    UniPoly::from_expr(e, &SymbolId::new("a"))
        .expect("small polynomial")
        .expect("only a")
        .eval_rat(a)
        .expect("small rational")
}

fn satisfied(op: RelOp, r: &Rat) -> bool {
    match op {
        RelOp::Eq => r.is_zero(),
        RelOp::Neq => !r.is_zero(),
        RelOp::Le => !r.is_positive(),
        RelOp::Lt => r.is_negative(),
        RelOp::Ge => !r.is_negative(),
        RelOp::Gt => r.is_positive(),
        _ => unreachable!(),
    }
}

#[test]
fn bounds_on_the_unknown_must_filter_every_parametric_root() {
    let problem = expr("{system({=({2 abs({2x-a})+a+2x-8},{0})},{<=({1},{x})},{<=({x},{4})})}");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (sol, report) = solve_with_report(&problem, &opts).expect("guarded equation");
    assert!(report.passed() && verify(&sol).passed());
    assert_eq!(sol.problem, problem);
    let Answer::Conditional { branches } = sol.answer else {
        unreachable!()
    };
    // For a = k/6, both linear pieces have candidates on the grid x = n/36.
    // Test the unsquared absolute-value equation on the full bounded grid.
    for k in -18_i64..=30 {
        let a = Rat::from_i64(k)
            .checked_div(&Rat::from_i64(6))
            .expect("sixths");
        let mut active = branches.iter().filter(|b| {
            b.condition
                .guards()
                .iter()
                .all(|g| satisfied(g.op(), &at(g.lhs(), &a)))
        });
        let answer = &*active.next().expect("total").answer;
        assert!(active.next().is_none());
        let mut actual = match answer {
            Answer::NoSolution { .. } => Vec::new(),
            Answer::RootSet { roots, .. } => roots.iter().map(|r| at(&r.expr, &a)).collect(),
            _ => unreachable!(),
        };
        actual.sort();
        let expected = (36_i64..=144)
            .filter(|&n| 2 * (2 * n - 6 * k).abs() + 6 * k + 2 * n == 8 * 36)
            .map(|n| {
                Rat::from_i64(n)
                    .checked_div(&Rat::from_i64(36))
                    .expect("grid")
            })
            .collect::<Vec<_>>();
        assert_eq!(actual, expected, "a = {k}/6");
    }
}

#[test]
fn tangent_reduction_is_a_trigonometric_proof() {
    let problem = expr("{frac({1-2 (sin({x}))^2},{1+sin({2x})})=(a-1) tan({x})}");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (mut sol, report) = solve_with_report(&problem, &opts).expect("tan substitution");
    assert!(report.passed());
    assert_eq!(sol.method, math_core::MethodId::TrigEquation);
    sol.method = math_core::MethodId::ParametricStandard;
    assert!(!verify(&sol).passed());
}

fn specialize(e: &Expr, value: &Expr) -> Expr {
    match e {
        Expr::Symbol(s) if s.as_str() == "a" => value.clone(),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| specialize(x, value)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| specialize(x, value)).collect()),
        Expr::Pow(base, exp) => Expr::pow(specialize(base, value), specialize(exp, value)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| specialize(x, value)).collect()),
        _ => e.clone(),
    }
}

fn selected<'a>(s: &'a math_core::Solution, a: &Expr) -> &'a Answer {
    use math_core::canon::surd::QuadSurd;
    let Answer::Conditional { branches } = &s.answer else {
        unreachable!()
    };
    let mut matched = branches.iter().filter(|b| {
        b.condition.guards().iter().all(|g| {
            let lhs = QuadSurd::try_from_expr(&specialize(g.lhs(), a))
                .expect("exact expression")
                .expect("surd");
            let ord = lhs.sign_real().expect("real");
            satisfied(g.op(), &Rat::from_i64(i64::from(ord as i8)))
        })
    });
    let b = matched.next().expect("covered");
    assert!(matched.next().is_none());
    &b.answer
}

#[test]
fn the_negative_roots_of_a_quadratic_change_at_surd_boundaries() {
    let p = expr("{system({=({x^2+4a x+8a^2-9},{0})},{<({x},{0})})}");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (mut sol, report) = solve_with_report(&p, &opts).expect("negative roots");
    assert_eq!(sol.problem, p);
    assert!(report.passed() && verify(&sol).passed());
    // The discriminant is 36-16a². A root crosses zero when 8a²=9.
    for (a, count, mult) in [
        ("{frac({-3},{2})}", 0, 0),
        ("{frac({-3*root2({2})},{4})}", 0, 0),
        ("{-1}", 1, 1),
        ("{0}", 1, 1),
        ("{frac({3*root2({2})},{4})}", 1, 1),
        ("{frac({5},{4})}", 2, 1),
        ("{frac({3},{2})}", 1, 2),
        ("{2}", 0, 0),
    ] {
        match selected(&sol, &expr(a)) {
            Answer::NoSolution { .. } => assert_eq!(count, 0, "{a}"),
            Answer::RootSet { roots, .. } => {
                assert_eq!(roots.len(), count, "{a}");
                assert!(roots.iter().all(|r| r.multiplicity == mult), "{a}");
            }
            _ => unreachable!(),
        }
    }
    let Answer::Conditional { branches } = &mut sol.answer else {
        unreachable!()
    };
    let root = branches
        .iter_mut()
        .find_map(|b| match b.answer.as_mut() {
            Answer::RootSet { roots, .. } => roots.iter_mut().find(|r| r.multiplicity == 2),
            _ => None,
        })
        .expect("negative double root");
    root.multiplicity = 1;
    assert!(!verify(&sol).passed());
}

#[test]
fn repeated_bounds_are_intersected_in_either_order() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    for rows in [
        "{>({x},{0})},{>=({x},{0})}",
        "{>=({x},{0})},{>({x},{0})}",
        "{>({x},{0})},{>=({x},{-2})}",
    ] {
        let p = expr(&format!("{{system({{=({{x^2}},{{a}})}},{rows})}}"));
        let (sol, report) = solve_with_report(&p, &opts).expect("guarded roots");
        assert_eq!(sol.problem, p);
        assert!(report.passed());
        assert!(matches!(
            selected(&sol, &Expr::int(0)),
            Answer::NoSolution { .. }
        ));
        assert!(matches!(selected(&sol,&Expr::int(1)),Answer::RootSet{roots,..} if roots.len()==1));
    }
}
