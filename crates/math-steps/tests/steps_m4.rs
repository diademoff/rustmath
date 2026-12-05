//! M4 didactic rendering coverage: rich RU + EN final answers.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{AnalysisMode, Answer, Expr, MethodId, Opts, RelOp, SymbolId};
use math_core::{parse_protocol, solve, to_expr, verify};
use math_steps::{Locale, render_solution};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &Expr, opts: &Opts) -> math_core::Solution {
    let solution = solve(input, opts).unwrap();
    assert!(verify(&solution).passed(), "verify failed for {input}");
    solution
}

fn rendered(input: &Expr, opts: &Opts, locale: Locale) -> math_steps::DidacticSolution {
    render_solution(&solved(input, opts), locale).unwrap()
}

fn polar_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar)
}

fn conic_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}

fn func_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}

fn int(value: i64) -> Expr {
    Expr::int(value)
}

#[test]
fn complex_rectangular_en_and_ru() {
    let problem = expr("{(1+imag({}))}");
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered(&problem, &polar_opts(), locale);
        assert_eq!(card.method_id, MethodId::ComplexPolar);
        assert!(!card.answer.is_empty());
        assert!(!card.answer.contains("Unsupported"), "{:?}", card.answer);
    }
    let en = rendered(&problem, &polar_opts(), Locale::En).answer;
    let ru = rendered(&problem, &polar_opts(), Locale::Ru).answer;
    assert_ne!(en, ru, "EN and RU answers must differ");
    assert!(en.contains("modulus"), "{en}");
    assert!(ru.contains("модуль"), "{ru}");
}

#[test]
fn complex_polar_form_labels() {
    let problem = expr("{(1+imag({}))}");
    let en = rendered(&problem, &polar_opts(), Locale::En).answer;
    let ru = rendered(&problem, &polar_opts(), Locale::Ru).answer;
    assert!(en.contains("polar"), "{en}");
    assert!(en.contains("exponential"), "{en}");
    assert!(ru.contains("полярная"), "{ru}");
    assert!(ru.contains("показательная"), "{ru}");
}

#[test]
fn series_convergence_en_and_ru() {
    let problem = expr("{sigma_def({n},{1},{inf},{frac({1},{n^2})})}");
    let en = rendered(&problem, &Opts::new(), Locale::En).answer;
    let ru = rendered(&problem, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("converges absolutely"), "{en}");
    assert!(ru.contains("сходится абсолютно"), "{ru}");
    assert_ne!(en, ru);
    for text in [&en, &ru] {
        assert!(!text.to_lowercase().contains("proved"), "{text}");
        assert!(!text.contains("доказано"), "{text}");
    }
}

#[test]
fn series_conditional_and_divergent_verdicts() {
    let n = Expr::sym("n");
    let cond = Expr::sum(
        Expr::mul(vec![
            Expr::pow(int(-1), n.clone()),
            Expr::pow(n.clone(), int(-1)),
        ]),
        SymbolId::new("n"),
        int(1),
        Expr::infinity(),
    );
    let en = rendered(&cond, &Opts::new(), Locale::En).answer;
    let ru = rendered(&cond, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("converges conditionally"), "{en}");
    assert!(ru.contains("сходится условно"), "{ru}");
    let div = expr("{sigma_def({n},{1},{inf},{n^2})}");
    let en = rendered(&div, &Opts::new(), Locale::En).answer;
    let ru = rendered(&div, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("diverges"), "{en}");
    assert!(ru.contains("расходится"), "{ru}");
}

#[test]
fn series_radius_interval_and_sum() {
    let problem = expr("{sigma_def({n},{0},{inf},{x^n})}");
    let en = rendered(&problem, &Opts::new(), Locale::En).answer;
    let ru = rendered(&problem, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("radius"), "{en}");
    assert!(ru.contains("радиус"), "{ru}");
    assert!(en.contains("-1"), "{en}");
}

#[test]
fn eigen_result_en_and_ru() {
    let problem = Expr::matrix(vec![vec![int(2), int(0)], vec![int(0), int(3)]]);
    let opts = Opts::new().with_method(MethodId::MatrixEigen);
    let en = rendered(&problem, &opts, Locale::En).answer;
    let ru = rendered(&problem, &opts, Locale::Ru).answer;
    assert!(en.contains("eigenvalue"), "{en}");
    assert!(ru.contains("собственное значение"), "{ru}");
    assert!(en.contains("multiplicity"), "{en}");
    assert!(ru.contains("кратность"), "{ru}");
    assert_ne!(en, ru);
}

#[test]
fn conic_properties_en_and_ru() {
    let problem = expr("{x^2+y^2-1=0}");
    let en = rendered(&problem, &conic_opts(), Locale::En).answer;
    let ru = rendered(&problem, &conic_opts(), Locale::Ru).answer;
    assert!(en.contains("circle"), "{en}");
    assert!(ru.contains("окружность"), "{ru}");
    assert!(en.contains("center"), "{en}");
    assert!(ru.contains("центр"), "{ru}");
    assert_ne!(en, ru);
}

#[test]
fn conic_hyperbola_asymptotes() {
    let problem = expr("{x^2-y^2-1=0}");
    let en = rendered(&problem, &conic_opts(), Locale::En).answer;
    let ru = rendered(&problem, &conic_opts(), Locale::Ru).answer;
    assert!(en.contains("asymptote"), "{en}");
    assert!(ru.contains("асимптот"), "{ru}");
}

#[test]
fn function_analysis_en_and_ru() {
    let problem = expr("{x^2-2*x+1}");
    let en = rendered(&problem, &func_opts(), Locale::En).answer;
    let ru = rendered(&problem, &func_opts(), Locale::Ru).answer;
    assert!(en.contains("critical points"), "{en}");
    assert!(ru.contains("критические точки"), "{ru}");
    assert!(en.contains("local minimum"), "{en}");
    assert!(ru.contains("локальный минимум"), "{ru}");
    assert_ne!(en, ru);
}

#[test]
fn ode_explicit_labels_completeness_and_singular() {
    let problem = expr("{derivation_diff({x},{y})=y}");
    let en = rendered(&problem, &Opts::new(), Locale::En).answer;
    let ru = rendered(&problem, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("explicit solution"), "{en}");
    assert!(ru.contains("явное решение"), "{ru}");
    assert!(en.contains("sound only"), "{en}");
    assert!(ru.contains("частичное"), "{ru}");
    assert!(en.contains("singular solutions"), "{en}");
    assert!(ru.contains("особые решения"), "{ru}");
}

#[test]
fn ode_implicit_and_excluded_values() {
    let lhs = Expr::deriv(Expr::sym("y"), Some(SymbolId::new("x")), 1);
    let div = |n: Expr, d: Expr| Expr::mul(vec![n, Expr::pow(d, int(-1))]);
    let rhs = Expr::add(vec![
        div(Expr::sym("y"), Expr::sym("x")),
        div(Expr::sym("x"), Expr::sym("y")),
    ]);
    let problem = Expr::rel(RelOp::Eq, lhs, rhs);
    let en = rendered(&problem, &Opts::new(), Locale::En).answer;
    let ru = rendered(&problem, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("implicit solution"), "{en}");
    assert!(ru.contains("неявное решение"), "{ru}");
    assert!(en.contains("excluded values"), "{en}");
    assert!(ru.contains("исключённые значения"), "{ru}");
}

#[test]
fn ode_particular_and_complete() {
    let x = Expr::sym("x");
    let y = Expr::sym("y");
    let sid = SymbolId::new("x");
    let dx = Expr::deriv(y.clone(), Some(sid), 1);
    let equation = Expr::rel(RelOp::Eq, Expr::add(vec![dx, y.clone()]), x.clone());
    let condition = Expr::rel(
        RelOp::Eq,
        Expr::func_call(SymbolId::new("y"), 0, vec![int(1)]),
        int(0),
    );
    let problem = Expr::system(vec![equation, condition]);
    let en = rendered(&problem, &Opts::new(), Locale::En).answer;
    let ru = rendered(&problem, &Opts::new(), Locale::Ru).answer;
    assert!(en.contains("particular solution"), "{en}");
    assert!(ru.contains("частное решение"), "{ru}");
    assert!(en.contains("complete"), "{en}");
    assert!(ru.contains("полное"), "{ru}");
}

#[test]
fn numeric_confidence_never_says_proved() {
    let problem = expr("{lim({inf},{(1+frac({1},{x}))^x})}");
    void_check(&problem);
}

fn void_check(problem: &Expr) {
    let solution = solved(problem, &Opts::new());
    assert_eq!(
        solution.confidence,
        math_core::Confidence::Numeric,
        "fixture must stay numeric"
    );
    for locale in [Locale::En, Locale::Ru] {
        let card = render_solution(&solution, locale).unwrap();
        assert!(!card.confidence_label.to_lowercase().contains("proved"));
        assert!(!card.confidence_label.to_lowercase().contains("доказано"));
        for step in &card.steps {
            assert!(!step.confidence_label.to_lowercase().contains("proved"));
            assert!(!step.confidence_label.to_lowercase().contains("доказано"));
        }
    }
}

#[test]
fn combinatorics_answer_renders() {
    let problem = expr("{factorial({5})}");
    let en = rendered(&problem, &Opts::new(), Locale::En);
    let ru = rendered(&problem, &Opts::new(), Locale::Ru);
    assert_eq!(en.answer, "120");
    assert_eq!(ru.answer, "120");
    assert_ne!(en.method_label, ru.method_label);
    assert!(matches!(
        solved(&problem, &Opts::new()).answer,
        Answer::Expr(_)
    ));
}
