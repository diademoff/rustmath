//! Golden RU/EN didactic walkthroughs for remaining M4 topics: complex numbers,
//! combinatorics, series, conics and function analysis.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::Opts;
use math_core::ast::{AnalysisMode, MethodId};
use math_steps::{DidacticSolution, Locale};

type Case = (&'static str, &'static str, fn() -> Opts);

fn plain() -> Opts {
    Opts::new()
}

fn polar() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar)
}

fn complex_roots() -> Opts {
    Opts::new().with_allow_complex(true)
}

fn binomial() -> Opts {
    Opts::new().with_method(MethodId::BinomialExpansion)
}

fn conic() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}

fn function() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}

/// Complex arithmetic, combinatorics, sums, series, conics and function study.
const CASES: &[Case] = &[
    ("complex_add", "{(1+2*imag({}))+(3+4*imag({}))}", plain),
    ("complex_multiply", "{(1+2*imag({}))*(3+4*imag({}))}", plain),
    (
        "complex_divide",
        "{frac({3+4*imag({})},{1-2*imag({})})}",
        plain,
    ),
    ("complex_polar", "{(1+imag({}))}", polar),
    ("complex_quadratic_roots", "{x^2+2*x=-5}", complex_roots),
    ("combinatorics_factorial", "{factorial({5})}", plain),
    ("combinatorics_choose", "{choose({5},{2})}", plain),
    ("combinatorics_permutation", "{permutation({5},{2})}", plain),
    ("binomial_expansion", "{(x+1)^3}", binomial),
    ("sum_finite_linear", "{sigma_def({i},{1},{5},{i})}", plain),
    (
        "sum_finite_squares",
        "{sigma_def({k},{1},{4},{k^2})}",
        plain,
    ),
    (
        "series_absolute_convergence",
        "{sigma_def({n},{1},{inf},{frac({1},{n^2})})}",
        plain,
    ),
    (
        "series_power_radius",
        "{sigma_def({n},{0},{inf},{x^n})}",
        plain,
    ),
    (
        "conic_ellipse",
        "{frac({x^2},{4})+frac({y^2},{9})=1}",
        conic,
    ),
    ("conic_circle", "{x^2+y^2-1=0}", conic),
    ("conic_parabola", "{y^2-2*x=0}", conic),
    ("conic_hyperbola", "{x^2-y^2-1=0}", conic),
    ("function_analysis", "{y=x^2-4}", function),
];

fn snap(slug: &str, locale: Locale, card: &DidacticSolution) {
    assert!(card.verified, "unverified snapshot: {slug}");
    let rendered = walkthrough(card);
    assert_clean(&rendered);
    let code = if locale == Locale::En { "en" } else { "ru" };
    insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
}

#[test]
fn m4_other_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body, build) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render_with(body, &build(), locale));
        }
    }
}
