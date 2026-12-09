//! Golden RU/EN didactic walkthroughs for external-benchmark solver expansions:
//! concrete telescoping sums, inverse-trig compositions & range reductions,
//! rational trigonometric simplification, piecewise-linear abs inequalities,
//! expanded/higher-degree/partial-fraction/u-sub integrals, and first-order ODEs.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    (
        "telescoping_rational",
        "{sigma_def({n},{1},{1000},{frac({1},{n+n^2})})}",
    ),
    (
        "telescoping_radical_conjugate",
        "{sigma_def({n},{1},{99},{frac({2},{root2({n})+root2({n+2})})})}",
    ),
    ("trig_inv_compose", "{cos({asin({frac({2},{3})})})}"),
    ("trig_inv_range", "{acos({sin({2})})}"),
    (
        "trig_rational_pythag",
        "{frac({sec({x})},{sin({x})})-frac({sin({x})},{cos({x})})}",
    ),
    ("ineq_abs_sum", "{abs({x-1})+abs({x+2})<5}"),
    ("int_expand_radical", "{integral({root2({x})*(x^2+1)},{x})}"),
    ("int_higher_parts", "{integral({x^3*cos({x})},{x})}"),
    (
        "int_partial_frac_deg4",
        "{integral({frac({1},{x*(x+1)^2*(x-1)})},{x})}",
    ),
    ("int_trig_quartic", "{integral({(sin({x}))^4},{x})}"),
    (
        "int_usub_proportional",
        "{integral({frac({(x+1)},{(x^2+2*x+2)^3})},{x})}",
    ),
    (
        "int_usub_power_def",
        "{integral_def({0},{1},{x^3*\\e^(x^2)},{x})}",
    ),
    (
        "ode_linear_exp_cancel",
        "{2*x*y-x*\\e^(-x^2)+derivation_diff({x},{y})=0}",
    ),
    (
        "ode_nonmonic_bernoulli",
        "{x*y^2+x*derivation_diff({x},{y})-y=0}",
    ),
    (
        "ode_exp_split_separable",
        "{\\e^x-\\e^(x-y)+derivation_diff({x},{y})=0}",
    ),
];

#[test]
fn v30_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            let card = render(body, locale);
            assert!(card.verified, "unverified walkthrough: {slug}");
            assert!(!card.steps.is_empty(), "empty steps: {slug}");
            let rendered = walkthrough(&card);
            assert_clean(&rendered);
            let code = if locale == Locale::En { "en" } else { "ru" };
            insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
        }
    }
}
