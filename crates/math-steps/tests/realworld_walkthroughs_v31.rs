//! Golden RU/EN didactic walkthroughs for verified solver expansions:
//! constant root/abs/prime-log evaluation, rational factorial cancellation,
//! exact trig angle-sum/double-angle identities, shifted exp/log equations,
//! piecewise-abs & quartic-PFD integrals, multivariate rational & monomial
//! simplification, quadratic-exp & piecewise-abs inequalities, and Faulhaber sums.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    ("even_root_pi_abs", "{((3-\\pi)^8)^(frac({1},{8}))}"),
    (
        "prime_log_simplify",
        "{frac({log({80},{2})},{log({2},{40})})-frac({log({160},{2})},{log({2},{20})})}",
    ),
    (
        "factorial_ratio_cancel",
        "{frac({factorial({42})},{factorial({40})})}",
    ),
    (
        "trig_deg_angle_sum",
        "{sin({frac({7*\\pi},{180})})*cos({frac({37*\\pi},{180})})-sin({frac({83*\\pi},{180})})*sin({frac({37*\\pi},{180})})}",
    ),
    (
        "trig_double_angle_pi8",
        "{(sin({frac({\\pi},{8})}))^2-(cos({frac({\\pi},{8})}))^2}",
    ),
    ("exp_eq_shifted_quad", "{2^(x+1)+4^x-3=0}"),
    (
        "log_eq_change_base",
        "{log({x},{4})+log({x},{16})+log({x},{2})=7}",
    ),
    (
        "def_int_abs_split",
        "{integral_def({0},{2},{abs({x-1})},{x})}",
    ),
    (
        "def_int_trig_shift",
        "{integral_def({0},{frac({\\pi},{2})},{root2({2})*sin({x+frac({\\pi},{4})})},{x})}",
    ),
    (
        "int_pfd_two_quadratics",
        "{integral({frac({(3*x+3*x^2+2*x^3+2)},{(x+x^2+1)*(x^2+1)})},{x})}",
    ),
    (
        "multivar_rat_cancel",
        "{frac({2*x},{(x^2-9*y^2)})-frac({1},{x-3*y})}",
    ),
    (
        "high_deg_monomial_div",
        "{frac({(-a)^2*(-a^5)^4},{a^12})*-2*a^4}",
    ),
    ("ineq_quad_exp", "{-6*2^x+4^x+8<0}"),
    ("ineq_quad_abs", "{x^2-abs({x})-2<0}"),
    ("sum_faulhaber_cubes", "{sigma_def({n},{1},{2001},{n^3})}"),
];

#[test]
fn v31_walkthroughs_render_full_ru_and_en_snapshots() {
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
