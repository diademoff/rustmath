//! Exact trigonometric, inverse-trigonometric, hyperbolic and `sign` forms (`M3-02`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::Expr;
use math_core::canon::canon;
use math_core::{parse_protocol, to_expr};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn wrapped(input: &str) -> String {
    if input.starts_with('{') {
        input.to_string()
    } else {
        format!("{{{input}}}")
    }
}

fn value(input: &str) -> Expr {
    canon(&expr(&wrapped(input))).unwrap()
}

fn call(name: &str, arg: &str) -> String {
    format!("{{{name}({{{arg}}})}}")
}

fn check(input: &str, expected: &str) {
    let output = value(input);
    assert_eq!(output, value(expected), "input: {input}");
    assert_eq!(canon(&output).unwrap(), output, "not idempotent: {input}");
}

fn table(name: &str, expected: &str) {
    for (angle, expected) in ANGLES.iter().zip(expected.split('|')) {
        check(&call(name, angle), expected);
    }
}

macro_rules! case {
    ($name:ident, $input:expr, $expected:expr) => {
        #[test]
        fn $name() {
            check($input, $expected);
        }
    };
}

macro_rules! table_case {
    ($name:ident, $function:expr, $values:expr) => {
        #[test]
        fn $name() {
            table($function, $values);
        }
    };
}

const ANGLES: [&str; 16] = [
    "0", "pi/6", "pi/4", "pi/3", "pi/2", "2*pi/3", "3*pi/4", "5*pi/6", "pi", "7*pi/6", "5*pi/4",
    "4*pi/3", "3*pi/2", "5*pi/3", "7*pi/4", "11*pi/6",
];

table_case!(
    sin_all_sixteen_special_angles,
    "sin",
    "0|1/2|root({2},{2})/2|root({2},{3})/2|1|root({2},{3})/2|root({2},{2})/2|1/2|0|-1/2|-root({2},{2})/2|-root({2},{3})/2|-1|-root({2},{3})/2|-root({2},{2})/2|-1/2"
);

table_case!(
    cos_all_sixteen_special_angles,
    "cos",
    "1|root({2},{3})/2|root({2},{2})/2|1/2|0|-1/2|-root({2},{2})/2|-root({2},{3})/2|-1|-root({2},{3})/2|-root({2},{2})/2|-1/2|0|1/2|root({2},{2})/2|root({2},{3})/2"
);

table_case!(
    tan_all_sixteen_special_angles,
    "tan",
    "0|root({2},{3})/3|1|root({2},{3})|tan({pi/2})|-root({2},{3})|-1|-root({2},{3})/3|0|root({2},{3})/3|1|root({2},{3})|tan({3*pi/2})|-root({2},{3})|-1|-root({2},{3})/3"
);

table_case!(
    cot_all_sixteen_special_angles,
    "cot",
    "cot({0})|root({2},{3})|1|root({2},{3})/3|0|-root({2},{3})/3|-1|-root({2},{3})|cot({pi})|root({2},{3})|1|root({2},{3})/3|0|-root({2},{3})/3|-1|-root({2},{3})"
);

table_case!(
    sec_all_sixteen_special_angles,
    "sec",
    "1|2*root({2},{3})/3|root({2},{2})|2|sec({pi/2})|-2|-root({2},{2})|-2*root({2},{3})/3|-1|-2*root({2},{3})/3|-root({2},{2})|-2|sec({3*pi/2})|2|root({2},{2})|2*root({2},{3})/3"
);

table_case!(
    csc_all_sixteen_special_angles,
    "csc",
    "csc({0})|2|root({2},{2})|2*root({2},{3})/3|1|2*root({2},{3})/3|root({2},{2})|2|csc({pi})|-2|-root({2},{2})|-2*root({2},{3})/3|-1|-2*root({2},{3})/3|-root({2},{2})|-2"
);

case!(degree_sin_thirty, "{sin({deg({30})})}", "1/2");
case!(degree_cos_sixty, "{cos({deg({60})})}", "1/2");
case!(degree_tan_forty_five, "{tan({deg({45})})}", "1");
case!(degree_negative_thirty, "{sin({deg({-30})})}", "-1/2");
case!(degree_sin_one_eighty, "{sin({deg({180})})}", "0");
case!(degree_cos_two_seventy, "{cos({deg({270})})}", "0");
case!(degree_sin_three_thirty, "{sin({deg({330})})}", "-1/2");

case!(angle_modulo_two_pi, "{sin({13*pi/6})}", "1/2");
case!(tan_period_two_pi, "{tan({2*pi})}", "0");
case!(cos_negative_angle, "{cos({-pi/3})}", "1/2");

case!(parity_sin, "{sin({-x})}", "{-sin({x})}");
case!(parity_cos, "{cos({-x})}", "{cos({x})}");
case!(parity_tan, "{tan({-2*x})}", "{-tan({2*x})}");
case!(parity_cot, "{cot({-x})}", "{-cot({x})}");
case!(parity_sec, "{sec({-x})}", "{sec({x})}");
case!(parity_csc, "{csc({-x})}", "{-csc({x})}");
case!(parity_sinh, "{sinh({-x})}", "{-sinh({x})}");
case!(parity_cosh, "{cosh({-x})}", "{cosh({x})}");
case!(parity_tanh, "{tanh({-x})}", "{-tanh({x})}");
case!(parity_coth, "{coth({-x})}", "{-coth({x})}");
case!(parity_sech, "{sech({-x})}", "{sech({x})}");
case!(parity_csch, "{csch({-x})}", "{-csch({x})}");
case!(parity_asinh, "{asinh({-x})}", "{-asinh({x})}");
case!(parity_atanh, "{atanh({-x})}", "{-atanh({x})}");
case!(parity_sign, "{sign({-x})}", "{-sign({x})}");
case!(parity_asin, "{asin({-x})}", "{-asin({x})}");
case!(parity_atan, "{atan({-x})}", "{-atan({x})}");

case!(asin_zero, "{asin({0})}", "0");
case!(asin_half, "{asin({1/2})}", "pi/6");
case!(asin_sqrt_two, "{asin({root({2},{2})/2})}", "pi/4");
case!(asin_sqrt_three, "{asin({root({2},{3})/2})}", "pi/3");
case!(asin_one, "{asin({1})}", "pi/2");
case!(asin_negative_half, "{asin({-1/2})}", "-pi/6");
case!(
    asin_negative_sqrt_two,
    "{asin({-root({2},{2})/2})}",
    "-pi/4"
);
case!(asin_negative_one, "{asin({-1})}", "-pi/2");

case!(acos_one, "{acos({1})}", "0");
case!(acos_sqrt_three, "{acos({root({2},{3})/2})}", "pi/6");
case!(acos_sqrt_two, "{acos({root({2},{2})/2})}", "pi/4");
case!(acos_half, "{acos({1/2})}", "pi/3");
case!(acos_zero, "{acos({0})}", "pi/2");
case!(acos_negative_half, "{acos({-1/2})}", "2*pi/3");
case!(
    acos_negative_sqrt_two,
    "{acos({-root({2},{2})/2})}",
    "3*pi/4"
);
case!(
    acos_negative_sqrt_three,
    "{acos({-root({2},{3})/2})}",
    "5*pi/6"
);
case!(acos_negative_one, "{acos({-1})}", "pi");

case!(atan_zero, "{atan({0})}", "0");
case!(atan_one, "{atan({1})}", "pi/4");
case!(atan_sqrt_three, "{atan({root({2},{3})})}", "pi/3");
case!(
    atan_sqrt_three_over_three,
    "{atan({root({2},{3})/3})}",
    "pi/6"
);
case!(atan_negative_one, "{atan({-1})}", "-pi/4");
case!(
    atan_negative_sqrt_three,
    "{atan({-root({2},{3})})}",
    "-pi/3"
);
case!(
    atan_negative_sqrt_three_over_three,
    "{atan({-root({2},{3})/3})}",
    "-pi/6"
);

case!(acot_zero, "{acot({0})}", "pi/2");
case!(acot_one, "{acot({1})}", "pi/4");
case!(asec_one, "{asec({1})}", "0");
case!(acsc_one, "{acsc({1})}", "pi/2");

case!(sinh_zero, "{sinh({0})}", "0");
case!(cosh_zero, "{cosh({0})}", "1");
case!(tanh_zero, "{tanh({0})}", "0");
case!(sech_zero, "{sech({0})}", "1");
case!(asinh_zero, "{asinh({0})}", "0");
case!(acosh_one, "{acosh({1})}", "0");
case!(atanh_zero, "{atanh({0})}", "0");
case!(sinh_nonzero_stays, "{sinh({1})}", "{sinh({1})}");
case!(cosh_nonzero_stays, "{cosh({2})}", "{cosh({2})}");
case!(coth_pole_stays, "{coth({0})}", "{coth({0})}");
case!(csch_pole_stays, "{csch({0})}", "{csch({0})}");

case!(sign_positive_integer, "{sign({7})}", "1");
case!(sign_negative_integer, "{sign({-7})}", "-1");
case!(sign_zero, "{sign({0})}", "0");
case!(sign_positive_rational, "{sign({3/4})}", "1");
case!(sign_negative_rational, "{sign({-1/5})}", "-1");
case!(sign_pi, "{sign({pi})}", "1");
case!(sign_e, "{sign({\\e})}", "1");
case!(sign_sqrt_two, "{sign({root({2},{2})})}", "1");
case!(sign_negative_sqrt_two, "{sign({-root({2},{2})})}", "-1");
case!(sign_one_minus_sqrt_two, "{sign({1-root({2},{2})})}", "-1");
case!(sign_negative_pi, "{sign({-pi})}", "-1");

case!(
    no_fold_asin_of_sin,
    "{asin({sin({x})})}",
    "{asin({sin({x})})}"
);
case!(
    no_fold_sqrt_of_sin_squared,
    "{root({2},{sin({x})^2})}",
    "{root({2},{sin({x})^2})}"
);
case!(
    no_fold_tan_times_cot,
    "{tan({x})*cot({x})}",
    "{tan({x})*cot({x})}"
);
case!(unknown_angle_stays, "{sin({pi/12})}", "{sin({pi/12})}");
case!(symbolic_argument_stays, "{sin({x})}", "{sin({x})}");
case!(symbolic_square_stays, "{sin({x})^2}", "{sin({x})^2}");

#[test]
fn idempotence_holds_across_a_mixed_corpus() {
    let corpus = [
        "{sin({pi/6})}",
        "{cos({deg({270})})}",
        "{tan({-x})}",
        "{sec({pi/2})}",
        "{asin({-root({2},{2})/2})}",
        "{acos({-1})}",
        "{sign({1-root({2},{2})})}",
        "{root({2},{sin({x})^2})}",
    ];
    for input in corpus {
        let once = value(input);
        assert_eq!(canon(&once).unwrap(), once, "input: {input}");
    }
}
