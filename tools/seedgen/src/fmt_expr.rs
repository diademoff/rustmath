//! Clean protocol formatting helpers for polynomial and linear expressions.

/// Wraps an expression body in the keyboard-protocol outer braces `{...}`.
#[must_use]
pub fn wrap(body: &str) -> String {
    format!("{{{body}}}")
}

/// Formats `frac({num},{den})` protocol syntax.
#[must_use]
pub fn frac(num: &str, den: &str) -> String {
    format!("frac({{{num}}},{{{den}}})")
}

/// Formats a signed constant or monomial into a sum buffer.
pub fn push_term(out: &mut String, coeff: i64, var: &str, power: u32) {
    if coeff == 0 {
        return;
    }
    let neg = coeff < 0;
    let abs = coeff.unsigned_abs();
    if out.is_empty() {
        if neg {
            out.push('-');
        }
    } else if neg {
        out.push('-');
    } else {
        out.push('+');
    }
    match power {
        0 => out.push_str(&abs.to_string()),
        1 => {
            if abs == 1 {
                out.push_str(var);
            } else {
                out.push_str(&format!("{abs}*{var}"));
            }
        }
        p => {
            if abs == 1 {
                out.push_str(&format!("{var}^{p}"));
            } else {
                out.push_str(&format!("{abs}*{var}^{p}"));
            }
        }
    }
}

/// Formats `a*x + b` cleanly without redundant `+0` or `1*x`.
#[must_use]
pub fn linear(a: i64, b: i64, var: &str) -> String {
    let mut out = String::new();
    push_term(&mut out, a, var, 1);
    push_term(&mut out, b, var, 0);
    if out.is_empty() { "0".to_owned() } else { out }
}

/// Formats `a*x^2 + b*x + c` cleanly.
#[must_use]
pub fn quadratic(a: i64, b: i64, c: i64, var: &str) -> String {
    let mut out = String::new();
    push_term(&mut out, a, var, 2);
    push_term(&mut out, b, var, 1);
    push_term(&mut out, c, var, 0);
    if out.is_empty() { "0".to_owned() } else { out }
}

/// Formats a polynomial given coefficients `[c_n, ..., c_1, c_0]` (highest degree first).
#[must_use]
pub fn poly_desc(coeffs: &[i64], var: &str) -> String {
    let mut out = String::new();
    let len = coeffs.len();
    for (idx, &coeff) in coeffs.iter().enumerate() {
        let power = (len - 1 - idx) as u32;
        push_term(&mut out, coeff, var, power);
    }
    if out.is_empty() { "0".to_owned() } else { out }
}

/// Formats a 2-variable linear combination `a*x + b*y`.
#[must_use]
pub fn lin2(a: i64, b: i64) -> String {
    let mut out = String::new();
    push_term(&mut out, a, "x", 1);
    push_term(&mut out, b, "y", 1);
    if out.is_empty() { "0".to_owned() } else { out }
}

/// Formats a 3-variable linear combination `a*x + b*y + c*z`.
#[must_use]
pub fn lin3(a: i64, b: i64, c: i64) -> String {
    let mut out = String::new();
    push_term(&mut out, a, "x", 1);
    push_term(&mut out, b, "y", 1);
    push_term(&mut out, c, "z", 1);
    if out.is_empty() { "0".to_owned() } else { out }
}

/// Formats `coeff * rhs` cleanly without redundant `1*` or `-1*`.
#[must_use]
pub fn mul_coeff(coeff: i64, rhs: &str) -> String {
    match coeff {
        1 => rhs.to_owned(),
        -1 => format!("-{rhs}"),
        k => format!("{k}*{rhs}"),
    }
}

/// Formats a linear expression wrapped in parentheses if it has a sign or multiple terms.
#[must_use]
pub fn paren_linear(a: i64, b: i64, var: &str) -> String {
    let expr = linear(a, b, var);
    if b != 0 || !(0..=1).contains(&a) {
        format!("({expr})")
    } else {
        expr
    }
}
