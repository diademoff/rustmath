//! Protocol keyword table, constants and small text predicates.

use crate::ast::CoreNodeType as T;

/// Resolves a protocol keyword to its node kind.
#[must_use]
#[allow(clippy::too_many_lines)]
pub(crate) fn keyword_type(name: &str) -> Option<T> {
    Some(match name {
        // Arithmetic and signs.
        "add" => T::Add,
        "add_sub" => T::AddSubtract,
        "add_sub_sign" => T::AddSubtractSign,
        "sub" => T::Subtract,
        "mul" => T::Multiply,
        "muli" => T::MultiplyImplicit,
        "div" => T::Divide,
        "neg" => T::Negative,
        "pos" => T::Positive,
        "pow" => T::Power,
        "factorial" => T::Factorial,
        "percent" => T::Percentage,
        "periodic" => T::Periodic,
        "frac" => T::Fraction,
        "mfrac" => T::FractionMixed,
        "root" => T::Root,
        "root2" => T::Root2,
        "rooti" => T::Root2,
        "radicand" => T::Root,
        // Comparison.
        "eq" => T::Equals,
        "neq" => T::NotEquals,
        "lt" => T::LessThan,
        "lte" => T::LessThanEqual,
        "gt" => T::GreaterThan,
        "gte" => T::GreaterThanEqual,
        "approx" => T::Approximate,
        "approx_sign" => T::ApproximateSign,
        // Functions.
        "abs" => T::Abs,
        "sin" => T::Sin,
        "cos" => T::Cos,
        "tan" => T::Tan,
        "cot" => T::Cot,
        "sec" => T::Sec,
        "csc" => T::Csc,
        "asin" => T::Asin,
        "acos" => T::Acos,
        "atan" => T::Atan,
        "acot" => T::Acot,
        "asec" => T::Asec,
        "acsc" => T::Acsc,
        "sinh" => T::Sinh,
        "cosh" => T::Cosh,
        "tanh" => T::Tanh,
        "coth" => T::Coth,
        "sech" => T::Sech,
        "csch" => T::Csch,
        "asinh" => T::Asinh,
        "acosh" => T::Acosh,
        "atanh" => T::Atanh,
        "acoth" => T::Acoth,
        "asech" => T::Asech,
        "acsch" => T::Acsch,
        "log" => T::Log,
        "log10" => T::Log10,
        "ln" => T::Ln,
        "exp" => T::Exp,
        "floor" => T::Floor,
        "ceil" => T::Floor,
        "gcd" => T::Sequence,
        "lcm" => T::Sequence,
        "mod" => T::Sequence,
        "prime_factor" => T::Function,
        "factor" => T::Function,
        "polydiv" => T::Function,
        "grad" => T::Function,
        "taylor" => T::Function,
        "maclaurin" => T::Function,
        "laplace" => T::Function,
        "ilaplace" => T::Function,
        "lu" => T::Function,
        "qr" => T::Function,
        "gram_schmidt" => T::Function,
        "nullspace" => T::Function,
        "colspace" => T::Function,
        // Angle units and complex wrappers.
        "deg" => T::Degree,
        "deg_min" => T::DegreeMinute,
        "deg_min_sec" => T::DegreeMinuteSecond,
        "radian" => T::Radian,
        "real" => T::Real,
        "imag" => T::Imaginary,
        "conj" => T::Conjugate,
        // Calculus.
        "lim" => T::Limit,
        "lim_left" => T::LimitLeft,
        "lim_right" => T::LimitRight,
        "lim_both" => T::Limit,
        "integral" => T::Integral,
        "integral_def" => T::IntegralDefinite,
        "integralrightdash" => T::IntegralRightDash,
        "definiteintegral" => T::IntegralDefinite,
        "derivation" => T::Derivation,
        "derivation_prime" => T::Derivation1,
        "derivation2_prime" => T::Derivation2Prime,
        "derivation_diff" => T::Derivation1Diff,
        "nderivation_diff" => T::DerivationDiff,
        "nderivation" => T::Derivation,
        "sigma_def" => T::SigmaDefinite,
        "definitesigma" => T::SigmaDefinite,
        "differential" => T::Differential,
        // Combinatorics.
        "choose" => T::Choose,
        "choose_lsub_rsub" => T::ChooseLeftSubscriptRightSubscript,
        "permutation" => T::PartialPermutationLeftSubscriptRightSubscript,
        "partial_permutation_lsub_rsub" => T::PartialPermutationLeftSubscriptRightSubscript,
        "variation" => T::Variation,
        // Intervals: `o` is open, `c` is closed, left-to-right order.
        "ooint" => T::OpenOpenInterval,
        "ocint" => T::OpenClosedInterval,
        "coint" => T::ClosedOpenInterval,
        "ccint" => T::ClosedClosedInterval,
        // Column arithmetic.
        "vert_add" => T::VerticalAdd,
        "vert_sub" => T::VerticalSubtract,
        "vert_mul" => T::VerticalMultiply,
        "horiz_mul" => T::HorizontalMultiply,
        "vert_div" => T::VerticalDivide,
        "us_longdiv" => T::UsLongdiv,
        "ru_longdiv" => T::RuLongdiv,
        // Structures.
        "system" => T::System,
        "mat" => T::Matrix,
        "mat_s" => T::MatrixSplitLast,
        "mat_row" => T::MatrixRow,
        "det" => T::Determinant,
        "det2" => T::Determinant2,
        "det3" => T::Determinant3,
        "det3s" => T::Determinant3Sarrus,
        "det4" => T::Determinant4,
        "det5" => T::Determinant5,
        "set" => T::Set,
        "list" => T::List,
        "vert_list" => T::VerticalList,
        "sequence" => T::Sequence,
        "union" => T::Union,
        // `intsec` is the wire spelling; `intersection` is a readable alias.
        "intsec" => T::Intersection,
        "intersection" => T::Intersection,
        // Set relations.
        "elem_of" => T::ElementOf,
        "elem_not_of" => T::ElementNotOf,
        "setminus" => T::Difference,
        "subseteq" => T::SubsetOrEquals,
        "subset" => T::ProperSubset,
        "nsubset" => T::NotProperSubset,
        "supseteq" => T::SupersetOrEquals,
        "supset" => T::ProperSuperset,
        "nsupset" => T::NotProperSuperset,
        "function" => T::Function,
        "pw_def" => T::PiecewiseDefinition,
        "order" => T::Order,
        "mean" => T::Mean,
        "eval_expr" => T::EvaluateExpression,
        "evaluate_expr" => T::EvaluateExpression,
        "cond_expr" => T::ConditionalExpression,
        // Geometry.
        "segment" => T::LineSegment,
        "length" => T::LineSegmentLength,
        "diff" => T::Derivation,
        "sign" => T::Sign,
        "prime" => T::Prime,
        "no_reduce" => T::Approximate,
        _ => return None,
    })
}

/// Resolves an infix operator symbol to its node kind.
#[must_use]
pub(crate) fn symbol_type(op: &str) -> Option<T> {
    Some(match op {
        "+" => T::Add,
        "-" => T::Subtract,
        "*" => T::Multiply,
        "/" => T::Divide,
        "=" => T::Equals,
        "<" => T::LessThan,
        "<=" => T::LessThanEqual,
        ">" => T::GreaterThan,
        ">=" => T::GreaterThanEqual,
        "!=" => T::NotEquals,
        "^" => T::Power,
        _ => return None,
    })
}

/// Resolves a function name, falling back to the operator table.
#[must_use]
pub(crate) fn resolve_keyword(name: &str) -> Option<T> {
    keyword_type(name).or_else(|| symbol_type(name))
}

/// Returns true when the symbol is one of the relation operators.
#[must_use]
pub(crate) fn is_relational(op: &str) -> bool {
    matches!(op, "=" | "<" | "<=" | ">" | ">=" | "!=")
}

/// Returns true when the token is a standalone operator symbol.
#[must_use]
pub(crate) fn is_symbol(text: &str) -> bool {
    symbol_type(text).is_some()
}

/// Maps a protocol constant name to the canonical constant text.
#[must_use]
pub(crate) fn constant_value(name: &str) -> Option<&'static str> {
    Some(match name {
        "π" | "pi" | "\\pi" => "π",
        "∞" | "inf" | "infty" | "\\infty" => "∞",
        "\\i" => "i",
        "\\e" => "e",
        _ => return None,
    })
}

/// Matches the protocol number grammar, allowing a leading-dot decimal.
#[must_use]
pub(crate) fn is_number(text: &str) -> bool {
    let bytes = text.strip_prefix('-').unwrap_or(text).as_bytes();
    let mut dot = None;
    let mut idx = 0;
    while idx < bytes.len() {
        let byte = bytes[idx];
        if byte == b'.' {
            if dot.is_some() {
                return false;
            }
            dot = Some(idx);
        } else if !byte.is_ascii_digit() {
            return false;
        }
        idx += 1;
    }
    match dot {
        None => !bytes.is_empty(),
        Some(pos) => pos + 1 < bytes.len(),
    }
}

/// Matches `^[A-Za-zΑ-Ωα-ω][A-Za-z0-9Α-Ωα-ω]*$`.
#[must_use]
pub(crate) fn is_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) if is_ident_start(first) => chars.all(is_ident_continue),
        _ => false,
    }
}

fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic()
        || ('\u{0391}'..='\u{03A9}').contains(&ch)
        || ('\u{03B1}'..='\u{03C9}').contains(&ch)
}

fn is_ident_continue(ch: char) -> bool {
    ch == '_' || is_ident_start(ch) || ch.is_ascii_digit()
}

/// Matches `^\\[a-zA-Z]+$` (LaTeX-style Greek names).
#[must_use]
pub(crate) fn is_greek_command(text: &str) -> bool {
    match text.strip_prefix('\\') {
        Some(rest) => !rest.is_empty() && rest.bytes().all(|byte| byte.is_ascii_alphabetic()),
        None => false,
    }
}

/// Splits a leading numeric literal from an adjacent name or backslash command.
///
/// `"2x"` becomes `("2", "x")`, `"2\\pi"` becomes `("2", "\\pi")`.
#[must_use]
pub(crate) fn split_number_prefix(chunk: &str) -> Option<(&str, &str)> {
    let index = number_prefix_len(chunk.as_bytes())?;
    let rest = &chunk[index..];
    let first = rest.chars().next()?;
    if is_ident_start(first) || first == '\\' {
        Some((&chunk[..index], rest))
    } else {
        None
    }
}

fn number_prefix_len(bytes: &[u8]) -> Option<usize> {
    if bytes.first() == Some(&b'.') {
        let len = 1 + digit_run(bytes, 1);
        return (len > 1).then_some(len);
    }
    let head = digit_run(bytes, 0);
    if head == 0 {
        return None;
    }
    if bytes.get(head) == Some(&b'.') {
        let frac = digit_run(bytes, head + 1);
        if frac > 0 {
            return Some(head + 1 + frac);
        }
    }
    Some(head)
}

fn digit_run(bytes: &[u8], mut index: usize) -> usize {
    let start = index;
    while bytes.get(index).is_some_and(u8::is_ascii_digit) {
        index += 1;
    }
    index - start
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#[rustfmt::skip]
mod tests {
    use super::*;

    #[test] fn arithmetic_keywords() { assert_eq!(keyword_type("add"), Some(T::Add)); assert_eq!(keyword_type("frac"), Some(T::Fraction)); assert_eq!(keyword_type("root2"), Some(T::Root2)); assert_eq!(keyword_type("rooti"), Some(T::Root2)); assert_eq!(keyword_type("mfrac"), Some(T::FractionMixed)); }
    #[test] fn trig_keywords() { assert_eq!(keyword_type("sin"), Some(T::Sin)); assert_eq!(keyword_type("acsch"), Some(T::Acsch)); assert_eq!(keyword_type("log10"), Some(T::Log10)); assert_eq!(keyword_type("ln"), Some(T::Ln)); assert_eq!(keyword_type("exp"), Some(T::Exp)); }
    #[test] fn calculus_keywords() { assert_eq!(keyword_type("lim_left"), Some(T::LimitLeft)); assert_eq!(keyword_type("lim_both"), Some(T::Limit)); assert_eq!(keyword_type("integral_def"), Some(T::IntegralDefinite)); assert_eq!(keyword_type("derivation_diff"), Some(T::Derivation1Diff)); assert_eq!(keyword_type("sigma_def"), Some(T::SigmaDefinite)); }
    #[test] fn combinatorics_and_intervals() { assert_eq!(keyword_type("choose_lsub_rsub"), Some(T::ChooseLeftSubscriptRightSubscript)); assert_eq!(keyword_type("ooint"), Some(T::OpenOpenInterval)); assert_eq!(keyword_type("ccint"), Some(T::ClosedClosedInterval)); assert_eq!(keyword_type("permutation"), Some(T::PartialPermutationLeftSubscriptRightSubscript)); }
    #[test] fn structure_keywords() { assert_eq!(keyword_type("system"), Some(T::System)); assert_eq!(keyword_type("mat"), Some(T::Matrix)); assert_eq!(keyword_type("det3s"), Some(T::Determinant3Sarrus)); assert_eq!(keyword_type("intsec"), Some(T::Intersection)); assert_eq!(keyword_type("intersection"), Some(T::Intersection)); assert_eq!(keyword_type("vert_list"), Some(T::VerticalList)); }
    #[test] fn typo_parity_keywords() { assert_eq!(keyword_type("ceil"), Some(T::Floor)); assert_eq!(keyword_type("gcd"), Some(T::Sequence)); assert_eq!(keyword_type("no_reduce"), Some(T::Approximate)); }
    #[test] fn unknown_keyword() { assert_eq!(keyword_type("nope"), None); assert_eq!(resolve_keyword("nope"), None); assert_eq!(resolve_keyword("+"), Some(T::Add)); }
    #[test] fn symbol_table() { assert_eq!(symbol_type("<="), Some(T::LessThanEqual)); assert_eq!(symbol_type(">="), Some(T::GreaterThanEqual)); assert_eq!(symbol_type("!="), Some(T::NotEquals)); assert_eq!(symbol_type("^"), Some(T::Power)); assert_eq!(symbol_type("%"), None); assert!(is_symbol("-")); assert!(!is_symbol("sin")); }
    #[test] fn relational_set() { for op in ["=", "<", "<=", ">", ">=", "!="] { assert!(is_relational(op)); } assert!(!is_relational("+")); assert!(!is_relational("^")); }
    #[test] fn constant_names() { assert_eq!(constant_value("π"), Some("π")); assert_eq!(constant_value("pi"), Some("π")); assert_eq!(constant_value("\\pi"), Some("π")); assert_eq!(constant_value("infty"), Some("∞")); assert_eq!(constant_value("\\infty"), Some("∞")); assert_eq!(constant_value("\\i"), Some("i")); assert_eq!(constant_value("\\e"), Some("e")); assert_eq!(constant_value("e"), None); }
    #[test] fn number_detection() { for text in ["0", "42", "2.5", "0.5", ".5", "-7", "-0.25"] { assert!(is_number(text), "{text}"); } for text in ["", "x", "1.2.3", "1.", ".", "--1", "2x"] { assert!(!is_number(text), "{text}"); } }
    #[test] fn identifier_detection() { for text in ["x", "xy", "a_1", "alpha", "α", "πx"] { assert!(is_identifier(text), "{text}"); } for text in ["", "_x", "1x", "\\pi", "x-y"] { assert!(!is_identifier(text), "{text}"); } }
    #[test] fn greek_command_detection() { assert!(is_greek_command("\\alpha")); assert!(is_greek_command("\\pi")); assert!(!is_greek_command("\\")); assert!(!is_greek_command("alpha")); assert!(!is_greek_command("\\a1")); }
    #[test] fn number_prefix_splits() { assert_eq!(split_number_prefix("2x"), Some(("2", "x"))); assert_eq!(split_number_prefix("2xy"), Some(("2", "xy"))); assert_eq!(split_number_prefix("2\\pi"), Some(("2", "\\pi"))); assert_eq!(split_number_prefix("0.5x"), Some(("0.5", "x"))); assert_eq!(split_number_prefix(".5x"), Some((".5", "x"))); assert_eq!(split_number_prefix("2π"), Some(("2", "π"))); }
    #[test] fn number_prefix_rejections() { assert_eq!(split_number_prefix("2"), None); assert_eq!(split_number_prefix("1.2.3"), None); assert_eq!(split_number_prefix("x2"), None); assert_eq!(split_number_prefix(".x"), None); }
}
