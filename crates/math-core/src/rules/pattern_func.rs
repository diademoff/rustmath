//! Typed function-name lookup for the rule pattern mini-language.

use crate::ast::FuncKind;

/// Resolves a pattern function name into its typed kind and arity.
pub(super) fn lookup(name: &str) -> Option<(FuncKind, usize)> {
    Some(match name {
        "sqrt" => (FuncKind::Sqrt, 1),
        "abs" => (FuncKind::Abs, 1),
        "ln" => (FuncKind::Ln, 1),
        "log10" => (FuncKind::Log10, 1),
        "log" => (FuncKind::Log, 2),
        "root" => (FuncKind::Root, 2),
        "sin" => (FuncKind::Sin, 1),
        "cos" => (FuncKind::Cos, 1),
        "tan" => (FuncKind::Tan, 1),
        "cot" => (FuncKind::Cot, 1),
        "sec" => (FuncKind::Sec, 1),
        "csc" => (FuncKind::Csc, 1),
        "asin" => (FuncKind::Asin, 1),
        "acos" => (FuncKind::Acos, 1),
        "atan" => (FuncKind::Atan, 1),
        "sinh" => (FuncKind::Sinh, 1),
        "cosh" => (FuncKind::Cosh, 1),
        "tanh" => (FuncKind::Tanh, 1),
        "sign" => (FuncKind::Sign, 1),
        "factorial" => (FuncKind::Factorial, 1),
        "choose" => (FuncKind::Choose, 2),
        "perm" => (FuncKind::Perm, 2),
        "re" => (FuncKind::Re, 1),
        "im" => (FuncKind::Im, 1),
        "conj" => (FuncKind::Conj, 1),
        "arg" => (FuncKind::Arg, 1),
        "mfrac" => (FuncKind::Mixed, 3),
        _ => return None,
    })
}
