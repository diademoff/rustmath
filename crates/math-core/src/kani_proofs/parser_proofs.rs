//! Kani panic-freedom and budget-guard proofs for the keyboard-protocol parser.

use crate::parser::infix::{check_depth, operator_type, precedence};
use crate::parser::keywords::{is_greek_command, is_identifier, is_number, split_number_prefix};
use crate::parser::lexer::scan_token;
use crate::parser::{IMPLICIT_MUL, MAX_PARSE_DEPTH};

#[kani::proof]
#[kani::unwind(6)]
fn split_number_prefix_ascii_panic_free_and_exact() {
    let len: usize = kani::any();
    kani::assume(len <= 4);
    let mut bytes = [b' '; 4];
    for slot in &mut bytes[..len] {
        let ch: u8 = kani::any();
        kani::assume((0x20..=0x7E).contains(&ch));
        *slot = ch;
    }
    let Ok(input) = core::str::from_utf8(&bytes[..len]) else {
        return;
    };
    if let Some((num, rest)) = split_number_prefix(input) {
        assert!(!num.is_empty());
        assert!(!rest.is_empty());
        assert_eq!(num.len() + rest.len(), input.len());
        assert!(input.is_char_boundary(num.len()));
        assert_eq!(&input[..num.len()], num);
        assert_eq!(&input[num.len()..], rest);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn split_number_prefix_utf8_boundary_safe() {
    let tag: u8 = kani::any();
    kani::assume(tag < 6);
    // Exercises 2-byte UTF-8 `'π'` (0xCF 0x80) after digits, dots, and backslashes.
    let input = match tag {
        0 => "2π",
        1 => ".5π",
        2 => "2.5π",
        3 => "2\\π",
        4 => "π2",
        _ => "2.π",
    };
    if let Some((num, rest)) = split_number_prefix(input) {
        assert!(!num.is_empty());
        assert!(!rest.is_empty());
        assert_eq!(num.len() + rest.len(), input.len());
        assert!(input.is_char_boundary(num.len()));
        assert_eq!(&input[..num.len()], num);
        assert_eq!(&input[num.len()..], rest);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn number_identifier_and_greek_classifiers_disjoint_and_panic_free() {
    let len: usize = kani::any();
    kani::assume(len <= 3);
    let mut bytes = [b' '; 3];
    for slot in &mut bytes[..len] {
        let ch: u8 = kani::any();
        kani::assume((0x20..=0x7E).contains(&ch));
        *slot = ch;
    }
    let Ok(input) = core::str::from_utf8(&bytes[..len]) else {
        return;
    };
    let num = is_number(input);
    let ident = is_identifier(input);
    let greek = is_greek_command(input);
    // Token classes are pairwise disjoint on every bounded ASCII token.
    assert!(!(num && ident));
    assert!(!(num && greek));
    assert!(!(ident && greek));
}

#[kani::proof]
#[kani::unwind(12)]
fn infix_check_depth_enforces_exact_budget() {
    let depth: usize = kani::any();
    let res = check_depth(depth);
    if depth > MAX_PARSE_DEPTH {
        assert!(matches!(res, Err(err) if err.code == "max_depth"));
    } else {
        assert!(res.is_ok());
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn infix_precedence_implies_valid_operator_type() {
    let tag: u8 = kani::any();
    kani::assume(tag < 14);
    let op = match tag {
        0 => "=",
        1 => "<",
        2 => "<=",
        3 => ">",
        4 => ">=",
        5 => "!=",
        6 => "+",
        7 => "-",
        8 => "*",
        9 => "/",
        10 => IMPLICIT_MUL,
        11 => "^",
        12 => "%",
        _ => "@",
    };
    if let Some(prec) = precedence(op) {
        assert!((1..=5).contains(&prec));
        assert!(operator_type(op).is_some());
    } else {
        assert!(tag >= 12);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn lexer_scan_token_ascii_progress_and_boundaries() {
    let len: usize = kani::any();
    kani::assume(len <= 4);
    let mut bytes = [b' '; 4];
    for slot in &mut bytes[..len] {
        let ch: u8 = kani::any();
        kani::assume((0x20..=0x7E).contains(&ch));
        *slot = ch;
    }
    let Ok(source) = core::str::from_utf8(&bytes[..len]) else {
        return;
    };
    let start: usize = kani::any();
    kani::assume(start <= source.len());
    let res = scan_token(source, start);
    assert!(res.is_ok());
    if let Ok(Some(span)) = res {
        assert!(span.start >= start);
        assert!(span.start < span.end);
        assert!(span.end <= source.len());
        assert!(source.is_char_boundary(span.start));
        assert!(source.is_char_boundary(span.end));
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn lexer_scan_token_utf8_and_two_char_operators_valid() {
    let tag: u8 = kani::any();
    kani::assume(tag < 8);
    let source = match tag {
        0 => "",
        1 => "  ",
        2 => "<=",
        3 => ">=",
        4 => "!=",
        5 => "2π",
        6 => "π+x",
        _ => "{2x}",
    };
    let res = scan_token(source, 0);
    assert!(res.is_ok());
    if let Ok(Some(span)) = res {
        assert!(span.start < span.end);
        assert!(span.end <= source.len());
        assert!(source.is_char_boundary(span.start));
        assert!(source.is_char_boundary(span.end));
        if (2..=4).contains(&tag) {
            assert_eq!(span.end - span.start, 2);
        }
    } else {
        assert!(tag <= 1);
    }
}
