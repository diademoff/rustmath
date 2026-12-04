//! Tokenizer for the keyboard input protocol.

use crate::ast::ParseError;

use super::keywords;

/// Structural token kinds; everything else is a name/operator chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    BraceOpen,
    BraceClose,
    Comma,
    ParenOpen,
    ParenClose,
    Name,
}

/// A token with its byte position in the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Token {
    pub(crate) kind: Kind,
    pub(crate) value: String,
    pub(crate) pos: usize,
}

const TWO_CHAR_OPERATORS: [&str; 3] = ["<=", ">=", "!="];
const OPERATOR_CHARS: &str = "+-*/=<>!^";

/// Splits the protocol source into tokens.
pub(crate) fn lex(source: &str) -> Result<Vec<Token>, ParseError> {
    let mut tokens = Vec::new();
    let mut index = 0;
    while index < source.len() {
        let ch = next_char(source, index)?;
        if ch.is_whitespace() {
            index += ch.len_utf8();
            continue;
        }
        if let Some(kind) = delimiter(ch) {
            tokens.push(Token {
                kind,
                value: ch.to_string(),
                pos: index,
            });
            index += ch.len_utf8();
            continue;
        }
        if let Some(pair) = source.get(index..index + 2)
            && TWO_CHAR_OPERATORS.contains(&pair)
        {
            tokens.push(Token {
                kind: Kind::Name,
                value: pair.to_string(),
                pos: index,
            });
            index += 2;
            continue;
        }
        if OPERATOR_CHARS.contains(ch) {
            tokens.push(Token {
                kind: Kind::Name,
                value: ch.to_string(),
                pos: index,
            });
            index += ch.len_utf8();
            continue;
        }
        index = lex_chunk(source, index, &mut tokens);
    }
    Ok(tokens)
}

/// Consumes one non-delimiter chunk, splitting a numeric prefix when present.
fn lex_chunk(source: &str, start: usize, tokens: &mut Vec<Token>) -> usize {
    let mut index = start;
    while index < source.len() {
        let Ok(ch) = next_char(source, index) else {
            break;
        };
        if ch.is_whitespace() || delimiter(ch).is_some() || OPERATOR_CHARS.contains(ch) {
            break;
        }
        index += ch.len_utf8();
    }
    let chunk = &source[start..index];
    match keywords::split_number_prefix(chunk) {
        Some((number, rest)) => {
            tokens.push(Token {
                kind: Kind::Name,
                value: number.to_string(),
                pos: start,
            });
            tokens.push(Token {
                kind: Kind::Name,
                value: rest.to_string(),
                pos: start + number.len(),
            });
        }
        None => tokens.push(Token {
            kind: Kind::Name,
            value: chunk.to_string(),
            pos: start,
        }),
    }
    index
}

fn next_char(source: &str, index: usize) -> Result<char, ParseError> {
    source
        .get(index..)
        .and_then(|rest| rest.chars().next())
        .ok_or_else(|| ParseError::new("lex_error", index, "invalid byte offset"))
}

fn delimiter(ch: char) -> Option<Kind> {
    Some(match ch {
        '{' => Kind::BraceOpen,
        '}' => Kind::BraceClose,
        ',' => Kind::Comma,
        '(' => Kind::ParenOpen,
        ')' => Kind::ParenClose,
        _ => return None,
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn values(source: &str) -> Vec<String> {
        lex(source)
            .unwrap()
            .into_iter()
            .map(|token| token.value)
            .collect()
    }

    #[test]
    fn empty_source() {
        assert!(lex("").unwrap().is_empty());
        assert!(lex("   \t\n").unwrap().is_empty());
    }

    #[test]
    fn delimiters() {
        let tokens = lex("{} ,()").unwrap();
        let kinds: Vec<Kind> = tokens.iter().map(|token| token.kind).collect();
        assert_eq!(
            kinds,
            vec![
                Kind::BraceOpen,
                Kind::BraceClose,
                Kind::Comma,
                Kind::ParenOpen,
                Kind::ParenClose,
            ]
        );
    }

    #[test]
    fn two_char_operators_win() {
        assert_eq!(values("a<=b>=c!=d"), ["a", "<=", "b", ">=", "c", "!=", "d"]);
    }

    #[test]
    fn one_char_operators() {
        assert_eq!(
            values("+-*/=<>!^"),
            ["+", "-", "*", "/", "=", "<", ">", "!", "^"]
        );
    }

    #[test]
    fn underscore_stays_in_identifier() {
        assert_eq!(values("a_1+2"), ["a_1", "+", "2"]);
        assert_eq!(values("_x"), ["_x"]);
    }

    #[test]
    fn number_prefix_split() {
        assert_eq!(values("2x"), ["2", "x"]);
        assert_eq!(values("2xy"), ["2", "xy"]);
        assert_eq!(values("0.5x"), ["0.5", "x"]);
        assert_eq!(values(".5x"), [".5", "x"]);
    }

    #[test]
    fn number_prefix_split_backslash() {
        assert_eq!(values("2\\pi"), ["2", "\\pi"]);
        assert_eq!(values("2\\e^x"), ["2", "\\e", "^", "x"]);
    }

    #[test]
    fn paren_after_number_splits_naturally() {
        assert_eq!(values("3(4)"), ["3", "(", "4", ")"]);
    }

    #[test]
    fn whitespace_is_ignored() {
        assert_eq!(values("2 x + 3"), ["2", "x", "+", "3"]);
        assert_eq!(values("2\tx\n+ 3"), ["2", "x", "+", "3"]);
    }

    #[test]
    fn unicode_tokens() {
        assert_eq!(values("π+∞"), ["π", "+", "∞"]);
        assert_eq!(values("\\alpha"), ["\\alpha"]);
    }

    #[test]
    fn byte_positions() {
        let tokens = lex("{2x}").unwrap();
        let positions: Vec<usize> = tokens.iter().map(|token| token.pos).collect();
        assert_eq!(positions, [0, 1, 2, 3]);
    }

    #[test]
    fn multibyte_positions_are_bytes() {
        let tokens = lex("π+x").unwrap();
        assert_eq!(tokens[0].pos, 0);
        assert_eq!(tokens[1].pos, 2);
        assert_eq!(tokens[2].pos, 3);
        assert_eq!(tokens[2].value, "x");
    }

    #[test]
    fn every_operator_terminates_chunks() {
        assert_eq!(
            values("a-b*c/d=e<f>g!h^i"),
            [
                "a", "-", "b", "*", "c", "/", "d", "=", "e", "<", "f", ">", "g", "!", "h", "^", "i"
            ]
        );
    }

    #[test]
    fn fractional_and_trailing_dot() {
        assert_eq!(values("1.5+2."), ["1.5", "+", "2."]);
    }
}
