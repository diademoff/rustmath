//! FFI mixed-answer rendering: spans and plain text honor `mixed_answers`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::dto::{LocaleDto, SolveRequest};
use math_ffi::dto_display::{DisplayNodeKind, TextSpanDto};
use math_ffi::ffi_solve;

fn request(mixed_answers: bool) -> SolveRequest {
    SolveRequest {
        protocol_input: "{mfrac({2},{1},{3})}".to_owned(),
        locale: LocaleDto::En,
        mixed_answers,
        ..SolveRequest::default()
    }
}

#[test]
fn mixed_answers_render_plain_text_and_display_span() {
    let response = ffi_solve(&request(true));
    assert!(response.ok, "unexpected error: {:?}", response.error);
    assert_eq!(response.answer, "2 1/3");
    let Some(TextSpanDto::Math { display }) = response.answer_spans.first() else {
        panic!("expected a math answer span");
    };
    assert!(matches!(display.node, DisplayNodeKind::Mixed { .. }));
}

#[test]
fn default_answers_stay_improper() {
    let response = ffi_solve(&request(false));
    assert!(response.ok, "unexpected error: {:?}", response.error);
    assert_eq!(response.answer, "7/3");
    let Some(TextSpanDto::Math { display }) = response.answer_spans.first() else {
        panic!("expected a math answer span");
    };
    assert!(matches!(display.node, DisplayNodeKind::Frac { .. }));
}
