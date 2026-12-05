//! Thin FFI facade for the RustMath solver.
//!
//! This crate exposes flat, owned DTOs and pass-through functions over
//! `math-core` (parse, solve, verify) and `math-steps` (localized rendering).
//! It contains no math logic and never panics on caller input.

#![forbid(unsafe_code)]

pub mod api;
pub mod dto;
mod methods;

pub use api::{ffi_parse, ffi_solve, ffi_solve_json};
pub use dto::{
    AlternativeDto, ErrorCodeDto, LocaleDto, ParseResponse, SolveErrorDto, SolveRequest,
    SolveResponse, StepCardDto, VerifySummaryDto,
};
