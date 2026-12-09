//! Thin FFI facade for the RustMath solver.
//!
//! This crate exposes flat, owned DTOs and pass-through functions over
//! `math-core` (parse, solve, verify) and `math-steps` (localized rendering).
//! It contains no math logic and never panics on caller input.

#![forbid(unsafe_code)]

pub mod alt_forms;
pub mod alt_forms_spans;
pub mod api;
mod api_actions;
mod api_errors;
mod api_map;
mod api_map_detail;
pub mod dto;
pub mod dto_detail;
pub mod dto_display;
pub mod dto_plot;
mod plot_argand;
mod plot_builder;
mod plot_conic;

pub use api::{ffi_parse, ffi_solve, ffi_solve_json};
pub use dto::{
    AlternativeDto, ErrorCodeDto, LocaleDto, ParseResponse, SolveErrorDto, SolveRequest,
    SolveResponse, StepCardDto, TheoryCardDto, VerifySummaryDto,
};
pub use dto_detail::{
    ActionHintDto, CaseItemDto, ConditionalBranchDto, PropertySectionDto, SolveModePatchDto,
    StepDetailDto,
};
pub use dto_display::{DisplayNode, DisplayNodeKind, TextSpanDto};
pub use dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto, PlotVectorDto,
};
