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
mod plot_algebra;
mod plot_antideriv;
mod plot_argand;
mod plot_builder;
mod plot_calculus_ext;
mod plot_conic;
mod plot_contours;
mod plot_deriv;
mod plot_det2d;
mod plot_discrete;
mod plot_grad_field;
mod plot_implicit;
mod plot_improper;
mod plot_inequality;
mod plot_laplace;
mod plot_limit;
mod plot_linalg;
mod plot_mat2d;
mod plot_mat2d_lu;
mod plot_mat2d_rank;
mod plot_ode_field;
mod plot_ode_phase;
mod plot_param;
mod plot_param_ineq;
mod plot_param_labels;
mod plot_param_system;
mod plot_poly_factor;
mod plot_power_series;
mod plot_riemann;
mod plot_sampling;
mod plot_series_ode;
mod plot_system;
mod plot_trig;
mod plot_v43;
mod plot_v43_area;
mod plot_v43_area_disk;
mod plot_v43_area_strip;
mod plot_v43_dioph;
mod plot_v43_labels;
mod plot_v43_opt;
mod plot_v43_opt_parse;
mod plot_v43_param_dioph;
mod plot_v43_slider;
mod plot_v43_trig;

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
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotIntervalDto, PlotKindDto, PlotMarkerDto,
    PlotMarkerKindDto, PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto,
    PlotShadedRegionDto, PlotStrokeDto, PlotVectorDto,
};
