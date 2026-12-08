//! Flat, deterministic 2D plot DTOs in fixed-point micro-units (`1e-6`).
//!
//! Every coordinate is an integer multiple of `1 / 1_000_000` so serialized
//! payloads remain platform-independent, NaN-free, and `Eq`-comparable.

use serde::{Deserialize, Serialize};

/// Scale factor matching `math_core::num::fixed_eval::SCALE`.
pub const PLOT_MICRO_SCALE: i64 = 1_000_000;

/// Kind of mathematical 2D visualization.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlotKindDto {
    /// Cartesian function graph `y = f(x)` with asymptotes and feature markers.
    #[default]
    Function,
    /// 2D conic section (circle, ellipse, parabola, hyperbola) with geometric foci/vertices.
    Conic,
    /// Definite integral / geometric area with shaded signed regions and zero splits.
    DefiniteArea,
    /// Complex Argand plane with vectors, modulus circle, and roots.
    Argand,
}

/// Visual stroke semantics for one plotted curve or guide line.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlotStrokeDto {
    /// Primary mathematical curve.
    #[default]
    Primary,
    /// Secondary curve or auxiliary branch.
    Secondary,
    /// Dashed vertical, horizontal, or oblique asymptote.
    Asymptote,
    /// Dashed conic directrix or axis of symmetry.
    Directrix,
    /// Light geometric guide circle or modulus ring.
    Guide,
}

/// Semantic kind of one labeled 2D marker.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlotMarkerKindDto {
    /// Axis intercept (`x`- or `y`-intercept).
    #[default]
    Intercept,
    /// Local minimum of a function.
    LocalMin,
    /// Local maximum of a function.
    LocalMax,
    /// Inflection point of a function.
    Inflection,
    /// Conic center.
    Center,
    /// Conic focus.
    Focus,
    /// Conic vertex.
    Vertex,
    /// Interior zero crossing or integration bound for definite-area plots.
    SplitZero,
    /// Complex root on the Argand plane.
    ComplexRoot,
}

/// One deterministic 2D point in micro-units (`value = micros / 1_000_000`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotPointDto {
    /// Horizontal coordinate in micro-units.
    pub x_micros: i64,
    /// Vertical coordinate in micro-units.
    pub y_micros: i64,
}

impl PlotPointDto {
    /// Constructs a point from fixed-point micro-units.
    #[must_use]
    pub const fn new(x_micros: i64, y_micros: i64) -> Self {
        Self { x_micros, y_micros }
    }
}

/// One continuous curve polyline (discontinuities split into separate segments).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotSegmentDto {
    /// Ordered vertices along the continuous branch.
    pub points: Vec<PlotPointDto>,
    /// Whether the polyline closes back onto its first vertex.
    #[serde(default)]
    pub closed: bool,
    /// Stroke semantics.
    #[serde(default)]
    pub style: PlotStrokeDto,
}

/// One shaded polygon between a curve and the horizontal axis.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotShadedRegionDto {
    /// Closed polygon boundary points in order.
    pub polygon: Vec<PlotPointDto>,
    /// True when the region lies above the `x`-axis (`f(x) >= 0`).
    #[serde(default)]
    pub positive: bool,
}

/// One labeled point marker rendered on top of the 2D canvas.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotMarkerDto {
    /// Horizontal coordinate in micro-units.
    pub x_micros: i64,
    /// Vertical coordinate in micro-units.
    pub y_micros: i64,
    /// Compact display label.
    pub label: String,
    /// Semantic marker style.
    #[serde(default)]
    pub kind: PlotMarkerKindDto,
}

/// One vector from the origin on the Argand plane.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotVectorDto {
    /// Real component in micro-units.
    pub x_micros: i64,
    /// Imaginary component in micro-units.
    pub y_micros: i64,
    /// Display label.
    pub label: String,
    /// True for the primary result vector, false for operand/root vectors.
    #[serde(default)]
    pub primary: bool,
    /// Optional principal argument in millidegrees (`(-180_000, 180_000]`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub angle_mdeg: Option<i64>,
}

/// One exact circle primitive (conic circle or Argand modulus ring).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotCircleDto {
    /// Center x-coordinate in micro-units.
    pub cx_micros: i64,
    /// Center y-coordinate in micro-units.
    pub cy_micros: i64,
    /// Positive radius in micro-units.
    pub radius_micros: i64,
    /// Stroke semantics.
    #[serde(default)]
    pub style: PlotStrokeDto,
}

/// Complete 2D visualization payload attached optionally to [`crate::SolveResponse`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlotDataDto {
    /// Visualization category.
    pub kind: PlotKindDto,
    /// Localized chart header title.
    pub title: String,
    /// Horizontal axis label (`x` or `Re`).
    pub x_label: String,
    /// Vertical axis label (`y` or `Im`).
    pub y_label: String,
    /// Default viewport lower horizontal bound in micro-units.
    pub x_min_micros: i64,
    /// Default viewport upper horizontal bound in micro-units.
    pub x_max_micros: i64,
    /// Default viewport lower vertical bound in micro-units.
    pub y_min_micros: i64,
    /// Default viewport upper vertical bound in micro-units.
    pub y_max_micros: i64,
    /// True when the renderer should enforce 1:1 world aspect ratio (conics, Argand).
    #[serde(default)]
    pub equal_aspect: bool,
    /// Continuous curve and guide-line segments.
    #[serde(default)]
    pub segments: Vec<PlotSegmentDto>,
    /// Shaded definite-integral / area polygons.
    #[serde(default)]
    pub shaded: Vec<PlotShadedRegionDto>,
    /// Labeled feature markers.
    #[serde(default)]
    pub markers: Vec<PlotMarkerDto>,
    /// Origin-anchored vectors (Argand plane).
    #[serde(default)]
    pub vectors: Vec<PlotVectorDto>,
    /// Exact circles (conic circle or Argand modulus ring).
    #[serde(default)]
    pub circles: Vec<PlotCircleDto>,
}
