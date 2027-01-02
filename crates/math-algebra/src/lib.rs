//! Exact algebra and untrusted evidence construction for RustMath.
//! Independent replay is outside this crate.

#![forbid(unsafe_code)]

mod affine_input;
pub use affine_input::{LinearSystem, read_matrix};
mod algebraic;
pub use algebraic::ExactReal;
mod bivariate;
pub use bivariate::{
    LinearFactor, LinearFactors, PartialLinearFactors, extract_linear_in_y, split_graphs,
    split_linear_in_y,
};
mod columns;
mod linear;
mod matrix;
pub use columns::{ColumnBasis, Reduction, SpanTest};
pub use linear::{LinearSolution, Minor, Rref, determinant, rref, solve_linear};
pub use matrix::{
    MatrixInverse, Nullspace, identity, inverse, matmul, matvec, nullspace, rank, residual,
    transpose,
};
mod enclosure;
pub use enclosure::{Enclosure, NewtonOutcome};
mod factor;
mod image;
mod interpolation;
pub use factor::RationalFactors;
pub use interpolation::{GraphProduct, interpolate_consecutive, split_samples};
mod lower;
mod to_expr;
pub use lower::{cover, cover_derivative, cover_variation, reduce};
mod number;
pub mod parametric;
mod poly;
mod polynomial_matrix;
pub use polynomial_matrix::{
    FiberProjection, PlaneShape, PolynomialFiber, PolynomialRank, PolynomialReduction, ScaledLeft,
    VerticalFiber, polynomial_fibers, polynomial_left_inverse, polynomial_rank, polynomial_reduce,
    project_y, separate_plane,
};
mod rational;
mod real;

pub use number::Q;
pub use poly::Poly;
pub use rational::{Binary, Fraction};
pub use real::{Boundary, Partition, PowerImage, QuadraticHint};

pub use math_kernel::{Budget, Limits};
use math_kernel::{Error as GraphError, Resource};
use std::fmt;
pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Resource(Resource),
    Graph(GraphError),
    InvalidNumber,
    DivisionByZero,
    Unsupported(&'static str),
    Invariant(&'static str),
}

impl From<Resource> for Error {
    fn from(limit: Resource) -> Self {
        Self::Resource(limit)
    }
}
impl From<GraphError> for Error {
    fn from(error: GraphError) -> Self {
        match error {
            GraphError::Resource(limit) => Self::Resource(limit),
            other => Self::Graph(other),
        }
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Resource(limit) => write!(f, "limit reached ({limit})"),
            Self::Graph(problem) => write!(f, "{problem}"),
            Self::InvalidNumber => f.write_str("invalid exact number"),
            Self::DivisionByZero => f.write_str("division by zero"),
            Self::Unsupported(message) | Self::Invariant(message) => f.write_str(message),
        }
    }
}
impl std::error::Error for Error {}
