//! Interval and endpoint presentation.

use crate::ast::{Bound, Endpoint, Interval};

use super::convert::expr_to_display;
use super::{DisplayNode, DisplayNodeKind, EndpointDto, IntervalItemDto};

/// Converts one interval bound to a display endpoint.
#[must_use]
pub fn bound_to_endpoint_dto(bound: &Bound) -> EndpointDto {
    match bound.endpoint() {
        Endpoint::NegInf => EndpointDto::NegInf,
        Endpoint::PosInf => EndpointDto::PosInf,
        Endpoint::Finite(value) => EndpointDto::Finite {
            value: expr_to_display(value),
            inclusive: bound.is_inclusive(),
        },
    }
}

/// Converts one interval to a display item.
#[must_use]
pub fn interval_to_dto(interval: &Interval) -> IntervalItemDto {
    IntervalItemDto {
        lower: bound_to_endpoint_dto(interval.lower()),
        upper: bound_to_endpoint_dto(interval.upper()),
    }
}

/// Builds an interval-set display node from canonical intervals.
#[must_use]
pub fn interval_set_to_display(intervals: &[Interval]) -> DisplayNode {
    DisplayNode::new(DisplayNodeKind::IntervalSet {
        items: intervals.iter().map(interval_to_dto).collect(),
    })
}
