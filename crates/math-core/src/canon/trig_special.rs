//! Exact sine/cosine values on the `pi/12` grid.

use crate::ast::Unsupported;
use crate::num::{Int, Rat};

use super::eval::to_unsupported;
use super::surd::QuadSurd;

fn rational_surd(num: i64, den: i64) -> Result<QuadSurd, Unsupported> {
    let value = Rat::new(Int::from_i64(num), Int::from_i64(den)).map_err(to_unsupported)?;
    Ok(QuadSurd::from_rat(&value))
}

/// Builds `num * sqrt(radicand) / 2` used by the special-angle table.
fn sqrt_over_two(num: i64, radicand: i64) -> Result<QuadSurd, Unsupported> {
    let root = QuadSurd::from_sqrt_int(&Int::from_i64(radicand))?;
    root.checked_mul(&rational_surd(num, 2)?)
}

/// Returns `(sin, cos)` for a `pi/12` grid index in `[0, 24)`.
pub(super) fn sin_cos(index: usize) -> Result<Option<(QuadSurd, QuadSurd)>, Unsupported> {
    let pair = match index {
        0 => (rational_surd(0, 1)?, rational_surd(1, 1)?),
        2 => (rational_surd(1, 2)?, sqrt_over_two(1, 3)?),
        3 => (sqrt_over_two(1, 2)?, sqrt_over_two(1, 2)?),
        4 => (sqrt_over_two(1, 3)?, rational_surd(1, 2)?),
        6 => (rational_surd(1, 1)?, rational_surd(0, 1)?),
        8 => (sqrt_over_two(1, 3)?, rational_surd(-1, 2)?),
        9 => (sqrt_over_two(1, 2)?, sqrt_over_two(-1, 2)?),
        10 => (rational_surd(1, 2)?, sqrt_over_two(-1, 3)?),
        12 => (rational_surd(0, 1)?, rational_surd(-1, 1)?),
        14 => (rational_surd(-1, 2)?, sqrt_over_two(-1, 3)?),
        15 => (sqrt_over_two(-1, 2)?, sqrt_over_two(-1, 2)?),
        16 => (sqrt_over_two(-1, 3)?, rational_surd(-1, 2)?),
        18 => (rational_surd(-1, 1)?, rational_surd(0, 1)?),
        20 => (sqrt_over_two(-1, 3)?, rational_surd(1, 2)?),
        21 => (sqrt_over_two(-1, 2)?, sqrt_over_two(1, 2)?),
        22 => (rational_surd(-1, 2)?, sqrt_over_two(1, 3)?),
        _ => return Ok(None),
    };
    Ok(Some(pair))
}
