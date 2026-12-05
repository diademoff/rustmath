//! Deterministic base-solution pools for the eight mutation classes.

pub mod complex_comb;
pub mod conic_func;
pub mod matrix_series;
pub mod ode_ivp;

pub use super::{infinity, need};
pub use complex_comb::*;
pub use conic_func::*;
pub use matrix_series::*;
pub use ode_ivp::*;

use super::{eq, int, sym};
use math_core::ast::{Expr, SymbolId};

fn extent() -> Expr {
    sym("x")
}
fn why() -> Expr {
    sym("y")
}
fn ksum(body: Expr, upper: Expr) -> Expr {
    Expr::sum(body, SymbolId::new("k"), int(1), upper)
}
fn ic(order: u8, point: i64, value: Expr) -> Expr {
    eq(
        Expr::func_call(SymbolId::new("y"), order, vec![int(point)]),
        value,
    )
}
