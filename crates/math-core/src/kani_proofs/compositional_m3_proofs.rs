//! Kani soundness proof for the compositional M3 conclusion gate.

use crate::ast::{Expr, Obligation};
use crate::verify::conclusion_obligation_allowed;

/// Compositional M3 step obligations may only conclude with a restated
/// expression or verified detail; the terminal back-substitution is a real
/// answer conclusion.
#[kani::proof]
#[kani::unwind(2)]
fn compositional_m3_conclusion_gate_is_sound() {
    let before_eq_after: bool = kani::any();
    let has_detail: bool = kani::any();
    let tag: u8 = kani::any();
    kani::assume(tag < 4);
    let obligation = match tag {
        0 => Obligation::TrigIdentity,
        1 => Obligation::DerivStep,
        2 => Obligation::FtcEvalBar,
        _ => Obligation::IntegralStep { subst: None },
    };
    assert_eq!(
        conclusion_obligation_allowed(&obligation, before_eq_after, has_detail),
        before_eq_after || has_detail
    );
    core::mem::forget(obligation);
    let terminal = Obligation::AntiderivativeBackSubst {
        var: crate::ast::SymbolId::new("u"),
        expr: Expr::int(0),
    };
    assert!(conclusion_obligation_allowed(
        &terminal,
        before_eq_after,
        has_detail
    ));
    core::mem::forget(terminal);
}
