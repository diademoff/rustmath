//! Bounded model-checking proofs for the compact Trusted Computing Base (TCB).
//!
//! Compiled only under `cargo kani` (`#[cfg(kani)]`); zero runtime impact.

mod compositional_m3_proofs;
mod domain_proofs;
mod ord_proofs;
mod parser_proofs;
mod v3_tcb_proofs;
mod verify_proofs;
