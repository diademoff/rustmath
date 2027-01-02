//! Independent replay of claims over one real indeterminate.
//!
//! The producer supplies a square-free cover and ordered root isolators.
//! This module checks the cover, all original domains, truth on every cell
//! and coverage of the proposed conclusion. No approximate evaluation occurs.

pub mod analysis;
mod arithmetic;
mod basis;
pub mod bounds;
mod expression;
pub mod image;
pub mod parametric;
pub mod section;
mod table;
mod wire;

pub use crate::program::{Limits, Mode, Op, Program, Term};
use crate::{CertError, program::Meter};
pub use wire::{
    Cell, Certificate, Decision, Goal, Location, Order, Point, PowerImage, QuadraticHint, Report,
    Request, State, Witness,
};
type Result<T> = std::result::Result<T, CertError>;

/// This schema is separate from the earlier topic-specific v1 format.
pub const VERSION: u32 = 3;

/// Compute the sole report justified by the caller's question and an untrusted
/// witness. The callback charges a hosting request and can cancel the replay.
pub fn replay_with(
    request: &Request,
    witness: &Witness,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Report> {
    let mut m = Meter {
        limit: limits,
        external: charge,
    };
    if request.variable.is_empty() {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(request.variable.len(), 0)?;
    let line = basis::Line::check(witness, &mut m)?;
    table::evaluate(
        request.goal,
        &request.inputs,
        &request.assumptions,
        &section::Axis::Free(&request.variable),
        &line,
        &mut m,
    )
}

pub fn replay(request: &Request, witness: &Witness, limits: Limits) -> Result<Report> {
    replay_with(request, witness, limits, &mut |_, _| Ok(()))
}

/// Verify evidence against a request constructed independently of the envelope.
pub fn verify_with(
    expected: &Request,
    proof: &Certificate,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Report> {
    if proof.version != VERSION {
        return Err(CertError::UnsupportedVersion(proof.version));
    }
    if expected != &proof.request {
        return Err(CertError::ClaimMismatch);
    }
    let actual = replay_with(expected, &proof.witness, limits, charge)?;
    if actual != proof.report {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(actual)
}

pub fn verify(expected: &Request, proof: &Certificate, limits: Limits) -> Result<Report> {
    verify_with(expected, proof, limits, &mut |_, _| Ok(()))
}

pub fn decode(json: &str) -> Result<Certificate> {
    crate::program::decode(json, "invalid_real_certificate")
}

pub fn verify_json(expected: &Request, json: &str, limits: Limits) -> Result<Report> {
    verify(expected, &decode(json)?, limits)
}
