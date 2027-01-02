//! Independent replay for 1-parameter real algebraic decomposition, degenerate
//! case classification, and quantifier coverage (`exists`, `forall`, `exists_unique`).
#![forbid(unsafe_code)]

mod alg_fiber;
mod alg_field;
mod bipoly;
mod check;
mod eval;
mod program;
mod wire;

use super::{Limits, Meter, Result};
use crate::CertError;

pub use wire::{
    AlgebraicFiberWitness, BezoutWitness, BiPolyWire, Certificate, Decision, Degeneracy,
    FiberPoint, FiberSummary, FiberWitness, PairBezoutWitness, ParamCell, PolyDecomp, Quantifier,
    Report, Request, Witness,
};

pub const VERSION: u32 = 1;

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
    check::replay_request(request, witness, &mut m)
}

pub fn replay(request: &Request, witness: &Witness, limits: Limits) -> Result<Report> {
    replay_with(request, witness, limits, &mut |_, _| Ok(()))
}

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
    crate::program::decode(json, "invalid_parametric_certificate")
}

pub fn verify_json(expected: &Request, json: &str, limits: Limits) -> Result<Report> {
    verify(expected, &decode(json)?, limits)
}
