//! Independent delineability, degeneracy, fiber, and quantifier replay for
//! 1-parameter real algebraic decomposition certificates.
#![forbid(unsafe_code)]

use super::alg_fiber::replay_algebraic_fiber;
use super::alg_field::AlgField;
use super::bipoly::{
    BiP, bi_add, bi_const_a, bi_deriv_x, bi_eval_a, bi_mul, bi_one, bi_pow, bi_scale_a,
    parse_bipoly,
};
use super::eval::{
    aggregate_quantifier, decide_global, mentions_variable, param_admitted_algebraic,
    param_admitted_rational, substitute_program_a,
};
use super::program::{CompiledPredDag, PolyPool, compile_program};
use super::wire::{
    BezoutWitness, Degeneracy, FiberSummary, FiberWitness, ParamCell, Report, Request, Witness,
};
use crate::real::{
    Goal, Meter, Result, State,
    arithmetic::{P, coefficients},
    basis::{CellPos, Line, SignDomain},
    section::Axis,
    table,
};
use crate::{CertError, ExactRat as Q};
use std::collections::BTreeSet;

/// Independently replays `request` and untrusted `witness`, returning the sole
/// certified `Report` justified by the evidence.
pub(super) fn replay_request(
    request: &Request,
    witness: &Witness,
    m: &mut Meter<'_>,
) -> Result<Report> {
    if request.parameter.is_empty()
        || request.variable.is_empty()
        || request.parameter == request.variable
    {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(request.parameter.len() + request.variable.len(), 0)?;
    let (pool, pred, assumptions) = compile_request(request, m)?;
    let param_line = Line::check(&witness.parameter_line, m)?;
    let factors = verify_delineability(&pool, witness, param_line.basis_poly(), m)?;
    if witness.fibers.len() != param_line.len() {
        return Err(CertError::IncompleteCasePartition);
    }
    let cells = replay_fibers(
        request,
        &param_line,
        &pred,
        &assumptions,
        &pool,
        &factors,
        &witness.fibers,
        m,
    )?;
    let (decision, counterexample_cell) = decide_global(request.quantifier, &cells);
    Ok(Report {
        decision,
        counterexample_cell,
        cells,
    })
}

fn compile_request(
    request: &Request,
    m: &mut Meter<'_>,
) -> Result<(PolyPool, CompiledPredDag, Vec<CompiledPredDag>)> {
    let mut pool = PolyPool::default();
    let pred = compile_program(
        &request.predicate,
        &request.parameter,
        &request.variable,
        &mut pool,
        m,
    )?;
    let mut assumptions = Vec::with_capacity(request.assumptions.len());
    for a in &request.assumptions {
        assumptions.push(compile_program(
            a,
            &request.parameter,
            &request.variable,
            &mut pool,
            m,
        )?);
    }
    Ok((pool, pred, assumptions))
}

#[allow(clippy::too_many_arguments)]
fn replay_fibers(
    request: &Request,
    param_line: &Line,
    pred: &CompiledPredDag,
    assumptions: &[CompiledPredDag],
    pool: &PolyPool,
    factors: &[BiP],
    fibers: &[FiberWitness],
    m: &mut Meter<'_>,
) -> Result<Vec<ParamCell>> {
    let param_dags: Vec<&CompiledPredDag> = request
        .assumptions
        .iter()
        .zip(assumptions)
        .filter_map(|(prog, dag)| (!mentions_variable(prog, &request.variable)).then_some(dag))
        .collect();
    let locations: Vec<_> = param_line.locations().collect();
    let mut cells = Vec::with_capacity(param_line.len());
    for (idx, (fiber_w, location)) in fibers.iter().zip(locations).enumerate() {
        let is_boundary = idx % 2 == 1;
        let pos = param_line
            .cell_pos(idx)
            .ok_or(CertError::IncompleteCasePartition)?;
        let (fiber, degeneracies, admitted) = match (pos, fiber_w) {
            (CellPos::Rational(q), FiberWitness::Rational(rw)) => {
                let summary = replay_rational_fiber(request, q, rw, m)?;
                let degens = if is_boundary {
                    detect_rational_degeneracies(pool, factors, q, m)?
                } else {
                    Vec::new()
                };
                let ok = param_admitted_rational(&param_dags, pool, q, m)?;
                (summary, degens, ok)
            }
            (CellPos::Root(lo, hi, min_poly), FiberWitness::Algebraic(afw)) => {
                let mut field = AlgField::new(min_poly.to_vec(), lo.clone(), hi.clone());
                let (summary, degens) =
                    replay_algebraic_fiber(pred, assumptions, pool, factors, afw, &mut field, m)?;
                let ok = param_admitted_algebraic(&param_dags, pool, &field, m)?;
                (summary, degens, ok)
            }
            _ => return Err(CertError::RouteMismatch),
        };
        let quantified = if admitted {
            aggregate_quantifier(request.quantifier, &fiber)
        } else {
            State::Absent
        };
        cells.push(ParamCell {
            location,
            admitted,
            quantified,
            fiber,
            degeneracies,
        });
    }
    Ok(cells)
}

fn verify_delineability(
    pool: &PolyPool,
    witness: &Witness,
    basis: &[Q],
    m: &mut Meter<'_>,
) -> Result<Vec<BiP>> {
    let mut factors = Vec::with_capacity(witness.factors.len());
    for raw in &witness.factors {
        let f = parse_bipoly(raw, m)?;
        if f.len() <= 1 || !is_primitive_x(&f, m)? {
            return Err(CertError::NonCanonicalWitness);
        }
        let lc = f.last().ok_or(CertError::NonCanonicalWitness)?;
        check_roots_in_basis(lc, basis, m)?;
        factors.push(f);
    }
    if witness.decompositions.len() != pool.polys.len() {
        return Err(CertError::CompletenessUnproved);
    }
    let mut used = vec![false; factors.len()];
    let mut verified_polys = BTreeSet::new();
    for decomp in &witness.decompositions {
        let expected = verify_decomposition(decomp, &factors, basis, &mut used, m)?;
        let terms: usize = expected.iter().map(Vec::len).sum();
        m.pay(terms.saturating_add(1), 0)?;
        if !verified_polys.insert(expected) {
            return Err(CertError::NonCanonicalWitness);
        }
    }
    if used.iter().any(|&u| !u) {
        return Err(CertError::NonCanonicalWitness);
    }
    for orig in &pool.polys {
        let terms: usize = orig.iter().map(Vec::len).sum();
        m.pay(terms.saturating_add(1), 0)?;
        if !verified_polys.contains(orig) {
            return Err(CertError::CompletenessUnproved);
        }
    }
    verify_self_bezouts(&factors, witness, basis, m)?;
    verify_pair_bezouts(&factors, witness, basis, m)?;
    Ok(factors)
}

fn is_primitive_x(f: &[P], m: &mut Meter<'_>) -> Result<bool> {
    let mut g: P = Vec::new();
    for c in f {
        if c.is_empty() {
            continue;
        }
        if g.is_empty() {
            g = c.clone();
        } else {
            g = m.gcd(g, c.clone())?;
        }
        if g.len() == 1 {
            return Ok(true);
        }
    }
    Ok(g.len() == 1)
}

fn verify_decomposition(
    decomp: &super::wire::PolyDecomp,
    factors: &[BiP],
    basis: &[Q],
    used: &mut [bool],
    m: &mut Meter<'_>,
) -> Result<BiP> {
    let expected = parse_bipoly(&decomp.poly, m)?;
    let content = coefficients(&decomp.content, m)?;
    if expected.is_empty() || content.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    check_roots_in_basis(&content, basis, m)?;
    let expected_deg = expected.len() - 1;
    let mut deg_sum = 0usize;
    let mut prev_idx: Option<usize> = None;
    for &(f_idx, exp) in &decomp.powers {
        if exp == 0 || prev_idx.is_some_and(|p| f_idx <= p) {
            return Err(CertError::NonCanonicalWitness);
        }
        prev_idx = Some(f_idx);
        let fac = factors.get(f_idx).ok_or(CertError::NonCanonicalWitness)?;
        let term_deg = (fac.len() - 1)
            .checked_mul(exp as usize)
            .ok_or(CertError::BudgetExceeded("degree"))?;
        deg_sum = deg_sum
            .checked_add(term_deg)
            .ok_or(CertError::BudgetExceeded("degree"))?;
    }
    if deg_sum != expected_deg {
        return Err(CertError::ConclusionMismatch);
    }
    let mut prod = bi_one();
    for &(f_idx, exp) in &decomp.powers {
        let fac = &factors[f_idx];
        used[f_idx] = true;
        let pow_f = bi_pow(fac, exp, m)?;
        prod = bi_mul(&prod, &pow_f, m)?;
    }
    let reconstructed = bi_scale_a(&prod, &content, m)?;
    if reconstructed != expected {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(expected)
}

fn verify_self_bezouts(
    factors: &[BiP],
    witness: &Witness,
    basis: &[Q],
    m: &mut Meter<'_>,
) -> Result<()> {
    let expected: Vec<usize> = factors
        .iter()
        .enumerate()
        .filter_map(|(idx, fac)| (fac.len() > 2).then_some(idx))
        .collect();
    if witness.self_bezouts.len() != expected.len() {
        return Err(CertError::CompletenessUnproved);
    }
    for (idx, (got, id)) in expected.into_iter().zip(&witness.self_bezouts) {
        if *got != idx {
            return Err(CertError::NonCanonicalWitness);
        }
        let df = bi_deriv_x(&factors[idx], m)?;
        verify_bezout(&factors[idx], &df, id, basis, m)?;
    }
    Ok(())
}

fn verify_pair_bezouts(
    factors: &[BiP],
    witness: &Witness,
    basis: &[Q],
    m: &mut Meter<'_>,
) -> Result<()> {
    let expected_len = factors
        .len()
        .checked_mul(factors.len().saturating_sub(1))
        .ok_or(CertError::BudgetExceeded("operations"))?
        / 2;
    if witness.pair_bezouts.len() != expected_len {
        return Err(CertError::CompletenessUnproved);
    }
    let mut cursor = 0usize;
    for i in 0..factors.len() {
        for j in (i + 1)..factors.len() {
            let entry = &witness.pair_bezouts[cursor];
            cursor += 1;
            if entry.left != i || entry.right != j {
                return Err(CertError::NonCanonicalWitness);
            }
            verify_bezout(&factors[i], &factors[j], &entry.identity, basis, m)?;
        }
    }
    Ok(())
}

fn verify_bezout(
    f: &[P],
    g: &[P],
    id: &BezoutWitness,
    basis: &[Q],
    m: &mut Meter<'_>,
) -> Result<()> {
    let u = parse_bipoly(&id.u, m)?;
    let v = parse_bipoly(&id.v, m)?;
    let r = coefficients(&id.r, m)?;
    if r.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let uf = bi_mul(&u, f, m)?;
    let vg = bi_mul(&v, g, m)?;
    let sum = bi_add(&uf, &vg, false, m)?;
    if sum != bi_const_a(r.clone()) {
        return Err(CertError::ConclusionMismatch);
    }
    check_roots_in_basis(&r, basis, m)
}

fn check_roots_in_basis(p: &[Q], basis: &[Q], m: &mut Meter<'_>) -> Result<()> {
    if p.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    if p.len() == 1 {
        return Ok(());
    }
    let sf = m.square_free(p)?;
    m.divides(basis, &sf)
}

fn replay_rational_fiber(
    request: &Request,
    q: &Q,
    fw: &crate::real::Witness,
    m: &mut Meter<'_>,
) -> Result<FiberSummary> {
    let sub_pred = substitute_program_a(&request.predicate, &request.parameter, q, m)?;
    let mut sub_assumptions = Vec::with_capacity(request.assumptions.len());
    for a in &request.assumptions {
        sub_assumptions.push(substitute_program_a(a, &request.parameter, q, m)?);
    }
    let line = Line::check(fw, m)?;
    let rep = table::evaluate(
        Goal::Solve,
        &[sub_pred],
        &sub_assumptions,
        &Axis::Free(&request.variable),
        &line,
        m,
    )?;
    let mut summary = FiberSummary {
        admitted_cells: 0,
        true_points: 0,
        true_intervals: 0,
        false_cells: 0,
        undefined_cells: 0,
    };
    for (idx, cell) in rep.cells.iter().enumerate() {
        if !cell.admitted {
            continue;
        }
        summary.admitted_cells += 1;
        match cell.left {
            State::True => {
                if idx % 2 == 1 {
                    summary.true_points += 1;
                } else {
                    summary.true_intervals += 1;
                }
            }
            State::False => summary.false_cells += 1,
            _ => summary.undefined_cells += 1,
        }
    }
    Ok(summary)
}

fn detect_rational_degeneracies(
    pool: &PolyPool,
    factors: &[BiP],
    q: &Q,
    m: &mut Meter<'_>,
) -> Result<Vec<Degeneracy>> {
    let mut degens = Vec::new();
    let mut push = |d: Degeneracy| {
        if !degens.contains(&d) {
            degens.push(d);
        }
    };
    for (idx, orig) in pool.polys.iter().enumerate() {
        let sp = bi_eval_a(orig, q, m)?;
        if orig.len() > 1 && sp.len() < orig.len() {
            push(Degeneracy::LeadingCoefficientZero);
        }
        if sp.is_empty() {
            push(Degeneracy::PolynomialVanished);
            if pool.denom_indices.contains(&idx) {
                push(Degeneracy::DenominatorVanished);
            }
        }
    }
    let mut spec_facs = Vec::with_capacity(factors.len());
    for fac in factors {
        let sp = bi_eval_a(fac, q, m)?;
        if sp.len() > 1 && m.square_free(&sp)?.len() < sp.len() {
            push(Degeneracy::RootCollision);
        }
        spec_facs.push(sp);
    }
    'pairs: for i in 0..spec_facs.len() {
        if spec_facs[i].len() <= 1 {
            continue;
        }
        for j in (i + 1)..spec_facs.len() {
            m.pay(1, 0)?;
            if spec_facs[j].len() <= 1 {
                continue;
            }
            if m.gcd(spec_facs[i].clone(), spec_facs[j].clone())?.len() > 1 {
                push(Degeneracy::RootCollision);
                break 'pairs;
            }
        }
    }
    degens.sort();
    Ok(degens)
}
