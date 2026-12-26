//! Independent Micro-TCB checkers for `v4.3.0` bounded discrete routes:
//! `DiophantineBoxQ` (finite integer box enumeration) and `CondSumQ` (conditional integer sum).

use crate::ineq_q::sign_matches;
use crate::multivar_q::{ExactMvTerm, mv_eval, parse_mv_poly};
use crate::ode_poly_q::poly_eval;
use crate::poly_q::decode_canonical_witness;
use crate::rat::{CertRat, ExactRat};
use crate::schema_types::CertRelOp;
use crate::schema_v43::{
    CondSumSpec, CondSumWitness, DiophConstraintKind, DiophantineBoxSpec, DiophantineBoxWitness,
    IntBound, IntPredicate,
};
use crate::{Budget, CertError};

const MAX_LATTICE_POINTS: u64 = 4_096;

fn effective_lattice_cap(budget: &Budget) -> u64 {
    MAX_LATTICE_POINTS.min((budget.max_nodes as u64).saturating_mul(2))
}

fn check_dioph_sign(kind: DiophConstraintKind, sgn: i8) -> bool {
    match kind {
        DiophConstraintKind::EqZero => sgn == 0,
        DiophConstraintKind::NeqZero => sgn != 0,
        DiophConstraintKind::LtZero => sgn < 0,
        DiophConstraintKind::LeZero => sgn <= 0,
        DiophConstraintKind::GtZero => sgn > 0,
        DiophConstraintKind::GeZero => sgn >= 0,
    }
}

fn advance_odometer(cur: &mut [i64], bounds: &[IntBound]) -> bool {
    for idx in (0..cur.len()).rev() {
        if cur[idx] < bounds[idx].hi {
            cur[idx] += 1;
            return true;
        }
        cur[idx] = bounds[idx].lo;
    }
    false
}

fn compute_box_cardinality(bounds: &[IntBound], cap: u64) -> Result<u64, CertError> {
    let mut card: u128 = 1;
    for b in bounds {
        if b.lo > b.hi {
            return Err(CertError::NonCanonicalWitness);
        }
        let span_i128 = i128::from(b.hi) - i128::from(b.lo) + 1;
        let span =
            u128::try_from(span_i128).map_err(|_| CertError::BudgetExceeded("lattice_points"))?;
        card = card.saturating_mul(span);
        if card > u128::from(cap) {
            return Err(CertError::BudgetExceeded("lattice_points"));
        }
    }
    u64::try_from(card).map_err(|_| CertError::BudgetExceeded("lattice_points"))
}

fn check_sorted_tuples(tuples: &[Vec<i64>], arity: usize) -> Result<(), CertError> {
    for t in tuples {
        if t.len() != arity {
            return Err(CertError::ProblemConclusionMismatch);
        }
    }
    if tuples.windows(2).any(|w| w[0] >= w[1]) {
        return Err(CertError::NonCanonicalWitness);
    }
    Ok(())
}

/// Independently enumerates every integer lattice point in `spec.bounds` (capped at `<= 4096`)
/// and verifies `solutions` equals the exact lexicographically sorted complete solution set.
pub fn check_diophantine_box_q(
    spec: &DiophantineBoxSpec,
    solutions: &[Vec<i64>],
    witness: &DiophantineBoxWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    if spec.bounds.is_empty() || spec.constraints.is_empty() {
        return Err(CertError::ProblemConclusionMismatch);
    }
    if spec.bounds.len() > budget.max_degree || spec.constraints.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    if witness.solutions != solutions {
        return Err(CertError::ConclusionMismatch);
    }
    let arity = spec.bounds.len();
    check_sorted_tuples(solutions, arity)?;
    let card = compute_box_cardinality(&spec.bounds, effective_lattice_cap(budget))?;
    if witness.box_cardinality != card {
        return Err(CertError::ConclusionMismatch);
    }
    let mut parsed: Vec<(DiophConstraintKind, Vec<ExactMvTerm>)> =
        Vec::with_capacity(spec.constraints.len());
    for c in &spec.constraints {
        parsed.push((c.kind, parse_mv_poly(arity, &c.poly, budget)?));
    }
    let expected = enumerate_dioph_solutions(&spec.bounds, &parsed, budget.max_int_bits)?;
    if solutions != expected.as_slice() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn enumerate_dioph_solutions(
    bounds: &[IntBound],
    constraints: &[(DiophConstraintKind, Vec<ExactMvTerm>)],
    bits: u64,
) -> Result<Vec<Vec<i64>>, CertError> {
    let mut cur: Vec<i64> = bounds.iter().map(|b| b.lo).collect();
    let mut pt: Vec<ExactRat> = Vec::with_capacity(bounds.len());
    let mut expected: Vec<Vec<i64>> = Vec::new();
    loop {
        pt.clear();
        for &coord in &cur {
            pt.push(CertRat::from_int(coord).to_exact(bits)?);
        }
        let mut ok = true;
        for (kind, poly) in constraints {
            let val = mv_eval(poly, &pt, bits)?;
            if !check_dioph_sign(*kind, val.sign_i8()) {
                ok = false;
                break;
            }
        }
        if ok {
            expected.push(cur.clone());
        }
        if !advance_odometer(&mut cur, bounds) {
            break;
        }
    }
    Ok(expected)
}

enum ParsedIntPred {
    DivisibleBy(i64),
    NotDivisibleBy(i64),
    PolyRel(CertRelOp, Vec<ExactRat>),
    PolyEqZero(Vec<ExactRat>),
    And(Vec<Self>),
    Or(Vec<Self>),
}

fn parse_pred_clauses(
    clauses: &[IntPredicate],
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<Vec<ParsedIntPred>, CertError> {
    if clauses.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let mut out = Vec::with_capacity(clauses.len());
    for c in clauses {
        out.push(parse_int_pred(c, budget, depth + 1, nodes)?);
    }
    Ok(out)
}

fn parse_int_pred(
    pred: &IntPredicate,
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<ParsedIntPred, CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("expr_depth"));
    }
    *nodes += 1;
    if *nodes > budget.max_nodes {
        return Err(CertError::BudgetExceeded("expr_nodes"));
    }
    match pred {
        IntPredicate::DivisibleBy { divisor } if *divisor != 0 => {
            Ok(ParsedIntPred::DivisibleBy(*divisor))
        }
        IntPredicate::NotDivisibleBy { divisor } if *divisor != 0 => {
            Ok(ParsedIntPred::NotDivisibleBy(*divisor))
        }
        IntPredicate::DivisibleBy { .. } | IntPredicate::NotDivisibleBy { .. } => {
            Err(CertError::NonCanonicalWitness)
        }
        IntPredicate::PolyRel { rel, poly } => Ok(ParsedIntPred::PolyRel(
            *rel,
            decode_canonical_witness(poly, budget)?,
        )),
        IntPredicate::PolyEqZero { poly } => Ok(ParsedIntPred::PolyEqZero(
            decode_canonical_witness(poly, budget)?,
        )),
        IntPredicate::And { clauses } => Ok(ParsedIntPred::And(parse_pred_clauses(
            clauses, budget, depth, nodes,
        )?)),
        IntPredicate::Or { clauses } => Ok(ParsedIntPred::Or(parse_pred_clauses(
            clauses, budget, depth, nodes,
        )?)),
    }
}

fn eval_int_pred(
    pred: &ParsedIntPred,
    k: i64,
    k_rat: &ExactRat,
    bits: u64,
) -> Result<bool, CertError> {
    match pred {
        ParsedIntPred::DivisibleBy(d) => Ok(i128::from(k) % i128::from(*d) == 0),
        ParsedIntPred::NotDivisibleBy(d) => Ok(i128::from(k) % i128::from(*d) != 0),
        ParsedIntPred::PolyRel(rel, poly) => {
            Ok(sign_matches(*rel, poly_eval(poly, k_rat, bits)?.sign_i8()))
        }
        ParsedIntPred::PolyEqZero(poly) => Ok(poly_eval(poly, k_rat, bits)?.is_zero()),
        ParsedIntPred::And(clauses) => {
            for c in clauses {
                if !eval_int_pred(c, k, k_rat, bits)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        ParsedIntPred::Or(clauses) => {
            for c in clauses {
                if eval_int_pred(c, k, k_rat, bits)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }
}

/// Independently evaluates `spec.predicate` over every integer in `[lo, hi]` (capped at `<= 4096`)
/// and verifies exact equality with `claimed_total` and `claimed_count`.
pub fn check_cond_sum_q(
    spec: &CondSumSpec,
    claimed_total: &CertRat,
    claimed_count: u64,
    witness: &CondSumWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    if &witness.total != claimed_total || witness.match_count != claimed_count {
        return Err(CertError::ConclusionMismatch);
    }
    if spec.lo > spec.hi {
        return Err(CertError::NonCanonicalWitness);
    }
    let span = u128::try_from(i128::from(spec.hi) - i128::from(spec.lo) + 1)
        .map_err(|_| CertError::BudgetExceeded("cond_sum_range"))?;
    if span > u128::from(effective_lattice_cap(budget)) {
        return Err(CertError::BudgetExceeded("cond_sum_range"));
    }
    let bits = budget.max_int_bits;
    let target_total = claimed_total.to_exact(bits)?;
    let term_poly = decode_canonical_witness(&spec.term_poly, budget)?;
    let mut nodes = 0usize;
    let pred = parse_int_pred(&spec.predicate, budget, 0, &mut nodes)?;
    let mut acc = ExactRat::zero();
    let mut count = 0u64;
    for k_wide in i128::from(spec.lo)..=i128::from(spec.hi) {
        let k = i64::try_from(k_wide).map_err(|_| CertError::BudgetExceeded("cond_sum_range"))?;
        let k_rat = CertRat::from_int(k).to_exact(bits)?;
        if eval_int_pred(&pred, k, &k_rat, bits)? {
            count += 1;
            let term_val = poly_eval(&term_poly, &k_rat, bits)?;
            acc = acc.checked_add(&term_val, bits)?;
        }
    }
    if acc != target_total || count != claimed_count {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
