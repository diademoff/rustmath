//! Explicit, reviewed registry of real `math-core` solver gaps tracked as strict xfails.
//!
//! Coverage audits enforce all three directions:
//! - unmatched failure -> FAIL (unexpected regression)
//! - matched gap passes -> FAIL (unexpected pass; remove the fixed gap)
//! - matched gap hits 0 times -> FAIL (stale entry; narrow or remove)
//!
//! All M1-M3 gaps uncovered during Stages 2-3 have been fixed in `math-core` and drained;
//! the registry remains active (`&[]`) with unit tests covering all three xfail directions.

use core::fmt;

use crate::truth::BuiltCase;
use crate::types::GeneratedProblem;

/// One narrowly scoped known solver gap awaiting a dedicated `math-core` fix.
pub struct KnownSolverGap {
    /// Stable identifier reported in `--coverage` text and JSON.
    pub id: &'static str,
    /// Owning family identifier.
    pub family_id: &'static str,
    /// Deterministic failing witness `(local_seed, scale_bps)` exercised on every audit.
    pub witness: (u64, u32),
    /// Concise root-cause summary.
    pub summary: &'static str,
    /// Narrow predicate matching ONLY the broken input slice.
    pub matches: fn(&GeneratedProblem, &BuiltCase) -> bool,
}

impl fmt::Debug for KnownSolverGap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KnownSolverGap")
            .field("id", &self.id)
            .field("family_id", &self.family_id)
            .field("witness", &self.witness)
            .field("summary", &self.summary)
            .finish_non_exhaustive()
    }
}

/// Active reviewed `math-core` solver gaps (drained to empty once all M1-M3 gaps are fixed).
pub const KNOWN_SOLVER_GAPS: &[KnownSolverGap] = &[];

/// Returns the matching [`KnownSolverGap`] for `(problem, built)`, if any.
#[must_use]
pub fn match_known_gap(
    problem: &GeneratedProblem,
    built: &BuiltCase,
) -> Option<&'static KnownSolverGap> {
    KNOWN_SOLVER_GAPS
        .iter()
        .find(|gap| (gap.matches)(problem, built))
}

/// Evaluates three-way xfail accounting over a list of `(gap_id, passed)` outcomes.
#[must_use]
pub fn evaluate_xfail_outcomes(
    gaps: &[&'static str],
    outcomes: &[(Option<&'static str>, bool)],
) -> (usize, usize, Vec<&'static str>, Vec<&'static str>) {
    let mut unexpected_fails = 0usize;
    let mut xfail_hits = 0usize;
    let mut unexpected_passes = Vec::new();
    let mut hit_ids = std::collections::BTreeSet::new();
    for &(gap_id, ok) in outcomes {
        match (gap_id, ok) {
            (None, true) => {}
            (None, false) => unexpected_fails += 1,
            (Some(id), false) => {
                xfail_hits += 1;
                hit_ids.insert(id);
            }
            (Some(id), true) => {
                hit_ids.insert(id);
                unexpected_passes.push(id);
            }
        }
    }
    let stale: Vec<&'static str> = gaps
        .iter()
        .copied()
        .filter(|id| !hit_ids.contains(id))
        .collect();
    (unexpected_fails, xfail_hits, unexpected_passes, stale)
}

#[cfg(test)]
mod tests {
    use super::{KNOWN_SOLVER_GAPS, evaluate_xfail_outcomes};

    #[test]
    fn live_m1_m3_gap_list_is_drained() {
        assert!(KNOWN_SOLVER_GAPS.is_empty());
    }

    #[test]
    fn xfail_evaluator_enforces_all_three_directions() {
        let gaps = &["g1", "g2"];
        // g1 fails as expected, g2 passes unexpectedly, unmatched item fails unexpectedly.
        let (unexp_fail, hits, unexp_pass, stale) = evaluate_xfail_outcomes(
            gaps,
            &[(Some("g1"), false), (Some("g2"), true), (None, false)],
        );
        assert_eq!(unexp_fail, 1);
        assert_eq!(hits, 1);
        assert_eq!(unexp_pass, vec!["g2"]);
        assert!(stale.is_empty());

        // Stale gap g2 never observed.
        let (unexp_fail2, hits2, unexp_pass2, stale2) =
            evaluate_xfail_outcomes(gaps, &[(Some("g1"), false), (None, true)]);
        assert_eq!((unexp_fail2, hits2), (0, 1));
        assert!(unexp_pass2.is_empty());
        assert_eq!(stale2, vec!["g2"]);
    }
}
