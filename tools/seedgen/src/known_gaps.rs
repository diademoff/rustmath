//! Explicit, reviewed registry of real `math-core` solver gaps tracked as strict xfails.
//!
//! Coverage audits enforce all three directions:
//! - unmatched failure -> FAIL (unexpected regression)
//! - matched gap passes -> FAIL (unexpected pass; remove the fixed gap)
//! - matched gap hits 0 times -> FAIL (stale entry; narrow or remove)

use core::fmt;

use crate::truth::{BuiltCase, ExpectedOutcome};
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

/// Active reviewed `math-core` solver gaps (target: drain to `&[]` before Stage 4 sign-off).
pub const KNOWN_SOLVER_GAPS: &[KnownSolverGap] = &[
    KnownSolverGap {
        id: "powers_logs_log_domain_guard",
        family_id: "m2_powers_logs",
        witness: (1, 5_000),
        summary: "symbolic log(scale*(x^2+c), b) returns VerificationFailed(MissingDomainGuard)",
        matches: |p, _| p.family_id == "m2_powers_logs" && p.protocol.starts_with("{log({"),
    },
    KnownSolverGap {
        id: "radical_linear_rhs_nosol",
        family_id: "m2_eq_radical",
        witness: (8, 0),
        summary: "root2(x+k)=x+m with 4k-4m+1<0 returns VerificationFailed(NoSolutionUnproved)",
        matches: |p, b| {
            p.family_id == "m2_eq_radical"
                && b.expected == ExpectedOutcome::NoSolution
                && b.notes == Some("extraneous-root")
        },
    },
    KnownSolverGap {
        id: "exp_linear_arg_verify",
        family_id: "m2_eq_exp_ext",
        witness: (1, 666),
        summary: "e^(a*x+b)=k with a!=1 or b!=0 fails domain filter (ExtraneousRootKept)",
        matches: |p, _| p.family_id == "m2_eq_exp_ext" && p.protocol.starts_with("{\\e^("),
    },
    KnownSolverGap {
        id: "limit_scaled_euler",
        family_id: "m3_limit_inf_pole",
        witness: (13, 0),
        summary: "lim(inf, k*(1+a/x)^x) with k>=2 returns Unsupported (power_infinity expects bare Pow)",
        matches: |p, _| p.family_id == "m3_limit_inf_pole" && p.protocol.contains("*(1+frac("),
    },
    KnownSolverGap {
        id: "limit_euler_sequence_tol",
        family_id: "m3_limit_inf_pole",
        witness: (6, 0),
        summary: "lim(inf, (1+a/x)^x) with a>=5 fails numeric limit verifier tolerance at x=1e4",
        matches: |p, _| {
            p.family_id == "m3_limit_inf_pole"
                && !p.protocol.contains("*(1+frac(")
                && extract_euler_arg(&p.protocol).is_some_and(|a| a >= 5)
        },
    },
    KnownSolverGap {
        id: "improper_power_large_coeff",
        family_id: "m3_int_improper",
        witness: (0, 10_000),
        summary: "integral_def(lo, inf, a/x^2) with a>=21 fails endpoint sequence spread at x=1e4",
        matches: |p, _| {
            p.family_id == "m3_int_improper"
                && p.protocol.contains("^2}")
                && extract_frac_numerator(&p.protocol).is_some_and(|n| n >= 21)
        },
    },
    KnownSolverGap {
        id: "improper_exp_cancel_shift",
        family_id: "m3_int_improper",
        witness: (32, 5_000),
        summary: "integral_def(0, inf, k*e^(-a*x)) fails 0+ sequence spread when +1 shift cancels k/a",
        matches: |p, _| p.family_id == "m3_int_improper" && is_improper_exp_cancel(&p.protocol),
    },
    KnownSolverGap {
        id: "area_trig_multi_cusp_quad",
        family_id: "m3_area_signed_irrat",
        witness: (16, 8_421),
        summary: "area of k*sin/cos(2x) on [0, 3*pi] with k>=6 exceeds single-interval quadrature tolerance across 6 cusps",
        matches: |p, _| {
            p.family_id == "m3_area_signed_irrat"
                && p.protocol.contains("{3*pi}")
                && extract_trig_amp(&p.protocol).is_some_and(|k| k >= 6)
        },
    },
];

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

/// Extracts an unsigned integer numerator from `frac({<digits>},` inside `protocol`.
fn extract_frac_numerator(protocol: &str) -> Option<i64> {
    let rest = protocol.split_once("frac({")?.1;
    let num_str = rest.split_once("},")?.0;
    num_str.parse::<i64>().ok()
}

/// Extracts `a` from `(1+frac({a},{v}))^v` inside an Euler-limit protocol string.
fn extract_euler_arg(protocol: &str) -> Option<i64> {
    let rest = protocol.split_once("(1+frac({")?.1;
    let num_str = rest.split_once("},")?.0;
    num_str.parse::<i64>().ok()
}

/// Checks whether `k*e^(-a*v)` on `[0, inf)` violates `classify_seq` at `0+` under the `+1` shift.
fn is_improper_exp_cancel(protocol: &str) -> bool {
    let Some((k, a)) = extract_improper_exp_params(protocol) else {
        return false;
    };
    let ratio = k as f64 / a as f64;
    let last = 1.0 - ratio * (-(a as f64) * 1e-6).exp();
    let prev2 = 1.0 - ratio * (-(a as f64) * 1e-4).exp();
    (last - prev2).abs() > 1e-3 * (1.0 + last.abs())
}

/// Extracts `(k, a)` from `{k*\e^(-a*v)}` or `{\e^(-a*v)}` inside an improper integral protocol.
fn extract_improper_exp_params(protocol: &str) -> Option<(i64, i64)> {
    let (before_exp, after_exp) = protocol.split_once("\\e^(-")?;
    let k = match before_exp.strip_suffix('*') {
        Some(prefix) => prefix.rsplit('{').next()?.parse::<i64>().ok()?,
        None => 1,
    };
    let a = after_exp
        .split_once('*')
        .map(|(digits, _)| digits)
        .unwrap_or("1")
        .parse::<i64>()
        .ok()?;
    Some((k, a))
}

/// Extracts integer amplitude `k` from `{k*sin(` or `{k*cos(` inside a trig area protocol.
fn extract_trig_amp(protocol: &str) -> Option<i64> {
    let prefix = protocol
        .split_once("*sin(")
        .or_else(|| protocol.split_once("*cos("))?
        .0;
    prefix.rsplit('{').next()?.parse::<i64>().ok()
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
    use super::{
        evaluate_xfail_outcomes, extract_euler_arg, extract_frac_numerator,
        extract_improper_exp_params, extract_trig_amp, is_improper_exp_cancel,
    };

    #[test]
    fn extractors_parse_targeted_forms_only() {
        assert_eq!(
            extract_frac_numerator("{integral_def({1},{inf},{frac({21},{x^2})},{x})}"),
            Some(21)
        );
        assert_eq!(extract_frac_numerator("{frac({x+1},{x-1})}"), None);
        assert_eq!(
            extract_euler_arg("{lim({x},{inf},{(1+frac({7},{x}))^x})}"),
            Some(7)
        );
        assert_eq!(
            extract_improper_exp_params("{integral_def({0},{inf},{14*\\e^(-16*x)},{x})}"),
            Some((14, 16))
        );
        assert!(is_improper_exp_cancel(
            "{integral_def({0},{inf},{14*\\e^(-16*x)},{x})}"
        ));
        assert!(!is_improper_exp_cancel(
            "{integral_def({0},{inf},{5*\\e^(-16*x)},{x})}"
        ));
        assert_eq!(
            extract_trig_amp("{integral_def({0},{3*pi},{14*cos({2*x})},{x})}"),
            Some(14)
        );
        assert_eq!(
            extract_trig_amp("{integral_def({0},{3*pi},{cos({2*x})},{x})}"),
            None
        );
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
