//! Isolated Micro-TCB v1 proof-certificate checker.
//!
//! This crate intentionally has **zero** dependency on `math-core`, rules, or
//! any solver heuristic. Every accepted verdict is derived exclusively by
//! independent replay of bounded evidence against a caller-supplied [`Claim`].

#![forbid(unsafe_code)]

pub mod analysis_q;
mod area_sign;
pub mod calc_ext_q;
pub mod calc_q;
pub mod check;
pub mod complex_q;
pub mod conic_q;
pub mod decomp_q;
pub mod discrete_q;
pub mod eigen_q;
mod guards;
pub mod ineq_q;
mod json_guard;
#[cfg(kani)]
mod kani_proofs;
pub mod lean_export;
mod lean_export_ext;
mod lean_export_model;
mod lean_export_steps;
pub mod linear_q;
pub mod multivar_q;
pub mod ode_poly_q;
pub mod ode_sum_q;
pub mod param_q;
pub mod poly_deg_rem_q;
pub mod poly_gcd_q;
pub mod poly_q;
pub mod rat;
pub mod rat_interval;
mod school_algebra;
pub use school_algebra::{
    SchoolAbsolute, SchoolEquation, SchoolExponential, SchoolLogInequality, SchoolTrig,
};
mod routes_ext;
mod routes_ext2;
mod routes_ext3;
mod routes_v43;
mod routes_v43_ext;
pub mod row_limit_q;
pub mod schema;
pub mod schema_conclusion;
pub mod schema_types;
pub mod schema_types2;
pub mod schema_v43;
pub mod schema_v43_ext;
pub mod schema_witness;
pub mod series_q;
pub mod step_alg_q;
pub mod step_calc_q;
pub mod step_ext_q;
pub mod sym_exp_q;
pub mod v43_alg_q;
pub mod v43_dioph_sum_q;
pub mod v43_opt_area_q;
pub mod v43_param_q;
pub mod v43_real_cmp_q;
pub mod v43_trig_q;

pub use analysis_q::{check_func_feature_q, check_nonlinear_system_q, check_poly_area_split_q};
pub use calc_ext_q::{
    check_laplace_poly_q, check_taylor_poly_q, check_vec_cross3_q, check_vec_dot_q,
};
pub use calc_q::{check_poly_antideriv_q, check_poly_definite_q, check_poly_deriv_q};
pub use check::{CERT_VERSION, verify_certificate, verify_certificate_json};
pub use complex_q::check_complex_arith_q;
pub use conic_q::check_conic_q;
pub use decomp_q::{check_lu_decomp_q, check_nullspace_vec_q};
pub use discrete_q::{
    check_bezout_gcd_q, check_combinatorics_q, check_lcm_via_bezout_q, check_mod_inverse_q,
};
pub use eigen_q::check_matrix_eigen_q;
pub use ineq_q::check_poly_ineq_q;
pub use json_guard::reject_duplicate_json_keys;
pub use lean_export::export_certificate_lean;
pub use linear_q::check_linear_system_q;
pub use multivar_q::{check_gradient_q, check_implicit_deriv_q, check_trig_circle_q};
pub use ode_poly_q::check_ode_poly_q;
pub use ode_sum_q::{check_finite_sum_q, check_ode_system_q};
pub use param_q::check_parametric_linear_q;
pub use poly_deg_rem_q::{check_poly_deg_q, check_poly_rem_q};
pub use poly_gcd_q::check_poly_gcd_lcm_q;
pub use poly_q::{
    check_poly_div_q, check_poly_identity_q, check_poly_root_set_q, check_rational_cancel_q,
    normalize_poly_q,
};
pub use rat::{CertRat, ExactRat};
pub use rat_interval::ClosedRatInterval;
pub use row_limit_q::{check_matrix_row_step_q, check_rat_limit_finite_q, check_rat_limit_inf_q};
pub use schema::{
    AbsCellWitness, AbsPiecewiseSpec, AbsPiecewiseWitness, AbsWeightedTerm, BaseSet, BranchSpec,
    CertBound, CertComplex, CertComplexExpr, CertExpr, CertInterval, CertRelOp,
    CertificateEnvelope, Claim, CombOp, Completeness, Conclusion, CondSumSpec, CondSumWitness,
    ConicCoeffs, ConicFamily, DerivStepKind, DiophConstraint, DiophConstraintKind,
    DiophantineBoxSpec, DiophantineBoxWitness, EqStepOpSpec, FuncFeatureKind, ImplicationOpSpec,
    IneqStepOpSpec, InjectiveMapSpec, IntBound, IntPredicate, LogExpSubstKind, LogExpSubstSpec,
    LogExpSubstWitness, MvTerm, OptExtremumSpec, OptExtremumWitness, OptKind,
    ParamDegenerateOutcome, ParamExceptionalBranch, ParamQuantKind, ParamQuantifierSpec,
    ParamQuantifierWitness, PlanarAreaPiece, PlanarAreaSpec, PlanarAreaWitness, PolyOutcomeKind,
    PosCofactorWitness, RatLimitTarget, RatPowExpr, RealCompareOrder, RealCompareSpec,
    RealCompareWitness, RootFactor, RowOpSpec, SosTerm, SplitFactorWitness, TrigCircleOp,
    TrigIntervalKind, TrigIntervalSpec, TrigIntervalWitness, TrigWitnessPoint, Witness,
};
pub use series_q::check_geo_series_q;
pub use step_alg_q::{
    check_domain_filter_q, check_eq_step_q, check_ineq_step_q, check_injective_step_q,
    check_linear_sys_step_q, check_poly_outcome_q,
};
pub use step_calc_q::{
    check_deriv_step_q, check_ftc_bar_q, check_ibp_step_q, check_ode_step_q, check_usubst_step_q,
};
pub use step_ext_q::{
    check_implication_step_q, check_limit_lhopital_step_q, check_subst_roots_q,
    check_trig_cos_eq_q, check_trig_cos_ge_q,
};
pub use sym_exp_q::{CertSymExpExpr, CertSymExpFactor, CertSymExpTerm, check_sym_exp_identity_q};
pub use v43_alg_q::{check_abs_piecewise_q, check_log_exp_subst_q};
pub use v43_dioph_sum_q::{check_cond_sum_q, check_diophantine_box_q};
pub use v43_opt_area_q::{check_opt_extremum_q, check_planar_area_q};
pub use v43_param_q::check_param_quantifier_q;
pub use v43_real_cmp_q::check_real_compare_q;
pub use v43_trig_q::check_trig_interval_q;

/// Verification verdict returned only on full independent replay success.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Claim and witness passed every structural, canonicality, and mathematical check.
    Accepted,
}

/// Explicit resource limits enforced during certificate replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    /// Maximum AST recursion depth.
    pub max_depth: usize,
    /// Maximum AST nodes visited per expression.
    pub max_nodes: usize,
    /// Maximum polynomial degree permitted during expansion.
    pub max_degree: usize,
    /// Maximum nonnegative integer exponent in `Pow`.
    pub max_exponent: u32,
    /// Maximum bit length for numerator and denominator of intermediate rationals.
    pub max_int_bits: u64,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            max_depth: 64,
            max_nodes: 2_048,
            max_degree: 64,
            max_exponent: 32,
            max_int_bits: 4_096,
        }
    }
}

/// Fail-closed rejection reason from certificate validation or replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertError {
    /// Unsupported envelope version.
    UnsupportedVersion(u32),
    /// Duplicate key detected in raw JSON object.
    DuplicateKey,
    /// Malformed JSON, missing required field, or unknown tag/field.
    MalformedEnvelope(&'static str),
    /// Embedded claim differs structurally from the caller's expected claim.
    ClaimMismatch,
    /// Unbound variable occurred in the problem or conclusion.
    UnboundVariable(String),
    /// Noncanonical rational (non-positive denominator, unreduced fraction, or `0/k` with `k!=1`).
    NonCanonicalRational,
    /// Noncanonical witness (for example, trailing zeros such as `[0]`).
    NonCanonicalWitness,
    /// Expression operator outside the active route's allowed fragment.
    UnsupportedOperator,
    /// Base set outside the route's certified domain.
    UnsupportedBaseSet,
    /// Unexpected non-empty assumptions or domain restrictions on a pure identity route.
    UnexpectedSideConditions,
    /// Target variable count does not match the route.
    InvalidTargetArity,
    /// Problem statement does not match the claimed conclusion.
    ProblemConclusionMismatch,
    /// Witness route does not match the conclusion kind.
    RouteMismatch,
    /// Route is defined in the schema but not yet certified by an independent replay kernel.
    UnsupportedRoute,
    /// Replayed canonical polynomial disagrees with the witness or conclusion.
    ConclusionMismatch,
    /// Sound-only evidence cannot certify a `Complete` claim.
    CompletenessUnproved,
    /// A denominator exclusion was dropped from `domain_restrictions`.
    LostDomainExclusion,
    /// A parametric case split omits a zero or nonzero branch.
    IncompleteCasePartition,
    /// A resource limit was exhausted (no verdict, never acceptance).
    BudgetExceeded(&'static str),
}
