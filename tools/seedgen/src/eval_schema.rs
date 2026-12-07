//! Closed schema for the Steps-First real-world QA corpus.
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum CaseStatus {
    Active,
    Xfail,
    OutOfScope,
}
macro_rules! selector {
    ($name:ident { $($variant:ident => $slug:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($variant),+ }
        impl $name {
            pub const ALL: &'static [Self] = &[$(Self::$variant),+];
            #[must_use]
            pub const fn as_str(self) -> &'static str {
                match self { $(Self::$variant => $slug),+ }
            }
            #[must_use]
            pub fn parse(value: &str) -> Option<Self> {
                match value { $($slug => Some(Self::$variant),)+ _ => None }
            }
        }
        impl TryFrom<&str> for $name {
            type Error = String;
            fn try_from(value: &str) -> Result<Self, Self::Error> {
                Self::parse(value).ok_or_else(|| format!("unknown selector '{value}'"))
            }
        }
        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let value = String::deserialize(deserializer)?;
                Self::try_from(value.as_str()).map_err(D::Error::custom)
            }
        }
    };
}
selector!(DetailSelector {
    Calculations => "calculations",
    CalculationsPolyCoeff => "calculations:poly_coeff",
    CalculationsVietaSum => "calculations:vieta_sum",
    CalculationsVietaProduct => "calculations:vieta_product",
    CalculationsSubExpr => "calculations:sub_expr",
    CalculationsFactorSplit => "calculations:factor_split",
    CalculationsIntegralSplit => "calculations:integral_split",
    CalculationsQuotientSplit => "calculations:quotient_split",
    CalculationsExprChain => "calculations:expr_chain",
    CalculationsDeriv => "calculations:deriv",
    CalculationsAntideriv => "calculations:antideriv",
    CalculationsLimit => "calculations:limit",
    CalculationsIndeterminate => "calculations:indeterminate",
    CalculationsDet => "calculations:det",
    DomainGuards => "domain_guards",
    RootChecks => "root_checks",
    SignChart => "sign_chart",
    CaseSplitZeroProduct => "case_split:zero_product",
    CaseSplitAbsSplit => "case_split:abs_split",
    CaseSplitPiecewiseIntervals => "case_split:piecewise_intervals",
    CaseSplitParametricTree => "case_split:parametric_tree",
    SubProofFactorBranch => "sub_proof:factor_branch",
    SubProofReducedEquation => "sub_proof:reduced_equation",
    SubProofHigherOrderDeriv => "sub_proof:higher_order_deriv",
    SubProofIntegralRemainder => "sub_proof:integral_remainder",
    SubProofDefinitePrimitive => "sub_proof:definite_primitive",
    SubProofPartialFracSystem => "sub_proof:partial_frac_system",
    SubProofSystemEliminated => "sub_proof:system_eliminated",
    SubProofSystemMatrixInv => "sub_proof:system_matrix_inv",
    SubProofOdeCharPoly => "sub_proof:ode_char_poly",
    SubProofOdeIvp => "sub_proof:ode_ivp",
    SubProofEigenCharPoly => "sub_proof:eigen_char_poly",
    SubProofSeriesTestLimit => "sub_proof:series_test_limit",
});
selector!(ObligationSelector {
    RootIsolation => "root_isolation",
    NoSolutionProof => "no_solution_proof",
    IdentityProof => "identity_proof",
    EqScale => "eq_scale",
    DomainFilter => "domain_filter",
    IntervalSignProof => "interval_sign_proof",
    SystemSubstitution => "system_substitution",
    MatrixStepAugmentIdentity => "matrix_step:augment_identity",
    MatrixStepAugmentSystem => "matrix_step:augment_system",
    MatrixStepRowOp => "matrix_step:row_op",
    MatrixStepExtractSystem => "matrix_step:extract_system",
    TrigIdentity => "trig_identity",
    DerivStep => "deriv_step",
    FtcEvalBar => "ftc_eval_bar",
    AntiderivativeBackSubst => "antiderivative_back_subst",
    SumStep => "sum_step",
    IntegralStep => "integral_step",
    IntegralStepForward => "integral_step:forward",
    IntegralStepBackward => "integral_step:backward",
    LimitStepAlgebraic => "limit_step:algebraic",
    LimitStepLhopital => "limit_step:lhopital",
    LimitStepSubst => "limit_step:subst",
    LimitStepExpLogLift => "limit_step:exp_log_lift",
    OdeStepAlgebraic => "ode_step:algebraic",
    OdeStepIntegratingFactor => "ode_step:integrating_factor",
    OdeStepSeparate => "ode_step:separate",
    OdeStepIntegrateBothSides => "ode_step:integrate_both_sides",
    OdeStepExpLift => "ode_step:exp_lift",
    OdeStepCharPolyHomogeneous => "ode_step:char_poly_homogeneous",
    OdeStepSuperposition => "ode_step:superposition",
    OdeCheckParticular => "ode_check:particular",
});
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ConfidenceSpec {
    Proved,
    Numeric,
}
impl ConfidenceSpec {
    #[must_use]
    pub const fn rank(self) -> u8 {
        match self {
            Self::Numeric => 1,
            Self::Proved => 2,
        }
    }
}
fn default_max_steps() -> usize {
    128
}
fn default_confidence() -> ConfidenceSpec {
    ConfidenceSpec::Proved
}
fn default_oracle_check() -> bool {
    true
}
#[derive(Clone, Debug, Deserialize)]
pub struct MethodStepRubric {
    #[serde(default)]
    pub min_steps: usize,
    #[serde(default = "default_max_steps")]
    pub max_steps: usize,
    #[serde(default = "default_confidence")]
    pub min_confidence: ConfidenceSpec,
    #[serde(default)]
    pub required_details: Vec<DetailSelector>,
    #[serde(default)]
    pub required_obligations: Vec<ObligationSelector>,
}
#[derive(Clone, Debug, Deserialize)]
pub struct StepRubric {
    #[serde(default)]
    pub min_steps: usize,
    #[serde(default = "default_max_steps")]
    pub max_steps: usize,
    #[serde(default)]
    pub required_details: Vec<DetailSelector>,
    #[serde(default)]
    pub required_obligations: Vec<ObligationSelector>,
}
impl Default for StepRubric {
    fn default() -> Self {
        Self {
            min_steps: 0,
            max_steps: default_max_steps(),
            required_details: Vec::new(),
            required_obligations: Vec::new(),
        }
    }
}
#[derive(Clone, Debug, Deserialize)]
pub struct RealWorldCase {
    pub id: String,
    pub subtopic_id: String,
    pub target_stage: StageVersion,
    pub status: CaseStatus,
    pub input: String,
    #[serde(default)]
    pub description: String,
    #[serde(default)]
    pub target_var: Option<String>,
    #[serde(default)]
    pub system_vars: Option<Vec<String>>,
    #[serde(default)]
    pub area_mode: bool,
    #[serde(default)]
    pub deriv_order: Option<u8>,
    #[serde(default)]
    pub allow_complex: bool,
    #[serde(default)]
    pub analysis_mode: Option<String>,
    #[serde(default)]
    pub method: Option<String>,
    #[serde(default)]
    pub expected_reject: Option<String>,
    #[serde(default = "default_oracle_check")]
    pub oracle_check: bool,
    #[serde(default)]
    pub preview_only: bool,
    #[serde(default)]
    pub rubric: StepRubric,
    #[serde(default)]
    pub primary_methods: Vec<String>,
    #[serde(default)]
    pub required_alternatives: Vec<String>,
    #[serde(default)]
    pub method_rubrics: BTreeMap<String, MethodStepRubric>,
}
#[derive(Clone, Debug, Deserialize)]
pub struct RealWorldCorpus {
    pub cases: Vec<RealWorldCase>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageVersion {
    Concrete(u32, u32, u32),
    FuturePlus(u32, u32),
}
impl StageVersion {
    /// # Errors
    /// Returns a message for any malformed or non-numeric stage string.
    pub fn parse(text: &str) -> Result<Self, String> {
        let body = text
            .strip_prefix('v')
            .ok_or_else(|| format!("invalid stage '{text}'"))?;
        if let Some(base) = body.strip_suffix('+') {
            let (major, minor) = parse_pair(base, text)?;
            return Ok(Self::FuturePlus(major, minor));
        }
        let parts: Vec<&str> = body.split('.').collect();
        if parts.len() != 3 {
            return Err(format!("invalid stage '{text}'"));
        }
        Ok(Self::Concrete(
            parse_num(parts[0], text)?,
            parse_num(parts[1], text)?,
            parse_num(parts[2], text)?,
        ))
    }
}
fn parse_pair(base: &str, text: &str) -> Result<(u32, u32), String> {
    let parts: Vec<&str> = base.split('.').collect();
    if parts.len() != 2 {
        return Err(format!("invalid future stage '{text}'"));
    }
    Ok((parse_num(parts[0], text)?, parse_num(parts[1], text)?))
}
fn parse_num(part: &str, text: &str) -> Result<u32, String> {
    part.parse::<u32>()
        .map_err(|_| format!("invalid numeric stage component in '{text}'"))
}
impl fmt::Display for StageVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Concrete(major, minor, patch) => write!(f, "v{major}.{minor}.{patch}"),
            Self::FuturePlus(major, minor) => write!(f, "v{major}.{minor}+"),
        }
    }
}
impl Ord for StageVersion {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Concrete(a, b, c), Self::Concrete(d, e, f)) => (a, b, c).cmp(&(d, e, f)),
            (Self::Concrete(..), Self::FuturePlus(..)) => Ordering::Less,
            (Self::FuturePlus(..), Self::Concrete(..)) => Ordering::Greater,
            (Self::FuturePlus(a, b), Self::FuturePlus(c, d)) => (a, b).cmp(&(c, d)),
        }
    }
}
impl PartialOrd for StageVersion {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl<'de> Deserialize<'de> for StageVersion {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = String::deserialize(deserializer)?;
        Self::parse(&value).map_err(D::Error::custom)
    }
}

#[cfg(test)]
#[allow(clippy::expect_used)]
mod witness_tests {
    use super::{DetailSelector, ObligationSelector};
    use crate::eval_witnesses::{detail_present, obligation_present};
    use math_core::ast::{Expr, MethodId, Opts, RelOp};

    fn quadratic() -> Expr {
        let lhs = Expr::add(vec![
            Expr::pow(Expr::sym("x"), Expr::int(2)),
            Expr::mul(vec![Expr::int(-5), Expr::sym("x")]),
            Expr::int(6),
        ]);
        Expr::rel(RelOp::Eq, lhs, Expr::int(0))
    }

    #[test]
    fn solved_details_and_obligations_are_visible() {
        let problem = quadratic();
        let factoring = math_core::solve(&problem, &Opts::new()).expect("factoring solve");
        assert!(detail_present(
            &factoring.steps,
            &factoring.answer,
            DetailSelector::CaseSplitZeroProduct
        ));
        assert!(detail_present(
            &factoring.steps,
            &factoring.answer,
            DetailSelector::SubProofFactorBranch
        ));
        assert!(obligation_present(
            &factoring.steps,
            &factoring.answer,
            ObligationSelector::RootIsolation
        ));
        let formula_opts = Opts::new().with_method(MethodId::QuadraticFormula);
        let formula = math_core::solve(&problem, &formula_opts).expect("formula solve");
        assert!(detail_present(
            &formula.steps,
            &formula.answer,
            DetailSelector::CalculationsPolyCoeff
        ));
    }
}
