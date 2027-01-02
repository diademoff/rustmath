//! One-parameter real algebraic decomposition, degenerate-case classification,
//! and quantifier coverage (`cells`, `exists`, `forall`, `exists_unique`).
//!
//! Search runs in `math-algebra::parametric`; independent certification runs in
//! `math-cert::real::parametric`.
#![forbid(unsafe_code)]

use crate::{
    Budget, Error, Expr, Mode, Result, Session, Status, bind, latex,
    present::{self, Line},
    proof,
};
use math_algebra::parametric::{
    BezoutIdentity, BiPoly, FiberBoundary, FiberPlan, PairBezout, ParametricPlan,
    PolyDecomposition, plan_parametric,
};
use math_cert::real::{
    Location, State,
    parametric::{
        self, AlgebraicFiberWitness, BezoutWitness, BiPolyWire, Certificate, Decision, Degeneracy,
        FiberPoint, FiberSummary, FiberWitness, PairBezoutWitness, PolyDecomp, Quantifier, Report,
        Request, Witness,
    },
};
use serde::Serialize;

/// Canonical LaTeX claim bound by a parametric decomposition certificate.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ParametricStatement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub goal: &'static str,
    pub parameter: String,
    pub variable: String,
    pub quantifier: Quantifier,
    pub left: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
}

/// Rendered parameter cell with exact LaTeX region, fiber counts, and degeneracies.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ParametricCellView {
    pub region: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sample: Option<String>,
    pub admitted: bool,
    pub quantified: State,
    pub fiber: FiberSummary,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub degeneracies: Vec<Degeneracy>,
}

/// Checked parametric decomposition and quantifier projection over the parameter line.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ParametricConclusion {
    pub status: Status,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<&'static str>,
    pub decision: Decision,
    pub quantifier: Quantifier,
    pub domain: String,
    pub true_region: String,
    pub false_region: String,
    pub undefined_region: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<String>,
    pub cells: Vec<ParametricCellView>,
}

pub type CheckedParametric =
    proof::Replayed<ParametricStatement, ParametricConclusion, Certificate>;

impl Session {
    /// Decompose a rational predicate in `(parameter, variable)` into explicit
    /// parameter cells, degenerate critical points, and exact quantifier truth regions.
    pub fn decompose_parameter(
        &self,
        predicate: &str,
        parameter: &str,
        variable: &str,
        quantifier: Quantifier,
        b: &mut Budget,
    ) -> Result<CheckedParametric> {
        let expr = self.interpret(predicate, b)?;
        let (param_name, var_name) = self.parametric_symbols(parameter, variable, false, b)?;
        let request = self.parametric_request(&expr, param_name, var_name, quantifier, b)?;
        let mut exprs: Vec<&Expr> = Vec::with_capacity(1 + self.context.assumptions().len());
        exprs.push(&expr);
        for a in self.context.assumptions() {
            exprs.push(a);
        }
        let plan = plan_parametric(&exprs, &request.parameter, &request.variable, b)?;
        let witness = build_witness(plan, b)?;
        let report = replay_parametric(&request, None, &witness, b)?;
        let evidence = Certificate {
            version: parametric::VERSION,
            request,
            witness,
            report,
        };
        self.finish_parametric(&expr, evidence, b)
    }

    /// Independently replay a parametric decomposition certificate against a
    /// separately supplied LaTeX predicate, parameter, variable, quantifier, and premises.
    pub fn verify_parametric_certificate(
        &self,
        predicate: &str,
        parameter: &str,
        variable: &str,
        quantifier: Quantifier,
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedParametric> {
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let evidence = parametric::decode(json)?;
        let expr = self.parse(predicate, b)?;
        let (param_name, var_name) = self.parametric_symbols(parameter, variable, true, b)?;
        let expected = self.parametric_request(&expr, param_name, var_name, quantifier, b)?;
        replay_parametric(&expected, Some(&evidence), &evidence.witness, b)?;
        self.finish_parametric(&expr, evidence, b)
    }

    fn parametric_symbols(
        &self,
        parameter: &str,
        variable: &str,
        replay: bool,
        b: &mut Budget,
    ) -> Result<(String, String)> {
        let param = self.parse_symbol(parameter, replay, b)?;
        let var = self.parse_symbol(variable, replay, b)?;
        if param == var {
            return Err(Error::Invalid("parameter and variable must be distinct"));
        }
        Ok((param, var))
    }

    fn parse_symbol(&self, source: &str, replay: bool, b: &mut Budget) -> Result<String> {
        let expr = self.parse(source, b)?;
        let symbol = expr
            .term(expr.root())?
            .as_user()
            .ok_or(Error::Invalid("expected a single free symbol"))?;
        if !replay && self.context.binding(symbol).is_some() {
            return Err(Error::Invalid(
                "a bound name cannot be a parameter or variable",
            ));
        }
        Ok(symbol.to_owned())
    }

    fn parametric_request(
        &self,
        predicate: &Expr,
        parameter: String,
        variable: String,
        quantifier: Quantifier,
        b: &mut Budget,
    ) -> Result<Request> {
        if !bind::predicate(predicate) {
            return Err(Error::Invalid(
                "expected a predicate for parametric decomposition",
            ));
        }
        Ok(Request {
            mode: bind::mode(self),
            parameter,
            variable,
            quantifier,
            predicate: bind::program(predicate, b)?,
            assumptions: bind::assumptions(self, b)?,
        })
    }

    fn finish_parametric(
        &self,
        expr: &Expr,
        evidence: Certificate,
        b: &mut Budget,
    ) -> Result<CheckedParametric> {
        let req = &evidence.request;
        let statement = ParametricStatement {
            mode: req.mode,
            goal: "parametric",
            parameter: Self::target_latex(&req.parameter, b)?,
            variable: Self::target_latex(&req.variable, b)?,
            quantifier: req.quantifier,
            left: latex(expr, b)?,
            assumptions: self.premises_latex(b)?,
        };
        let conclusion = present_parametric(&evidence, b)?;
        b.check()?;
        Ok(CheckedParametric::from_replay(
            statement, conclusion, evidence,
        ))
    }
}

fn replay_parametric(
    expected: &Request,
    proof: Option<&Certificate>,
    witness: &Witness,
    b: &mut Budget,
) -> Result<Report> {
    let host = b.limits();
    proof::metered(b, |mut limits, charge| {
        limits.operations = host.operations;
        limits.bytes = host.bytes;
        if let Some(cert) = proof {
            parametric::verify_with(expected, cert, limits, charge)
        } else {
            parametric::replay_with(expected, witness, limits, charge)
        }
    })
}

fn bipoly_wire(p: &BiPoly, b: &mut Budget) -> Result<BiPolyWire> {
    b.reserve(p.coeffs().len().saturating_mul(size_of::<Vec<String>>()))?;
    p.coeffs()
        .iter()
        .map(|c| bind::coefficients(c.coefficients(), b))
        .collect()
}

fn bezout_wire(id: &BezoutIdentity, b: &mut Budget) -> Result<BezoutWitness> {
    Ok(BezoutWitness {
        u: bipoly_wire(&id.u, b)?,
        v: bipoly_wire(&id.v, b)?,
        r: bind::coefficients(id.r.coefficients(), b)?,
    })
}

fn decomp_wire(d: PolyDecomposition, b: &mut Budget) -> Result<PolyDecomp> {
    Ok(PolyDecomp {
        poly: bipoly_wire(&d.original, b)?,
        content: bind::coefficients(d.content.coefficients(), b)?,
        powers: d.powers,
    })
}

fn pair_bezout_wire(p: PairBezout, b: &mut Budget) -> Result<PairBezoutWitness> {
    Ok(PairBezoutWitness {
        left: p.left,
        right: p.right,
        identity: bezout_wire(&p.identity, b)?,
    })
}

fn build_witness(plan: ParametricPlan, b: &mut Budget) -> Result<Witness> {
    let parameter_line = bind::witness(plan.parameter_line, b)?;
    let factors = plan
        .projection
        .factors
        .iter()
        .map(|f| bipoly_wire(f, b))
        .collect::<Result<Vec<_>>>()?;
    let decompositions = plan
        .projection
        .decompositions
        .into_iter()
        .map(|d| decomp_wire(d, b))
        .collect::<Result<Vec<_>>>()?;
    let self_bezouts = plan
        .projection
        .self_bezouts
        .into_iter()
        .map(|(i, id)| Ok((i, bezout_wire(&id, b)?)))
        .collect::<Result<Vec<_>>>()?;
    let pair_bezouts = plan
        .projection
        .pair_bezouts
        .into_iter()
        .map(|p| pair_bezout_wire(p, b))
        .collect::<Result<Vec<_>>>()?;
    let fibers = plan
        .fibers
        .into_iter()
        .map(|f| build_fiber_witness(f, b))
        .collect::<Result<Vec<_>>>()?;
    Ok(Witness {
        parameter_line,
        factors,
        decompositions,
        self_bezouts,
        pair_bezouts,
        fibers,
    })
}

fn build_fiber_witness(plan: FiberPlan, b: &mut Budget) -> Result<FiberWitness> {
    match plan {
        FiberPlan::Rational(part) => Ok(FiberWitness::Rational(bind::witness(part, b)?)),
        FiberPlan::Algebraic(alg) => {
            let cover = bipoly_wire(&alg.cover, b)?;
            b.reserve(alg.roots.len().saturating_mul(size_of::<FiberPoint>()))?;
            let points = alg
                .roots
                .into_iter()
                .map(|r| {
                    b.work(1)?;
                    Ok(match r {
                        FiberBoundary::Exact(q) => FiberPoint::Rational {
                            value: q.to_string(),
                        },
                        FiberBoundary::Isolated { lower, upper } => FiberPoint::Isolated {
                            lower: lower.to_string(),
                            upper: upper.to_string(),
                        },
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(FiberWitness::Algebraic(AlgebraicFiberWitness {
                cover,
                points,
            }))
        }
    }
}

fn present_parametric(cert: &Certificate, b: &mut Budget) -> Result<ParametricConclusion> {
    let report = &cert.report;
    let line = Line::render(&report.cells, &cert.witness.parameter_line.points, b)?;
    let (status, reason) = match report.decision {
        Decision::InconsistentAssumptions => (Status::Unknown, Some("inconsistent_assumptions")),
        _ => (Status::Certified, None),
    };
    let domain = line.region(|_, c| c.admitted, b)?;
    let true_region = line.region(|_, c| c.admitted && c.quantified == State::True, b)?;
    let false_region = line.region(|_, c| c.admitted && c.quantified == State::False, b)?;
    let undefined_region = line.region(|_, c| c.admitted && c.quantified == State::Undefined, b)?;
    let counterexample = report
        .counterexample_cell
        .map(|idx| render_counterexample(&line, idx, b))
        .transpose()?;
    let mut cells = Vec::with_capacity(report.cells.len());
    for (idx, cell) in report.cells.iter().enumerate() {
        let region = line.region(|i, _| i == idx, b)?;
        let sample = match &cell.location {
            Location::Interior { sample } => Some(present::rational(sample)),
            Location::Boundary { .. } => None,
        };
        cells.push(ParametricCellView {
            region,
            sample,
            admitted: cell.admitted,
            quantified: cell.quantified,
            fiber: cell.fiber.clone(),
            degeneracies: cell.degeneracies.clone(),
        });
    }
    Ok(ParametricConclusion {
        status,
        reason,
        decision: report.decision,
        quantifier: cert.request.quantifier,
        domain,
        true_region,
        false_region,
        undefined_region,
        counterexample,
        cells,
    })
}

fn render_counterexample(
    line: &Line<'_, math_cert::real::parametric::ParamCell>,
    idx: usize,
    b: &mut Budget,
) -> Result<String> {
    let cell = line
        .cells
        .get(idx)
        .ok_or(Error::Invariant("bad parametric counterexample index"))?;
    let point = match &cell.location {
        Location::Interior { sample } => present::rational(sample),
        Location::Boundary { index } => line.points[*index].clone(),
    };
    b.output(point.len())?;
    Ok(point)
}
