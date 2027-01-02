//! Standalone concrete Lean 4 theorems over linearly ordered fields.
//! This producer is outside the checker. A caller must still check the
//! generated declaration with Lean and inspect its independent statement.

mod form;
mod linear;
mod sets;

use crate::{Budget, Certificate, Checked, Error, Goal, Order, Result, State};
use form::{Form, Hints, and, charge};
use math_cert::real::{Decision, Point};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LeanProposition {
    SolutionSet,
    SignSets,
    Comparison,
    Counterexample,
    LinearSystem,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct LeanExport {
    pub theorem: &'static str,
    pub proposition: LeanProposition,
    pub scope: &'static str,
    pub source: String,
}

pub(super) const INTRO: &str = "import Std\nopen Std Lean.Grind\nset_option autoImplicit false\nset_option maxHeartbeats 600000\n\ntheorem rustmath_result {R : Type} [Field R] [LE R] [LT R]\n    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :\n";
const INTRO_CLASSICAL: &str = "import Std\nopen Std Lean.Grind\nset_option autoImplicit false\nset_option maxHeartbeats 600000\n\nopen Classical in\ntheorem rustmath_result {R : Type} [Field R] [LE R] [LT R]\n    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :\n";

fn comparison(goal: Goal, left: &Form, right: &Form) -> Result<String> {
    let both = and(&left.domain()?, &right.domain()?);
    match (goal, left, right) {
        (Goal::Strict, Form::Value(l), Form::Value(r)) => Ok(format!(
            "(({} ↔ {}) ∧ ({both} → {} = {}))",
            l.defined, r.defined, l.term, r.term
        )),
        (Goal::Common, Form::Value(l), Form::Value(r)) => {
            Ok(format!("({both} → {} = {})", l.term, r.term))
        }
        (goal, Form::Predicate(a), Form::Predicate(d)) => {
            let yes = format!("({} ↔ {})", a.yes, d.yes);
            Ok(match goal {
                Goal::Strict => and(&yes, &format!("({} ↔ {})", a.no, d.no)),
                Goal::Common => format!("({both} → {yes})"),
                Goal::Solutions => yes,
                Goal::Implies => format!("({} → {})", a.yes, d.yes),
                _ => {
                    return Err(Error::Unsupported(
                        "no Lean predicate comparison for this goal",
                    ));
                }
            })
        }
        _ => Err(Error::Unsupported("no Lean comparison for this goal")),
    }
}

fn sets(
    c: &Certificate,
    admitted: &str,
    input: &Form,
    b: &mut Budget,
) -> Result<(LeanProposition, String)> {
    let domain = and(admitted, &input.domain()?);
    let known = sets::set(c, |cell| cell.left.is_defined(), b)?;
    let mut statement = format!("({domain} ↔ {known})");
    let kind = match (c.request.goal, input) {
        (Goal::Solve, Form::Predicate(predicate)) => {
            let yes = and(admitted, &predicate.yes);
            let answer = sets::set(c, |cell| cell.left == State::True, b)?;
            statement = and(&statement, &format!("({yes} ↔ {answer})"));
            LeanProposition::SolutionSet
        }
        (Goal::Sign, Form::Value(value)) => {
            for (sign, relation) in [
                (Order::Negative, "<"),
                (Order::Zero, "="),
                (Order::Positive, ">"),
            ] {
                let piece = sets::set(c, |cell| cell.order == sign, b)?;
                let claim = and(&domain, &format!("({} {relation} 0)", value.term));
                statement = and(&statement, &format!("({claim} ↔ {piece})"));
            }
            LeanProposition::SignSets
        }
        _ => return Err(Error::Invariant("unexpected input in real-line table")),
    };
    Ok((kind, statement))
}

struct Question {
    premises: String,
    inputs: Vec<Form>,
    hints: Hints,
}

impl Question {
    fn bind(c: &Certificate, b: &mut Budget) -> Result<Self> {
        if c.request.goal == Goal::Derivative {
            return Err(Error::Unsupported(
                "formal derivative semantics are outside this Lean route",
            ));
        }
        let mut hints = Hints::default();
        let mut premises = String::from("True");
        for program in &c.request.assumptions {
            let Form::Predicate(p) = Form::read(program, &mut hints, b)? else {
                return Err(Error::Invariant("expected checked predicate"));
            };
            premises = and(&premises, &p.yes);
            charge(premises.len(), b)?;
        }
        let inputs = c
            .request
            .inputs
            .iter()
            .map(|p| Form::read(p, &mut hints, b))
            .collect::<Result<Vec<_>>>()?;
        for point in &c.witness.points {
            if let Point::Rational { value } = point
                && value.contains('/')
            {
                hints.cut(&sets::endpoint(point, b)?);
            }
        }
        // Useful for quadratic sign splits. This adds only unconditional
        // ordered-ring laws, even if the endpoints were chosen incorrectly.
        if let [a @ Point::Rational { .. }, d @ Point::Rational { .. }] =
            c.witness.points.as_slice()
            && matches!(c.request.goal, Goal::Solve | Goal::Sign)
        {
            hints.product(
                &format!("(x - {})", sets::endpoint(a, b)?),
                &format!("(x - {})", sets::endpoint(d, b)?),
            );
        }
        Ok(Self {
            premises,
            inputs,
            hints,
        })
    }

    fn result(&self, c: &Certificate, b: &mut Budget) -> Result<(LeanProposition, String, String)> {
        let admitted = &self.premises;
        let (kind, claim) = match self.inputs.as_slice() {
            [one] => sets(c, admitted, one, b)?,
            [left, right] => {
                let comparison = comparison(c.request.goal, left, right)?;
                (
                    LeanProposition::Comparison,
                    format!("({admitted} → {comparison})"),
                )
            }
            _ => return Err(Error::Invariant("wrong number of checked operands")),
        };
        match c.report.decision {
            Decision::Counterexample { cell } => {
                let point = sets::sample(c, cell, b)?;
                let binder = if claim.contains('x') { "x" } else { "_x" };
                // On an overlap, discharge admission and both domains at
                // the witness before contradicting equality. A quantified
                // comparison can hide a disjunction inside the premise.
                let apply = if c.request.goal == Goal::Common {
                    "  intro h\n  have atPoint := h (by grind) (by grind)\n"
                } else {
                    ""
                };
                Ok((
                    LeanProposition::Counterexample,
                    format!("∃ {binder} : R, ¬ {claim}"),
                    format!("  refine ⟨{point}, ?_⟩\n{apply}  grind\n"),
                ))
            }
            Decision::Established => {
                let binder = if claim.contains('x') { "x" } else { "_x" };
                let mut statement = format!("∀ {binder} : R, {claim}");
                let mut proof = String::new();
                if c.request.goal == Goal::Common {
                    let i = c
                        .report
                        .cells
                        .iter()
                        .position(|v| v.admitted && v.left.is_defined() && v.right.is_defined())
                        .ok_or(Error::Invariant("missing common point"))?;
                    let sample = sets::sample(c, i, b)?;
                    let both = and(&self.inputs[0].domain()?, &self.inputs[1].domain()?);
                    let common = and(admitted, &both);
                    let name = if common.contains('x') { "x" } else { "_x" };
                    statement = format!("(∃ {name} : R, {common}) ∧ ({statement})");
                    proof += &format!("  refine ⟨⟨{sample}, by grind⟩, ?_⟩\n");
                }
                proof += "  intro x\n";
                proof += &self.hints.script(b)?;
                Ok((kind, statement, proof))
            }
            _ => Err(Error::Unsupported("an unresolved claim has no Lean export")),
        }
    }
}

impl Checked {
    /// Generate a standalone proof candidate for the independently replayed
    /// mathematical claim. No Lean process runs during export.
    pub fn export_lean(&self, b: &mut Budget) -> Result<LeanExport> {
        b.check()?;
        let c = self.certificate();
        let question = Question::bind(c, b)?;
        let (proposition, statement, proof) = question.result(c, b)?;
        charge(statement.len(), b)?;
        let intro = if question.hints.uses_abs() {
            INTRO_CLASSICAL
        } else {
            INTRO
        };
        let source =
            format!("{intro}    {statement} := by\n{proof}\n#print axioms rustmath_result\n");
        b.output(source.len())?;
        b.reserve(source.len())?;
        Ok(LeanExport {
            theorem: "rustmath_result",
            proposition,
            scope: "linearly_ordered_field",
            source,
        })
    }
}
