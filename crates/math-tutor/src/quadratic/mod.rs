//! Checked quadratic equation lessons over Q. Every step and the final
//! solution proposition are independently certified by real-line replay.

mod path;

use crate::{Answer, Presentation, QuadraticGraph};
use path::Path;
use rustmath::{
    Budget, Checked, Error, Goal, Interpretation, Profile, Quadratic, QuadraticEquation, Query,
    Rational, Reason, Result, Session, Status, StepCheck,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QuadraticAnswer {
    /// Two distinct rational roots `r1 < r2` (`discriminant > 0`, perfect square).
    TwoRational {
        roots: [Rational; 2],
        equation: String,
        discriminant: Rational,
    },
    /// Two distinct quadratic surd roots `midpoint ± sqrt(radicand)` in increasing order.
    TwoRadical {
        roots: [String; 2],
        midpoint: Rational,
        radicand: Rational,
        equation: String,
        discriminant: Rational,
    },
    /// One repeated rational root (`discriminant == 0`).
    Double {
        root: Rational,
        equation: String,
        discriminant: Rational,
    },
    /// No real roots (`discriminant < 0`).
    NoRealRoots { discriminant: Rational },
    /// Quadratic terms cancelled on both sides, leaving a linear equation.
    Linear(Answer),
}

/// Canonical LaTeX operands for quadratic steps, separate from localized prose.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QuadraticMove {
    Simplify,
    Exchange,
    Add { term: String },
    Divide { divisor: String },
    CompleteSquare { shift: String },
    TakeSquareRoot { radicand: String },
    NegativeSquare { rhs: String },
    IsolateBranches { term: String },
}

impl QuadraticMove {
    pub(super) fn reason(&self) -> Reason {
        match self {
            Self::Simplify | Self::CompleteSquare { .. } => Reason::Simplify {},
            Self::Exchange => Reason::Swap {},
            Self::Add { term } => Reason::Add { term: term.clone() },
            Self::Divide { divisor } => Reason::Divide {
                divisor: divisor.clone(),
            },
            Self::TakeSquareRoot { .. }
            | Self::NegativeSquare { .. }
            | Self::IsolateBranches { .. } => Reason::SignTable {},
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuadraticTransition {
    pub(super) action: QuadraticMove,
    pub(super) proof: StepCheck,
}

impl QuadraticTransition {
    pub fn action(&self) -> &QuadraticMove {
        &self.action
    }
    pub fn proof(&self) -> &StepCheck {
        &self.proof
    }
    pub fn before(&self) -> &str {
        &self.proof.statement().statement().left
    }
    pub fn after(&self) -> &str {
        self.proof
            .statement()
            .statement()
            .right
            .as_deref()
            .unwrap_or_default()
    }
}

#[derive(Clone, Debug)]
pub struct QuadraticLesson {
    answer: QuadraticAnswer,
    endpoint: Checked,
    steps: Vec<QuadraticTransition>,
    graph: Option<QuadraticGraph>,
    presentation: Presentation,
}

impl QuadraticLesson {
    pub fn variable(&self) -> &str {
        &self.endpoint.statement().variable
    }
    pub fn source(&self) -> &str {
        &self.endpoint.statement().left
    }
    pub fn answer(&self) -> &QuadraticAnswer {
        &self.answer
    }
    pub fn endpoint(&self) -> &Checked {
        &self.endpoint
    }
    pub fn steps(&self) -> &[QuadraticTransition] {
        &self.steps
    }
    pub fn graph(&self) -> Option<&QuadraticGraph> {
        self.graph.as_ref()
    }
    pub fn presentation(&self) -> Presentation {
        self.presentation
    }
}

fn propose(eq: &QuadraticEquation, b: &mut Budget) -> Result<QuadraticAnswer> {
    let delta = eq.left.difference(&eq.right, b)?;
    if !delta.is_quadratic() {
        return propose_linear(eq, &delta, b);
    }
    let discriminant = delta.discriminant(b)?;
    let center = delta
        .vertex_x(b)?
        .ok_or(Error::Invariant("missing quadratic vertex"))?;
    if discriminant.sign().is_lt() {
        return Ok(QuadraticAnswer::NoRealRoots { discriminant });
    }
    if discriminant.is_zero() {
        let equation = eq.equation(
            &Quadratic::affine(Rational::one(), Rational::zero()),
            &Quadratic::constant(center.clone()),
            b,
        )?;
        return Ok(QuadraticAnswer::Double {
            root: center,
            equation,
            discriminant,
        });
    }
    let four_a2 = Rational::from(4).mul(&delta.a, b)?.mul(&delta.a, b)?;
    let radicand = discriminant.div(&four_a2, b)?;
    let (roots_latex, equation) = eq.isolated_roots(&center, &radicand, b)?;
    if let Some(radius) = radicand.exact_sqrt(b)? {
        let low = center.sub(&radius, b)?;
        let high = center.add(&radius, b)?;
        return Ok(QuadraticAnswer::TwoRational {
            roots: [low, high],
            equation,
            discriminant,
        });
    }
    Ok(QuadraticAnswer::TwoRadical {
        roots: roots_latex,
        midpoint: center,
        radicand,
        equation,
        discriminant,
    })
}

fn propose_linear(
    eq: &QuadraticEquation,
    delta: &Quadratic,
    b: &mut Budget,
) -> Result<QuadraticAnswer> {
    if delta.b.is_zero() {
        return Ok(QuadraticAnswer::Linear(if delta.c.is_zero() {
            Answer::AllReals
        } else {
            Answer::Empty
        }));
    }
    let root = delta.c.neg().div(&delta.b, b)?;
    let equation = eq.equation(
        &Quadratic::affine(Rational::one(), Rational::zero()),
        &Quadratic::constant(root.clone()),
        b,
    )?;
    Ok(QuadraticAnswer::Linear(Answer::Unique { root, equation }))
}

fn endpoint_claim(answer: &QuadraticAnswer) -> &str {
    match answer {
        QuadraticAnswer::TwoRational { equation, .. }
        | QuadraticAnswer::TwoRadical { equation, .. }
        | QuadraticAnswer::Double { equation, .. }
        | QuadraticAnswer::Linear(Answer::Unique { equation, .. }) => equation.as_str(),
        QuadraticAnswer::NoRealRoots { .. } | QuadraticAnswer::Linear(Answer::Empty) => "0=1",
        QuadraticAnswer::Linear(Answer::AllReals) => "0=0",
    }
}

/// Derive and independently certify a quadratic equation lesson over the reals.
/// Returns `Ok(None)` when the input is not a total single-variable quadratic
/// equality (including purely affine equations handled by `linear`).
pub fn quadratic(
    source: &str,
    presentation: Presentation,
    b: &mut Budget,
) -> Result<Option<QuadraticLesson>> {
    let course = Session::new(Interpretation::School, Profile::Mobile);
    let Some(eq) = course.quadratic_equation(source, b)? else {
        return Ok(None);
    };
    let course = course.for_variable(&eq.variable, b)?;
    let answer = propose(&eq, b)?;
    let endpoint = course.run(
        Query::compare(Goal::Solutions, source, endpoint_claim(&answer)),
        b,
    )?;
    if endpoint.conclusion().status != Status::Certified {
        return Err(Error::Invariant(
            "the proposed quadratic answer failed replay",
        ));
    }
    let (steps, graph) = match presentation {
        Presentation::Preview => (vec![], None),
        Presentation::Full => {
            let steps = Path::derive(&eq, &course, b)?;
            let graph = QuadraticGraph::new(&eq, &answer, b)?;
            (steps, Some(graph))
        }
    };
    Ok(Some(QuadraticLesson {
        answer,
        endpoint,
        steps,
        graph,
        presentation,
    }))
}
