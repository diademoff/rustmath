//! Render only closed vocabulary and checked integer data. User-supplied
//! names never become declarations, comments, tactics or Lean identifiers.

use super::{Budget, Error, Result};
use crate::Rational;
use math_cert::real::{Op, Program, Term};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn and(a: &str, b: &str) -> String {
    match (a, b) {
        ("False", _) | (_, "False") => "False".into(),
        ("True", x) | (x, "True") => x.to_owned(),
        _ if a == b => a.to_owned(),
        _ => format!("({a} ∧ {b})"),
    }
}

pub(super) fn or(a: &str, b: &str) -> String {
    match (a, b) {
        ("True", _) | (_, "True") => "True".into(),
        ("False", x) | (x, "False") => x.to_owned(),
        _ if a == b => a.to_owned(),
        _ => format!("({a} ∨ {b})"),
    }
}

pub(super) fn number(q: &Rational) -> String {
    let n = q.numerator();
    if q.is_integer() {
        format!("({n} : R)")
    } else {
        format!("(({n} : R) / {})", q.denominator())
    }
}

// Staging and tactic search are intentionally separate. The text bound
// prevents expanding a small shared graph into an unbounded Lean term.
pub(super) fn charge(size: usize, b: &mut Budget) -> Result<()> {
    b.work(size as u64)?;
    b.reserve(size.saturating_mul(4).saturating_add(128))?;
    if size > 16 * 1024 {
        return Err(Error::Unsupported(
            "expanded Lean term exceeds the exporter limit",
        ));
    }
    Ok(())
}

#[derive(Clone)]
pub(super) struct Scalar {
    pub term: String,
    pub defined: String,
    exponent: Option<i64>,
    variable: bool,
}

impl Scalar {
    fn new(term: String, variable: bool, exponent: Option<i64>) -> Self {
        Self {
            term,
            variable,
            exponent,
            defined: "True".into(),
        }
    }

    fn arithmetic(&self, op: Op, rhs: &Self, hints: &mut Hints) -> Result<Self> {
        let (a, d) = (&self.term, &rhs.term);
        let mut defined = and(&self.defined, &rhs.defined);
        let term = match op {
            Op::Add => format!("({a} + {d})"),
            Op::Subtract => format!("({a} - {d})"),
            Op::Multiply => {
                if self.variable && rhs.variable {
                    hints.product(a, d);
                }
                format!("({a} * {d})")
            }
            Op::Divide => {
                defined = and(&defined, &format!("({d} ≠ 0)"));
                if rhs.variable {
                    hints.quotient(a, d);
                }
                format!("({a} / {d})")
            }
            Op::Power => {
                let n = rhs.exponent.ok_or(Error::Unsupported(
                    "Lean export requires integer literal powers",
                ))?;
                if n <= 0 {
                    defined = and(&defined, &format!("({a} ≠ 0)"));
                }
                if n == 2 {
                    hints.product(a, a);
                }
                let pow = format!("({a} ^ ({} : Nat))", n.unsigned_abs());
                if n < 0 { format!("(1 / {pow})") } else { pow }
            }
            _ => return Err(UNSUPPORTED),
        };
        Ok(Self {
            term,
            defined,
            variable: self.variable || rhs.variable,
            exponent: None,
        })
    }

    fn relation(&self, op: Op, rhs: &Self) -> Result<Truth> {
        let cmp = match op {
            Op::Equal => "=",
            Op::NotEqual => "≠",
            Op::Less => "<",
            Op::LessEqual => "≤",
            Op::Greater => ">",
            Op::GreaterEqual => "≥",
            _ => return Err(UNSUPPORTED),
        };
        let test = format!("({} {cmp} {})", self.term, rhs.term);
        let defined = and(&self.defined, &rhs.defined);
        Ok(Truth {
            yes: and(&defined, &test),
            no: and(&defined, &format!("(¬ {test})")),
        })
    }
}

/// Two disjoint propositions. If both are false the predicate is undefined.
/// Conjunction and disjunction follow the checker's three-valued tables.
#[derive(Clone)]
pub(super) struct Truth {
    pub yes: String,
    pub no: String,
}

impl Truth {
    fn logic(&self, op: Op, rhs: &Self) -> Result<Self> {
        let (t, f, u, v) = (&self.yes, &self.no, &rhs.yes, &rhs.no);
        let (yes, no) = match op {
            Op::And => (and(t, u), or(f, v)),
            Op::Or => (or(t, u), and(f, v)),
            Op::Implies => (or(f, u), and(t, v)),
            Op::Equivalent => (or(&and(t, u), &and(f, v)), or(&and(t, v), &and(f, u))),
            _ => return Err(UNSUPPORTED),
        };
        Ok(Self { yes, no })
    }
}

#[derive(Clone)]
pub(super) enum Form {
    Value(Scalar),
    Predicate(Truth),
    Reals,
}

const UNSUPPORTED: Error = Error::Unsupported("no ordered-field Lean export for this operation");

impl Form {
    pub fn domain(&self) -> Result<String> {
        match self {
            Self::Value(v) => Ok(v.defined.clone()),
            Self::Predicate(t) => Ok(or(&t.yes, &t.no)),
            Self::Reals => Err(UNSUPPORTED),
        }
    }

    fn size(&self) -> usize {
        match self {
            Self::Value(v) => v.defined.len() + v.term.len(),
            Self::Predicate(t) => t.yes.len() + t.no.len(),
            Self::Reals => 1,
        }
    }

    fn restricted(&self, rest: &[&Self], b: &mut Budget) -> Result<Self> {
        let mut condition = String::from("True");
        for arg in rest {
            let Self::Value(v) = arg else {
                return Err(UNSUPPORTED);
            };
            condition = and(&condition, &v.defined);
            charge(condition.len(), b)?;
        }
        let mut result = self.clone();
        match &mut result {
            Self::Value(v) => v.defined = and(&condition, &v.defined),
            Self::Predicate(t) => {
                t.yes = and(&condition, &t.yes);
                t.no = and(&condition, &t.no);
            }
            Self::Reals => return Err(UNSUPPORTED),
        }
        Ok(result)
    }

    fn apply(op: Op, args: &[&Self], hints: &mut Hints, b: &mut Budget) -> Result<Self> {
        use Form::{Predicate as P, Value as V};
        Ok(match (op, args) {
            (Op::Negate, [V(v)]) => V(Scalar {
                term: format!("(-{})", v.term),
                exponent: v.exponent.and_then(i64::checked_neg),
                ..v.clone()
            }),
            (Op::Abs, [V(v)]) => {
                hints.abs(&v.term);
                V(Scalar {
                    term: format!(
                        "(if (0 : R) ≤ {} then {} else (-{}))",
                        v.term, v.term, v.term
                    ),
                    exponent: None,
                    ..v.clone()
                })
            }
            (Op::Require, [value, rest @ ..]) => value.restricted(rest, b)?,
            (Op::Element, [V(x), Self::Reals]) => P(Truth {
                yes: x.defined.clone(),
                no: "False".into(),
            }),
            (Op::Not, [P(p)]) => P(Truth {
                yes: p.no.clone(),
                no: p.yes.clone(),
            }),
            (Op::System, rows) => {
                let mut out = Truth {
                    yes: "True".into(),
                    no: "False".into(),
                };
                for row in rows {
                    let P(p) = row else { return Err(UNSUPPORTED) };
                    out = out.logic(Op::And, p)?;
                    charge(out.yes.len() + out.no.len(), b)?;
                }
                P(out)
            }
            (_, [P(a), P(d)]) => P(a.logic(op, d)?),
            (Op::Add | Op::Subtract | Op::Multiply | Op::Divide | Op::Power, [V(x), V(y)]) => {
                V(x.arithmetic(op, y, hints)?)
            }
            (_, [V(x), V(y)]) => {
                if matches!(op, Op::Equal | Op::NotEqual) {
                    hints.comparison(&x.term, &y.term);
                    hints.comparison(&y.term, &x.term);
                }
                P(x.relation(op, y)?)
            }
            _ => return Err(UNSUPPORTED),
        })
    }

    pub fn read(program: &Program, hints: &mut Hints, b: &mut Budget) -> Result<Self> {
        let mut seen: Vec<Self> = Vec::new();
        for term in &program.terms {
            let node = match term {
                Term::Variable { .. } => Self::Value(Scalar::new("x".into(), true, None)),
                Term::Number { decimal } => {
                    let q = Rational::decimal(decimal, b)?;
                    Self::Value(Scalar::new(number(&q), false, q.integer()))
                }
                Term::Reals => Self::Reals,
                Term::Apply { op, args } => {
                    b.reserve(args.len().saturating_mul(size_of::<&Self>()))?;
                    let parts = args
                        .iter()
                        .map(|&i| {
                            seen.get(i as usize)
                                .ok_or(Error::Invariant("invalid certificate index"))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    Self::apply(*op, &parts, hints, b)?
                }
            };
            charge(node.size(), b)?;
            seen.push(node);
        }
        seen.pop()
            .ok_or(Error::Invariant("empty certificate program"))
    }
}

/// Only library theorems are used as hints. Never turn replayed rows into
/// hypotheses. Each fact must be elaborated and checked by Lean itself.
#[derive(Default)]
pub(super) struct Hints {
    facts: BTreeSet<String>,
    fractions: BTreeMap<String, (String, String)>,
    uses_abs: bool,
}
impl Hints {
    pub fn uses_abs(&self) -> bool {
        self.uses_abs
    }

    pub fn abs(&mut self, arg: &str) {
        self.uses_abs = true;
        self.facts
            .insert(format!("Lean.Grind.LinearOrder.trichotomy {arg} (0 : R)"));
    }

    pub fn cut(&mut self, value: &str) {
        self.facts
            .insert(format!("Lean.Grind.LinearOrder.trichotomy x {value}"));
    }

    pub fn product(&mut self, a: &str, d: &str) {
        for rule in ["mul_pos_iff", "mul_nonneg_iff"] {
            self.facts
                .insert(format!("OrderedRing.{rule} (a := {a}) (b := {d})"));
        }
    }
    fn comparison(&mut self, lhs: &str, rhs: &str) {
        if let Some((a, d)) = self.fractions.get(lhs) {
            self.facts.insert(format!(
                "(show ∀ n d k : R, d ≠ 0 → (n / d = k ↔ n = k * d) from by grind) {a} {d} {rhs}"
            ));
        }
    }

    fn quotient(&mut self, a: &str, d: &str) {
        self.fractions
            .insert(format!("({a} / {d})"), (a.into(), d.into()));
        for rule in ["inv_pos_iff", "inv_neg_iff"] {
            self.facts
                .insert(format!("Field.IsOrdered.{rule} (a := {d})"));
        }
        self.product(a, &format!("({d})⁻¹"));
    }
    pub fn script(&self, b: &mut Budget) -> Result<String> {
        let mut proof = String::new();
        for (i, t) in self.facts.iter().enumerate() {
            charge(t.len(), b)?;
            proof.push_str(&format!("  have sign{i} := {t}\n"));
        }
        proof.push_str("  grind (splits := 24)\n");
        Ok(proof)
    }
}
