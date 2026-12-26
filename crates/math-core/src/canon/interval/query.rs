//! One-dimensional query syntax. Solver and verifier supply their own
//! polynomial representations, parsers, projections and truth evaluations.

use super::domain::VarDom;
use crate::ast::RelOp;

#[derive(Clone, Debug)]
pub(crate) enum Predicate<P> {
    RatRel { op: RelOp, num: P, den: P },
    And(Vec<Predicate<P>>),
    Or(Vec<Predicate<P>>),
    True,
}

#[derive(Clone, Debug)]
pub(crate) enum Query<P> {
    ForAll {
        dom: VarDom,
        pred: Predicate<P>,
    },
    Exists {
        dom: VarDom,
        pred: Predicate<P>,
    },
    CardCmp {
        dom: VarDom,
        pred: Predicate<P>,
        op: RelOp,
        target: usize,
    },
    SetEq {
        dom1: VarDom,
        pred1: Predicate<P>,
        dom2: VarDom,
        pred2: Predicate<P>,
    },
    SetSubset {
        dom1: VarDom,
        pred1: Predicate<P>,
        nonempty: bool,
        dom2: VarDom,
        pred2: Predicate<P>,
    },
    And(Vec<Query<P>>),
    Or(Vec<Query<P>>),
}

impl<P: PartialEq> Predicate<P> {
    /// Include denominator zeros even when a numerator has the same factor.
    pub(crate) fn boundaries<'a>(&'a self, out: &mut Vec<&'a P>) {
        match self {
            Self::True => {}
            Self::RatRel { num, den, .. } => {
                for p in [num, den] {
                    if !out.contains(&p) {
                        out.push(p);
                    }
                }
            }
            Self::And(xs) | Self::Or(xs) => xs.iter().for_each(|p| p.boundaries(out)),
        }
    }
}

impl<P> Query<P> {
    /// Each leaf acts on one set or compares two sets in a common base.
    pub(crate) fn operands(&self) -> Option<Vec<(&VarDom, &Predicate<P>)>> {
        match self {
            Self::ForAll { dom, pred }
            | Self::Exists { dom, pred }
            | Self::CardCmp { dom, pred, .. } => Some(vec![(dom, pred)]),
            Self::SetEq {
                dom1,
                pred1,
                dom2,
                pred2,
            }
            | Self::SetSubset {
                dom1,
                pred1,
                dom2,
                pred2,
                ..
            } => (dom1.is_int == dom2.is_int).then_some(vec![(dom1, pred1), (dom2, pred2)]),
            Self::And(_) | Self::Or(_) => None,
        }
    }
}
