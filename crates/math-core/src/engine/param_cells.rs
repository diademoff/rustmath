//! Assemble a real parameter set from independently evaluated point and open cells.

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Domain, Endpoint, Expr, Interval, MethodId,
    Obligation, Report, Root, RuleId, Solution, Step, SymbolId,
};
use crate::canon::canon;
use crate::canon::interval::real_set::{self, RealSet};
use crate::canon::surd::QuadSurd;
use crate::verify::verify;

pub(super) fn assemble_intervals(
    cuts: &[QuadSurd],
    open: &[bool],
    points: &[bool],
) -> Option<Vec<Interval>> {
    RealSet::from_cells(cuts, points, open)?
        .ivs
        .into_iter()
        .map(|iv| Interval::new(bound(iv.lo), bound(iv.hi)).ok())
        .collect()
}

fn bound(value: real_set::Bound<QuadSurd>) -> Bound {
    match value {
        real_set::Bound::NegInf => Bound::neg_inf(),
        real_set::Bound::PosInf => Bound::pos_inf(),
        real_set::Bound::Finite { val, incl } => {
            let expr = val.to_expr();
            let expr = canon(&expr).unwrap_or(expr);
            if incl {
                Bound::closed(expr)
            } else {
                Bound::open(expr)
            }
        }
    }
}

pub(super) fn finish(
    input: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
    rule: &'static str,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = answer(param, intervals);
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars: input
            .free_symbols()
            .get(param)
            .cloned()
            .into_iter()
            .collect(),
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn answer(param: &SymbolId, intervals: Vec<Interval>) -> (Answer, Obligation) {
    if intervals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    if let Some(roots) = intervals.iter().map(point_root).collect::<Option<Vec<_>>>() {
        return (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        );
    }
    (
        Answer::IntervalSet {
            var: param.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    )
}

fn point_root(iv: &Interval) -> Option<Root> {
    let Endpoint::Finite(expr) = iv.lower().endpoint() else {
        return None;
    };
    (iv.lower().is_inclusive() && iv.lower() == iv.upper()).then(|| Root {
        expr: expr.clone(),
        multiplicity: 1,
    })
}
