//! Part A answer-specialization matching, intrinsic domain collection,
//! and branch obligation/constraint helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Constraint, Domain, Endpoint, Expr, FuncKind, Guard, Interval, Obligation,
    RelOp, Root, SymbolId,
};
use crate::canon::surd::QuadSurd;

use crate::verify::{constant_expr_surd, domain_check_substitute};

use super::ir::{RBound, RadNum, RealIv, RealSet};
use super::num::cmp_rad;

/// True when specializing `open_ans` at `param = r` is well-defined and equals `exact_set`.
pub(super) fn answer_matches_at(
    open_ans: &Answer,
    param: &SymbolId,
    r: &QuadSurd,
    point: &super::split_build::CellOutcome,
) -> bool {
    let exact_set = &point.exact_set;
    if let (Answer::RootSet { roots, .. }, Answer::RootSet { roots: at, .. }) =
        (open_ans, &point.answer)
        && !roots
            .iter()
            .map(|r| r.multiplicity)
            .eq(at.iter().map(|r| r.multiplicity))
    {
        return false;
    }
    let r_expr = r.to_expr();
    match open_ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => exact_set.is_empty(),
        Answer::RootSet { roots, .. } => roots_match_at(roots, param, &r_expr, exact_set),
        Answer::IntervalSet { intervals, .. } => {
            intervals_match_at(intervals, param, &r_expr, exact_set)
        }
        _ => false,
    }
}

fn roots_match_at(roots: &[Root], param: &SymbolId, r_expr: &Expr, exact_set: &RealSet) -> bool {
    let mut vals: Vec<QuadSurd> = Vec::with_capacity(roots.len());
    for root in roots {
        let sub = domain_check_substitute(&root.expr, param, r_expr);
        let Some(v) = constant_expr_surd(&sub) else {
            return false;
        };
        if vals
            .iter()
            .any(|prev| prev.cmp_real(&v).ok() == Some(Ordering::Equal))
        {
            return false;
        }
        vals.push(v);
    }
    let raw: Vec<RealIv> = vals
        .into_iter()
        .map(|v| {
            let rn = RadNum::from_surd(v);
            RealIv {
                lo: RBound::Finite {
                    val: rn.clone(),
                    incl: true,
                },
                hi: RBound::Finite {
                    val: rn,
                    incl: true,
                },
            }
        })
        .collect();
    RealSet::from_raw(raw)
        .and_then(|s| s.equals(exact_set))
        .unwrap_or(false)
}

fn intervals_match_at(
    intervals: &[Interval],
    param: &SymbolId,
    r_expr: &Expr,
    exact_set: &RealSet,
) -> bool {
    let mut raw = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let Some(lo) = eval_bound_at(
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
            param,
            r_expr,
        ) else {
            return false;
        };
        let Some(hi) = eval_bound_at(
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
            param,
            r_expr,
        ) else {
            return false;
        };
        if let (RBound::Finite { val: a, incl: ai }, RBound::Finite { val: b, incl: bi }) =
            (&lo, &hi)
        {
            match cmp_rad(a, b) {
                Some(Ordering::Less) => {}
                Some(Ordering::Equal) if *ai && *bi => {}
                _ => return false,
            }
        }
        raw.push(RealIv { lo, hi });
    }
    RealSet::from_raw(raw)
        .and_then(|s| s.equals(exact_set))
        .unwrap_or(false)
}

fn eval_bound_at(ep: &Endpoint, incl: bool, param: &SymbolId, r_expr: &Expr) -> Option<RBound> {
    match ep {
        Endpoint::NegInf => Some(RBound::NegInf),
        Endpoint::PosInf => Some(RBound::PosInf),
        Endpoint::Finite(e) => {
            let sub = domain_check_substitute(e, param, r_expr);
            let v = constant_expr_surd(&sub)?;
            Some(RBound::Finite {
                val: RadNum::from_surd(v),
                incl,
            })
        }
    }
}

pub(super) fn branch_obligation(answer: &Answer) -> Obligation {
    match answer {
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::RootSet { .. } => Obligation::RootIsolation { degree: 2 },
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        _ => Obligation::IntervalSignProof,
    }
}

pub(super) fn guard_to_constraint(guard: &Guard) -> Constraint {
    match guard.op() {
        RelOp::Eq => Constraint::zero(guard.lhs().clone()),
        RelOp::Neq => Constraint::non_zero(guard.lhs().clone()),
        RelOp::Gt => Constraint::positive(guard.lhs().clone()),
        RelOp::Ge => Constraint::non_negative(guard.lhs().clone()),
        RelOp::Lt => Constraint::negative(guard.lhs().clone()),
        RelOp::Le => Constraint::non_negative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()])),
    }
}

pub(super) fn intrinsic_domain(problem: &Expr) -> Domain {
    let mut domain = Domain::real();
    collect_intrinsic(problem, &mut domain);
    domain
}

fn collect_intrinsic(expr: &Expr, domain: &mut Domain) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            domain.insert(Constraint::non_negative(args[0].clone()));
            collect_intrinsic(&args[0], domain);
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if let Expr::Int(n) = &args[0]
                && n.to_i64().is_some_and(|k| k > 0 && k % 2 == 0)
            {
                domain.insert(Constraint::non_negative(args[1].clone()));
            }
            args.iter().for_each(|a| collect_intrinsic(a, domain));
        }
        Expr::Pow(base, exp) => {
            collect_pow_intrinsic(base, exp, domain);
            collect_intrinsic(base, domain);
            collect_intrinsic(exp, domain);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_intrinsic(x, domain));
        }
        Expr::Rel(_, l, r) => {
            collect_intrinsic(l, domain);
            collect_intrinsic(r, domain);
        }
        _ => {}
    }
}

fn collect_pow_intrinsic(base: &Expr, exp: &Expr, domain: &mut Domain) {
    if let Expr::Int(n) = exp
        && !n.is_positive()
        && !base.free_symbols().is_empty()
    {
        domain.insert(Constraint::non_zero(base.clone()));
    }
    if let Expr::Rat(r) = exp {
        if !r.is_positive() && !base.free_symbols().is_empty() {
            domain.insert(Constraint::non_zero(base.clone()));
        }
        if r.denom().to_i64().is_some_and(|d| d % 2 == 0) {
            domain.insert(Constraint::non_negative(base.clone()));
        }
    }
}
