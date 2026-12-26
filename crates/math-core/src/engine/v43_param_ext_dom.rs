//! Intrinsic domain collection and conditional-branch construction for `v43_param_ext`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, ConditionalBranch, Confidence, Constraint, Domain, Expr, FuncKind, Guard, MathConst,
    Obligation, RelOp, RuleId, Step,
};

use super::super::parametric_helpers::{parameter_bindings, substitute_into};
use super::v43_param_ext_build::RawBranch;
use super::v43_param_ext_util::as_rat;

pub(super) fn build_branch(
    problem: &Expr,
    intrinsic: &Domain,
    raw: RawBranch,
) -> Option<ConditionalBranch> {
    let sub_prob = substitute_into(problem, &parameter_bindings(&raw.condition));
    let mut dom = intrinsic.clone();
    for c in intrinsic_domain(&sub_prob).constraints {
        dom.insert(c);
    }
    for g in raw.condition.guards() {
        dom.insert(guard_to_constraint(g));
    }
    let ans = match raw.answer {
        Answer::Identity(_) => Answer::Identity(dom.clone()),
        other => other,
    };
    let step = match &ans {
        Answer::Expr(val) => Step::transform(
            RuleId::new(raw.rule),
            sub_prob,
            val.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            Vec::new(),
        ),
        _ => Step::conclusion(
            RuleId::new(raw.rule),
            sub_prob.clone(),
            sub_prob,
            obligation_for_answer(&ans),
            Confidence::Proved,
            Vec::new(),
        ),
    };
    Some(ConditionalBranch::new(
        raw.condition,
        vec![step],
        ans,
        dom,
        Confidence::Proved,
    ))
}

pub(super) fn obligation_for_answer(ans: &Answer) -> Obligation {
    match ans {
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        Answer::RootSet { roots, .. } => Obligation::RootIsolation {
            degree: u8::try_from(roots.len().clamp(1, 4)).unwrap_or(2),
        },
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::PeriodicSet { .. } => Obligation::TrigEquationProof,
        Answer::PeriodicIntervalSet { .. } => Obligation::TrigInequalityProof,
        Answer::SystemSolution { .. } => Obligation::SystemSubstitution,
        Answer::SolutionTuples { .. } => Obligation::NonlinearSystemProof,
        _ => Obligation::ExprIdentity,
    }
}

fn guard_to_constraint(g: &Guard) -> Constraint {
    match g.op() {
        RelOp::Eq => Constraint::Zero(g.lhs().clone()),
        RelOp::Neq => Constraint::NonZero(g.lhs().clone()),
        RelOp::Gt => Constraint::Positive(g.lhs().clone()),
        RelOp::Ge => Constraint::NonNegative(g.lhs().clone()),
        RelOp::Lt => Constraint::Negative(g.lhs().clone()),
        RelOp::Le => Constraint::NonNegative(Expr::mul(vec![Expr::int(-1), g.lhs().clone()])),
    }
}

pub(super) fn intrinsic_domain(expr: &Expr) -> Domain {
    let mut dom = Domain::real();
    collect_dom(expr, &mut dom);
    dom
}

fn collect_dom(expr: &Expr, dom: &mut Domain) {
    match expr {
        Expr::Pow(b, e) => {
            if let Some(r) = as_rat(e) {
                if (r.is_negative() || r.is_zero()) && !b.free_symbols().is_empty() {
                    dom.insert(Constraint::NonZero(b.as_ref().clone()));
                }
                if r.denom().to_i64().is_some_and(|d| d % 2 == 0) && !b.free_symbols().is_empty() {
                    dom.insert(Constraint::NonNegative(b.as_ref().clone()));
                }
            }
            collect_dom(b, dom);
            collect_dom(e, dom);
        }
        Expr::Func(k, args) => {
            collect_func_dom(*k, args, dom);
            for a in args {
                collect_dom(a, dom);
            }
        }
        Expr::FuncCall { args, .. } => {
            for a in args {
                collect_dom(a, dom);
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            for x in xs {
                collect_dom(x, dom);
            }
        }
        Expr::Rel(_, l, r) => {
            collect_dom(l, dom);
            collect_dom(r, dom);
        }
        _ => {}
    }
}

fn collect_func_dom(kind: FuncKind, args: &[Expr], dom: &mut Domain) {
    match (kind, args) {
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonNegative(a.clone()));
        }
        (FuncKind::Ln | FuncKind::Log10, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::Positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => {
            if !a.free_symbols().is_empty() {
                dom.insert(Constraint::Positive(a.clone()));
            }
            if !b.free_symbols().is_empty()
                && !matches!(b, Expr::Const(MathConst::E | MathConst::Pi))
            {
                dom.insert(Constraint::Positive(b.clone()));
                dom.insert(Constraint::NonZero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
        (FuncKind::Tan | FuncKind::Sec, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonZero(Expr::func(
                FuncKind::Cos,
                vec![a.clone()],
            )));
        }
        (FuncKind::Cot | FuncKind::Csc, [a]) if !a.free_symbols().is_empty() => {
            dom.insert(Constraint::NonZero(Expr::func(
                FuncKind::Sin,
                vec![a.clone()],
            )));
        }
        _ => {}
    }
}
