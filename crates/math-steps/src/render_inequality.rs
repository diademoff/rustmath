//! Keep zeros of the residual distinct from domain boundaries and breakpoints.
use crate::{StepCard, TextSpan};
use math_core::display_ast::{AtomKind, DisplayNode, expr_to_display, interval_set_to_display};
use math_core::{Endpoint, Expr, FuncKind, Interval, RelOp, Step, StepDetail, SymbolId};

fn singleton(intervals: &[Interval]) -> Option<&Expr> {
    let [only] = intervals else { return None };
    if only.lower().is_inclusive()
        && only.lower() == only.upper()
        && let Endpoint::Finite(point) = only.lower().endpoint()
    {
        return Some(point);
    }
    None
}

pub(super) fn interval_text(var: &SymbolId, intervals: &[Interval]) -> String {
    if let Some(point) = singleton(intervals) {
        return format!("{var} = {point}");
    }
    if intervals.is_empty() {
        return format!("{var} ∈ ∅");
    }
    let set = intervals
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(" ∪ ");
    format!("{var} ∈ {set}")
}

pub(super) fn interval_spans(var: &SymbolId, intervals: &[Interval]) -> Vec<TextSpan> {
    if let Some(point) = singleton(intervals) {
        return vec![math(Expr::rel(
            RelOp::Eq,
            Expr::Symbol(var.clone()),
            point.clone(),
        ))];
    }
    let rhs = match intervals {
        [only] if *only == Interval::all_reals() => DisplayNode::atom(AtomKind::Const, "ℝ"),
        [] => DisplayNode::atom(AtomKind::Const, "∅"),
        _ => interval_set_to_display(intervals),
    };
    vec![
        TextSpan::math(DisplayNode::atom(AtomKind::Symbol, var.as_str())),
        TextSpan::math(DisplayNode::atom(AtomKind::Const, "∈")),
        TextSpan::math(rhs),
    ]
}

pub(super) fn absolute(step: &Step) -> Option<(RelOp, &Expr, &Expr, &SymbolId, &Expr)> {
    let StepDetail::Calculations(lines) = step.detail.as_ref()? else {
        return None;
    };
    let [_, center, _] = lines.as_slice() else {
        return None;
    };
    let Expr::Rel(op, left, right) = &step.before else {
        return None;
    };
    let (op, args, bound) = match (left.as_ref(), right.as_ref()) {
        (Expr::Func(FuncKind::Abs, args), bound) => (*op, args, bound),
        (bound, Expr::Func(FuncKind::Abs, args)) => {
            let reversed = match op {
                RelOp::Lt => RelOp::Gt,
                RelOp::Le => RelOp::Ge,
                RelOp::Gt => RelOp::Lt,
                RelOp::Ge => RelOp::Le,
                _ => return None,
            };
            (reversed, args, bound)
        }
        _ => return None,
    };
    Some((
        op,
        args.first()?,
        bound,
        center.var.as_ref()?,
        center.chain.last()?,
    ))
}

fn math(expr: Expr) -> TextSpan {
    TextSpan::math(expr_to_display(&expr))
}

fn label_residual(card: &mut StepCard, problem: &Expr) {
    let Expr::Rel(_, left, right) = problem else {
        return;
    };
    let mut vars = problem.free_symbols().into_iter();
    let (Some(var), None) = (vars.next(), vars.next()) else {
        return;
    };
    let f = Expr::func_call(SymbolId::new("f"), 0, vec![Expr::Symbol(var)]);
    let residual = Expr::add(vec![
        *left.clone(),
        Expr::mul(vec![Expr::int(-1), *right.clone()]),
    ]);
    card.title_spans.push(TextSpan::text(" · "));
    card.title_spans
        .push(math(Expr::rel(RelOp::Eq, f, residual)));
}

pub(super) fn focus(card: &mut StepCard, step: &Step, first: &Step) {
    let radical = first.rule.as_str() == "ineq_radical_domain";
    if card.rule_id == "ineq_test_intervals" && (radical || absolute(first).is_some()) {
        label_residual(card, &first.before);
    }
    if card.rule_id != "ineq_find_critical_points" {
        return;
    }
    if radical && let Expr::Rel(_, left, right) = &first.before {
        card.title_spans = vec![math(Expr::rel(RelOp::Eq, *left.clone(), *right.clone()))];
        if let Some(StepDetail::Calculations(lines)) = &step.detail
            && lines.iter().all(|line| line.lhs.is_none())
        {
            card.summary_spans = vec![TextSpan::math(DisplayNode::atom(AtomKind::Const, "∅"))];
        }
        return;
    }
    let Some((op, inner, bound, var, center)) = absolute(step) else {
        return;
    };
    let low = Expr::mul(vec![Expr::int(-1), bound.clone()]);
    card.title_spans = match op {
        RelOp::Lt | RelOp::Le => {
            let first = Expr::rel(op, low, inner.clone());
            vec![math(Expr::rel(op, first, bound.clone()))]
        }
        RelOp::Gt | RelOp::Ge => {
            let left_op = if op == RelOp::Gt {
                RelOp::Lt
            } else {
                RelOp::Le
            };
            vec![
                math(Expr::rel(left_op, inner.clone(), low)),
                TextSpan::text(" ∨ "),
                math(Expr::rel(op, inner.clone(), bound.clone())),
            ]
        }
        _ => return,
    };
    card.summary_spans = vec![
        math(Expr::rel(RelOp::Eq, inner.clone(), Expr::int(0))),
        TextSpan::text(" ⇔ "),
        math(Expr::rel(
            RelOp::Eq,
            Expr::Symbol(var.clone()),
            center.clone(),
        )),
    ];
}
