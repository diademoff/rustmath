//! Query wrapper, binder, and interval-domain parsers for Part B `param_v43_trans`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::query::{DomRange, QKind, is_query_candidate};
use super::util::{as_exact_i64, as_exact_rat, flip_op, pi_multiple_rat};

/// Unwraps outer parameter-domain wrappers (`set_builder`, `and_rel`, or 2-item `System`).
pub(super) fn unwrap_outer_param(input: &Expr) -> (Option<SymbolId>, DomRange, Expr) {
    if let Some([binder, body]) = fc_args(input, "set_builder", 2)
        && is_query_candidate(body)
        && let Some((p, d)) = parse_binder(binder)
        && !d.pi_scaled
    {
        return (Some(p), d, body.clone());
    }
    if let Some([a, b]) = fc_args(input, "and_rel", 2) {
        if let Some((p, d)) = parse_binder(a)
            && !d.pi_scaled
            && is_query_candidate(b)
            && !is_query_candidate(a)
        {
            return (Some(p), d, b.clone());
        }
        if let Some((p, d)) = parse_binder(b)
            && !d.pi_scaled
            && is_query_candidate(a)
            && !is_query_candidate(b)
        {
            return (Some(p), d, a.clone());
        }
    }
    if let Expr::System(items) = input
        && items.len() == 2
        && let Some((p, d)) = parse_binder(&items[0])
        && !d.pi_scaled
        && is_query_candidate(&items[1])
        && !is_query_candidate(&items[0])
    {
        return (Some(p), d, items[1].clone());
    }
    (None, DomRange::all_reals(), input.clone())
}

/// Parses the core quantifier, cardinality, set-equality, or opt-threshold query.
pub(super) fn parse_core_query(expr: &Expr) -> Option<(QKind, SymbolId, DomRange, Expr)> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && args.len() == 2
    {
        let kind = match name.as_str() {
            "forall_rel" => Some(QKind::ForAll),
            "exists_rel" => Some(QKind::Exists),
            "nexists_rel" => Some(QKind::NotExists),
            "exists_uniq_rel" => Some(QKind::ExistsUnique),
            _ => None,
        };
        if let Some(k) = kind {
            let (x, dom) = parse_binder(&args[0])?;
            return Some((k, x, dom, args[1].clone()));
        }
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    parse_card_rel(*op, l, r)
        .or_else(|| parse_set_eq_rel(*op, l, r))
        .or_else(|| parse_opt_threshold_rel(*op, l, r))
}

fn parse_card_rel(op: RelOp, l: &Expr, r: &Expr) -> Option<(QKind, SymbolId, DomRange, Expr)> {
    let (card_inner, eff_op, target) = match (fc_args(l, "card_set", 1), as_exact_i64(r)) {
        (Some([inner]), Some(n)) if n >= 0 => (inner, op, usize::try_from(n).ok()?),
        _ => match (as_exact_i64(l), fc_args(r, "card_set", 1)) {
            (Some(n), Some([inner])) if n >= 0 => (inner, flip_op(op), usize::try_from(n).ok()?),
            _ => return None,
        },
    };
    let [binder, body] = fc_args(card_inner, "set_builder", 2)? else {
        return None;
    };
    let (x, dom) = parse_binder(binder)?;
    Some((QKind::Card(eff_op, target), x, dom, body.clone()))
}

fn parse_set_eq_rel(op: RelOp, l: &Expr, r: &Expr) -> Option<(QKind, SymbolId, DomRange, Expr)> {
    if op != RelOp::Eq {
        return None;
    }
    let (sb, rhs) = if fc_args(l, "set_builder", 2).is_some() {
        (l, r)
    } else if fc_args(r, "set_builder", 2).is_some() {
        (r, l)
    } else {
        return None;
    };
    let [binder, body] = fc_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, dom) = parse_binder(binder)?;
    if fc_args(rhs, "set_R", 1).is_some() && dom.is_all_reals() {
        return Some((QKind::ForAll, x, dom, body.clone()));
    }
    if fc_args(rhs, "set_empty", 1).is_some() {
        return Some((QKind::NotExists, x, dom, body.clone()));
    }
    None
}

fn parse_opt_threshold_rel(
    op: RelOp,
    l: &Expr,
    r: &Expr,
) -> Option<(QKind, SymbolId, DomRange, Expr)> {
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (is_min, opt_args, eff_op, rhs) = match (l, r) {
        (
            Expr::FuncCall {
                name,
                order: 0,
                args,
            },
            other,
        ) if matches!(name.as_str(), "opt_min" | "opt_max") && args.len() == 2 => {
            (name.as_str() == "opt_min", args.as_slice(), op, other)
        }
        (
            other,
            Expr::FuncCall {
                name,
                order: 0,
                args,
            },
        ) if matches!(name.as_str(), "opt_min" | "opt_max") && args.len() == 2 => (
            name.as_str() == "opt_min",
            args.as_slice(),
            flip_op(op),
            other,
        ),
        _ => return None,
    };
    let (x, dom) = parse_binder(&opt_args[0])?;
    if dom.lo.is_none() || dom.hi.is_none() {
        return None;
    }
    let kind = match (is_min, eff_op) {
        (true, RelOp::Lt | RelOp::Le) | (false, RelOp::Gt | RelOp::Ge) => QKind::Exists,
        (true, RelOp::Gt | RelOp::Ge) | (false, RelOp::Lt | RelOp::Le) => QKind::ForAll,
        _ => return None,
    };
    Some((
        kind,
        x,
        dom,
        Expr::rel(eff_op, opt_args[1].clone(), rhs.clone()),
    ))
}

/// Parses `x`, `set_in(x, dom)`, or a linear relation `x > c`.
fn parse_binder(expr: &Expr) -> Option<(SymbolId, DomRange)> {
    if let Expr::Symbol(s) = expr {
        return Some((s.clone(), DomRange::all_reals()));
    }
    if let Some([var_e, dom_e]) = fc_args(expr, "set_in", 2)
        && let Expr::Symbol(s) = var_e
    {
        return Some((s.clone(), parse_dom_expr(dom_e)?));
    }
    if let Expr::Rel(op, l, r) = expr {
        let syms = expr.free_symbols();
        if syms.len() != 1 {
            return None;
        }
        let s = syms.into_iter().next()?;
        let mut dom = DomRange::all_reals();
        apply_rel_bound(&mut dom, *op, l, r, &s)?;
        return Some((s, dom));
    }
    None
}

fn parse_dom_expr(expr: &Expr) -> Option<DomRange> {
    if fc_args(expr, "set_R", 1).is_some() {
        return Some(DomRange::all_reals());
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let (lo_i, hi_i) = match name.as_str() {
        "interval_oo" => (false, false),
        "interval_cc" => (true, true),
        "interval_co" => (true, false),
        "interval_oc" => (false, true),
        _ => return None,
    };
    let (lo_opt, lo_pi) = parse_endpoint(&args[0], true)?;
    let (hi_opt, hi_pi) = parse_endpoint(&args[1], false)?;
    let pi_scaled = lo_pi || hi_pi;
    if pi_scaled {
        let lo = match (&lo_opt, lo_pi) {
            (None, _) => None,
            (Some(r), true) => Some((r.clone(), lo_i)),
            (Some(r), false) if r.is_zero() => Some((Rat::zero(), lo_i)),
            _ => return None,
        };
        let hi = match (&hi_opt, hi_pi) {
            (None, _) => None,
            (Some(r), true) => Some((r.clone(), hi_i)),
            (Some(r), false) if r.is_zero() => Some((Rat::zero(), hi_i)),
            _ => return None,
        };
        return Some(DomRange {
            lo,
            hi,
            pi_scaled: true,
            excl: Vec::new(),
        });
    }
    Some(DomRange {
        lo: lo_opt.map(|r| (r, lo_i)),
        hi: hi_opt.map(|r| (r, hi_i)),
        pi_scaled: false,
        excl: Vec::new(),
    })
}

fn parse_endpoint(expr: &Expr, is_lower: bool) -> Option<(Option<Rat>, bool)> {
    if matches!(expr, Expr::Const(MathConst::Infinity)) {
        return (!is_lower).then_some((None, false));
    }
    if is_neg_inf(expr) {
        return is_lower.then_some((None, false));
    }
    if let Some(r) = as_exact_rat(expr) {
        return Some((Some(r), false));
    }
    Some((Some(pi_multiple_rat(expr)?), true))
}

fn is_neg_inf(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Mul(xs) if xs.len() == 2
            && xs.iter().any(|e| as_exact_i64(e) == Some(-1))
            && xs.iter().any(|e| matches!(e, Expr::Const(MathConst::Infinity)))
    )
}

fn apply_rel_bound(dom: &mut DomRange, op: RelOp, l: &Expr, r: &Expr, s: &SymbolId) -> Option<()> {
    let diff = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
    let u = UniPoly::from_expr(&diff, s).ok()??;
    if u.degree() != Some(1) {
        return None;
    }
    let lead = u.coeff(1);
    let root = u.coeff(0).neg_val().checked_div(&lead).ok()?;
    let eff = if lead.is_negative() { flip_op(op) } else { op };
    match eff {
        RelOp::Gt => dom.lo = Some((root, false)),
        RelOp::Ge => dom.lo = Some((root, true)),
        RelOp::Lt => dom.hi = Some((root, false)),
        RelOp::Le => dom.hi = Some((root, true)),
        RelOp::Neq => dom.excl.push(root),
        RelOp::Eq => return None,
    }
    Some(())
}

/// Extracts arguments of a zero-order `FuncCall` matching `want` and `arity`.
pub(super) fn fc_args<'a>(expr: &'a Expr, want: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == want && args.len() == arity => Some(args.as_slice()),
        _ => None,
    }
}
