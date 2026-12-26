//! Independent TCB parser for Part B query wrappers, binders, and interval domains.
#![forbid(unsafe_code)]

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::query_cert::{VDomRange, VQKind, is_query_problem_tcb};
use super::util::{as_i64_tcb, as_rat_tcb, flip_op, pi_multiple_rat_tcb};

pub(super) fn unwrap_outer_tcb(input: &Expr) -> (Option<SymbolId>, VDomRange, Expr) {
    if let Some([b, body]) = fc_tcb(input, "set_builder", 2)
        && is_query_problem_tcb(body)
        && let Some((p, d)) = parse_binder_tcb(b)
        && !d.pi_scaled
    {
        return (Some(p), d, body.clone());
    }
    if let Some([a, b]) = fc_tcb(input, "and_rel", 2) {
        if let Some((p, d)) = parse_binder_tcb(a)
            && !d.pi_scaled
            && is_query_problem_tcb(b)
            && !is_query_problem_tcb(a)
        {
            return (Some(p), d, b.clone());
        }
        if let Some((p, d)) = parse_binder_tcb(b)
            && !d.pi_scaled
            && is_query_problem_tcb(a)
            && !is_query_problem_tcb(b)
        {
            return (Some(p), d, a.clone());
        }
    }
    if let Expr::System(items) = input
        && items.len() == 2
        && let Some((p, d)) = parse_binder_tcb(&items[0])
        && !d.pi_scaled
        && is_query_problem_tcb(&items[1])
        && !is_query_problem_tcb(&items[0])
    {
        return (Some(p), d, items[1].clone());
    }
    (None, VDomRange::all_reals(), input.clone())
}

pub(super) fn parse_core_tcb(expr: &Expr) -> Option<(VQKind, SymbolId, VDomRange, Expr)> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && args.len() == 2
    {
        let k = match name.as_str() {
            "forall_rel" => Some(VQKind::ForAll),
            "exists_rel" => Some(VQKind::Exists),
            "nexists_rel" => Some(VQKind::NotExists),
            "exists_uniq_rel" => Some(VQKind::ExistsUnique),
            _ => None,
        };
        if let Some(kind) = k {
            let (x, d) = parse_binder_tcb(&args[0])?;
            return Some((kind, x, d, args[1].clone()));
        }
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    parse_card_tcb(*op, l, r)
        .or_else(|| parse_set_eq_tcb(*op, l, r))
        .or_else(|| parse_opt_tcb(*op, l, r))
}

fn parse_card_tcb(op: RelOp, l: &Expr, r: &Expr) -> Option<(VQKind, SymbolId, VDomRange, Expr)> {
    let (inner, eff_op, target) = match (fc_tcb(l, "card_set", 1), as_i64_tcb(r)) {
        (Some([i]), Some(n)) if n >= 0 => (i, op, usize::try_from(n).ok()?),
        _ => match (as_i64_tcb(l), fc_tcb(r, "card_set", 1)) {
            (Some(n), Some([i])) if n >= 0 => (i, flip_op(op), usize::try_from(n).ok()?),
            _ => return None,
        },
    };
    let [b, body] = fc_tcb(inner, "set_builder", 2)? else {
        return None;
    };
    let (x, d) = parse_binder_tcb(b)?;
    Some((VQKind::Card(eff_op, target), x, d, body.clone()))
}

fn parse_set_eq_tcb(op: RelOp, l: &Expr, r: &Expr) -> Option<(VQKind, SymbolId, VDomRange, Expr)> {
    if op != RelOp::Eq {
        return None;
    }
    let (sb, rhs) = if fc_tcb(l, "set_builder", 2).is_some() {
        (l, r)
    } else if fc_tcb(r, "set_builder", 2).is_some() {
        (r, l)
    } else {
        return None;
    };
    let [b, body] = fc_tcb(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, d) = parse_binder_tcb(b)?;
    if fc_tcb(rhs, "set_R", 1).is_some() && d.is_all_reals() {
        return Some((VQKind::ForAll, x, d, body.clone()));
    }
    if fc_tcb(rhs, "set_empty", 1).is_some() {
        return Some((VQKind::NotExists, x, d, body.clone()));
    }
    None
}

fn parse_opt_tcb(op: RelOp, l: &Expr, r: &Expr) -> Option<(VQKind, SymbolId, VDomRange, Expr)> {
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (is_min, opt_a, eff, rhs) = match (l, r) {
        (
            Expr::FuncCall {
                name,
                order: 0,
                args,
            },
            o,
        ) if matches!(name.as_str(), "opt_min" | "opt_max") && args.len() == 2 => {
            (name.as_str() == "opt_min", args.as_slice(), op, o)
        }
        (
            o,
            Expr::FuncCall {
                name,
                order: 0,
                args,
            },
        ) if matches!(name.as_str(), "opt_min" | "opt_max") && args.len() == 2 => {
            (name.as_str() == "opt_min", args.as_slice(), flip_op(op), o)
        }
        _ => return None,
    };
    let (x, d) = parse_binder_tcb(&opt_a[0])?;
    if d.lo.is_none() || d.hi.is_none() {
        return None;
    }
    let kind = match (is_min, eff) {
        (true, RelOp::Lt | RelOp::Le) | (false, RelOp::Gt | RelOp::Ge) => VQKind::Exists,
        (true, RelOp::Gt | RelOp::Ge) | (false, RelOp::Lt | RelOp::Le) => VQKind::ForAll,
        _ => return None,
    };
    Some((kind, x, d, Expr::rel(eff, opt_a[1].clone(), rhs.clone())))
}

fn parse_binder_tcb(expr: &Expr) -> Option<(SymbolId, VDomRange)> {
    if let Expr::Symbol(s) = expr {
        return Some((s.clone(), VDomRange::all_reals()));
    }
    if let Some([v, d]) = fc_tcb(expr, "set_in", 2)
        && let Expr::Symbol(s) = v
    {
        return Some((s.clone(), parse_dom_tcb(d)?));
    }
    if let Expr::Rel(op, l, r) = expr {
        let syms = expr.free_symbols();
        if syms.len() != 1 {
            return None;
        }
        let s = syms.into_iter().next()?;
        let diff = Expr::add(vec![
            (**l).clone(),
            Expr::mul(vec![Expr::int(-1), (**r).clone()]),
        ]);
        let u = UniPoly::from_expr(&diff, &s).ok()??;
        if u.degree() != Some(1) {
            return None;
        }
        let lead = u.coeff(1);
        let root = u.coeff(0).neg_val().checked_div(&lead).ok()?;
        let eff = if lead.is_negative() {
            flip_op(*op)
        } else {
            *op
        };
        let mut dom = VDomRange::all_reals();
        match eff {
            RelOp::Gt => dom.lo = Some((root, false)),
            RelOp::Ge => dom.lo = Some((root, true)),
            RelOp::Lt => dom.hi = Some((root, false)),
            RelOp::Le => dom.hi = Some((root, true)),
            RelOp::Neq => dom.excl.push(root),
            RelOp::Eq => return None,
        }
        return Some((s, dom));
    }
    None
}

fn parse_dom_tcb(expr: &Expr) -> Option<VDomRange> {
    if fc_tcb(expr, "set_R", 1).is_some() {
        return Some(VDomRange::all_reals());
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
    let (li, hi) = match name.as_str() {
        "interval_oo" => (false, false),
        "interval_cc" => (true, true),
        "interval_co" => (true, false),
        "interval_oc" => (false, true),
        _ => return None,
    };
    let (lo_o, lo_pi) = parse_ep_tcb(&args[0], true)?;
    let (hi_o, hi_pi) = parse_ep_tcb(&args[1], false)?;
    let pi_scaled = lo_pi || hi_pi;
    if pi_scaled {
        let lo = match (&lo_o, lo_pi) {
            (None, _) => None,
            (Some(r), true) => Some((r.clone(), li)),
            (Some(r), false) if r.is_zero() => Some((Rat::zero(), li)),
            _ => return None,
        };
        let hi_b = match (&hi_o, hi_pi) {
            (None, _) => None,
            (Some(r), true) => Some((r.clone(), hi)),
            (Some(r), false) if r.is_zero() => Some((Rat::zero(), hi)),
            _ => return None,
        };
        return Some(VDomRange {
            lo,
            hi: hi_b,
            pi_scaled: true,
            excl: Vec::new(),
        });
    }
    Some(VDomRange {
        lo: lo_o.map(|r| (r, li)),
        hi: hi_o.map(|r| (r, hi)),
        pi_scaled: false,
        excl: Vec::new(),
    })
}

fn parse_ep_tcb(expr: &Expr, is_lo: bool) -> Option<(Option<Rat>, bool)> {
    if matches!(expr, Expr::Const(MathConst::Infinity)) {
        return (!is_lo).then_some((None, false));
    }
    if matches!(
        expr,
        Expr::Mul(xs) if xs.len() == 2
            && xs.iter().any(|e| as_i64_tcb(e) == Some(-1))
            && xs.iter().any(|e| matches!(e, Expr::Const(MathConst::Infinity)))
    ) {
        return is_lo.then_some((None, false));
    }
    if let Some(r) = as_rat_tcb(expr) {
        return Some((Some(r), false));
    }
    Some((Some(pi_multiple_rat_tcb(expr)?), true))
}

pub(super) fn fc_tcb<'a>(expr: &'a Expr, want: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == want && args.len() == arity => Some(args.as_slice()),
        _ => None,
    }
}
