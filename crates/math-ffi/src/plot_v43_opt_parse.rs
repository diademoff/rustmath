//! AST and witness extraction for v4.3.0 1D optimization plots.

use std::collections::BTreeSet;

use math_core::ast::{Answer, Completeness, Expr, PeriodicFamily, RelOp, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto_plot::PLOT_MICRO_SCALE;
use crate::plot_v43::{collect_math_symbols, eval_expr_micros, func_call_args, rewrite_for_eval};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OptKind {
    Min,
    Max,
    ArgMin,
    ArgMax,
}

impl OptKind {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "opt_min" => Some(Self::Min),
            "opt_max" => Some(Self::Max),
            "opt_argmin" => Some(Self::ArgMin),
            "opt_argmax" => Some(Self::ArgMax),
            _ => None,
        }
    }

    pub(crate) fn is_min(self) -> bool {
        matches!(self, Self::Min | Self::ArgMin)
    }

    fn is_arg(self) -> bool {
        matches!(self, Self::ArgMin | Self::ArgMax)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct OptSpec {
    pub(crate) kind: OptKind,
    pub(crate) var: SymbolId,
    pub(crate) lo: Option<(Expr, bool)>,
    pub(crate) hi: Option<(Expr, bool)>,
    pub(crate) discrete_nat: bool,
    pub(crate) obj: Expr,
}

type ParsedDomain = (SymbolId, Option<(Expr, bool)>, Option<(Expr, bool)>, bool);

pub(crate) fn parse_paired_opt(expr: &Expr) -> Option<(OptSpec, OptSpec)> {
    let [a, b] = func_call_args(expr, "tuple_expr", 2)? else {
        return None;
    };
    let (sa, sb) = (parse_univar_opt(a)?, parse_univar_opt(b)?);
    if sa.var == sb.var
        && sa.obj == sb.obj
        && !sa.kind.is_arg()
        && !sb.kind.is_arg()
        && sa.kind.is_min() != sb.kind.is_min()
    {
        Some((sa, sb))
    } else {
        None
    }
}

pub(crate) fn parse_univar_opt(expr: &Expr) -> Option<OptSpec> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [spec, obj] = args.as_slice() else {
        return None;
    };
    if matches!(obj, Expr::FuncCall { name, .. } if name.as_str() == "set_builder") {
        return None;
    }
    let (var, lo, hi, discrete_nat) = parse_opt_domain(spec)?;
    let mut syms = BTreeSet::new();
    collect_math_symbols(obj, &mut syms);
    if !syms.is_empty() && syms.iter().any(|s| s != &var) {
        return None;
    }
    Some(OptSpec {
        kind,
        var,
        lo,
        hi,
        discrete_nat,
        obj: obj.clone(),
    })
}

fn parse_opt_domain(spec: &Expr) -> Option<ParsedDomain> {
    if let Expr::Symbol(var) = spec {
        return Some((var.clone(), None, None, false));
    }
    if let Some((var, lo, hi)) = parse_chained_bounds(spec) {
        return Some((var, lo, hi, false));
    }
    if let Expr::Rel(op, l, r) = spec {
        let (var, lo, hi) = parse_single_bound(*op, l, r)?;
        return Some((var, lo, hi, false));
    }
    if let Some([Expr::Symbol(var), set_expr]) = func_call_args(spec, "set_in", 2) {
        return parse_set_domain(var, set_expr);
    }
    None
}

fn parse_set_domain(var: &SymbolId, set_expr: &Expr) -> Option<ParsedDomain> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = set_expr
    else {
        return None;
    };
    let iv = |a: &Expr, li: bool, b: &Expr, hi: bool| {
        Some((
            var.clone(),
            Some((a.clone(), li)),
            Some((b.clone(), hi)),
            false,
        ))
    };
    match (name.as_str(), args.as_slice()) {
        ("set_R", _) => Some((var.clone(), None, None, false)),
        ("set_N", _) => Some((var.clone(), Some((Expr::int(1), true)), None, true)),
        ("interval_cc", [a, b]) => iv(a, true, b, true),
        ("interval_oo", [a, b]) => iv(a, false, b, false),
        ("interval_co", [a, b]) => iv(a, true, b, false),
        ("interval_oc", [a, b]) => iv(a, false, b, true),
        ("set_diff", [Expr::FuncCall { name, .. }, _]) if name.as_str() == "set_R" => {
            Some((var.clone(), None, None, false))
        }
        _ => None,
    }
}

fn is_const_expr(expr: &Expr) -> bool {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    syms.is_empty()
}

type VarBounds = (SymbolId, Option<(Expr, bool)>, Option<(Expr, bool)>);
type OptWitnessSet = (Expr, i64, Vec<(i64, Expr)>);

fn parse_chained_bounds(expr: &Expr) -> Option<VarBounds> {
    let Expr::Rel(op2, left, hi) = expr else {
        return None;
    };
    let Expr::Rel(op1, lo, mid) = left.as_ref() else {
        return None;
    };
    let Expr::Symbol(var) = mid.as_ref() else {
        return None;
    };
    if !is_const_expr(lo) || !is_const_expr(hi) {
        return None;
    }
    match (op1, op2) {
        (RelOp::Lt | RelOp::Le, RelOp::Lt | RelOp::Le) => Some((
            var.clone(),
            Some(((**lo).clone(), *op1 == RelOp::Le)),
            Some(((**hi).clone(), *op2 == RelOp::Le)),
        )),
        (RelOp::Gt | RelOp::Ge, RelOp::Gt | RelOp::Ge) => Some((
            var.clone(),
            Some(((**hi).clone(), *op2 == RelOp::Ge)),
            Some(((**lo).clone(), *op1 == RelOp::Ge)),
        )),
        _ => None,
    }
}

fn parse_single_bound(op: RelOp, l: &Expr, r: &Expr) -> Option<VarBounds> {
    let flip = |o: RelOp| match o {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    };
    let (var, c, eff) = match (l, r) {
        (Expr::Symbol(v), val) if is_const_expr(val) => (v, val, op),
        (val, Expr::Symbol(v)) if is_const_expr(val) => (v, val, flip(op)),
        _ => return None,
    };
    match eff {
        RelOp::Ge | RelOp::Gt => Some((var.clone(), Some((c.clone(), eff == RelOp::Ge)), None)),
        RelOp::Le | RelOp::Lt => Some((var.clone(), None, Some((c.clone(), eff == RelOp::Le)))),
        _ => None,
    }
}

pub(crate) fn extract_opt_witnesses(solution: &Solution, spec: &OptSpec) -> Option<OptWitnessSet> {
    let step_arg = solution.steps.last().and_then(|s| s.args.first());
    if !spec.kind.is_arg() {
        let Answer::Expr(val_expr) = &solution.answer else {
            return None;
        };
        let witness = step_arg?;
        let wx = eval_expr_micros(witness)?;
        let opt_y = eval_expr_micros(val_expr)?;
        return Some((val_expr.clone(), opt_y, vec![(wx, witness.clone())]));
    }
    match &solution.answer {
        Answer::Expr(x_expr) => {
            let wx = eval_expr_micros(x_expr)?;
            let val_expr = step_arg.cloned().unwrap_or_else(|| spec.obj.clone());
            let opt_y = step_arg
                .and_then(eval_expr_micros)
                .or_else(|| fixed_eval::eval(&rewrite_for_eval(&spec.obj), &spec.var, wx).ok())?;
            Some((val_expr, opt_y, vec![(wx, x_expr.clone())]))
        }
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if !roots.is_empty() => {
            let val_expr = step_arg?;
            let opt_y = eval_expr_micros(val_expr)?;
            let pts: Vec<(i64, Expr)> = roots
                .iter()
                .filter_map(|r| Some((eval_expr_micros(&r.expr)?, r.expr.clone())))
                .collect();
            (!pts.is_empty()).then_some((val_expr.clone(), opt_y, pts))
        }
        Answer::PeriodicSet {
            families,
            completeness: Completeness::Complete,
            ..
        } if !families.is_empty() => {
            let val_expr = step_arg?;
            let opt_y = eval_expr_micros(val_expr)?;
            let pts = expand_periodic_witnesses(families);
            (!pts.is_empty()).then_some((val_expr.clone(), opt_y, pts))
        }
        _ => None,
    }
}

fn expand_periodic_witnesses(families: &[PeriodicFamily]) -> Vec<(i64, Expr)> {
    let limit = 7 * PLOT_MICRO_SCALE;
    let mut out: Vec<(i64, Expr)> = Vec::new();
    for fam in families {
        let (Some(base), Some(period)) =
            (eval_expr_micros(&fam.base), eval_expr_micros(&fam.period))
        else {
            continue;
        };
        if period <= 0 {
            continue;
        }
        for k in -2_i64..=2 {
            let Some(x) = base.checked_add(period.saturating_mul(k)) else {
                continue;
            };
            if x.abs() <= limit && !out.iter().any(|&(px, _)| (px - x).abs() < 10) {
                let expr = shifted_periodic_expr(fam, k);
                out.push((x, expr));
            }
        }
    }
    out.sort_by_key(|&(x, _)| x);
    out.truncate(6);
    out
}

fn shifted_periodic_expr(fam: &PeriodicFamily, k: i64) -> Expr {
    match k {
        0 => fam.base.clone(),
        1 => Expr::add(vec![fam.base.clone(), fam.period.clone()]),
        _ => Expr::add(vec![
            fam.base.clone(),
            Expr::mul(vec![Expr::int(k), fam.period.clone()]),
        ]),
    }
}
