//! Parsing, relation flattening, integer-domain extraction, and exact tuple testing.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::eval::rat_to_expr;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::verify::compare_verify::prove_real_ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum IntKind {
    /// Any integer `Z`.
    Int,
    /// Positive integer `N = {1, 2, ...}`.
    PosInt,
    /// Non-negative integer `Z0 = {0, 1, 2, ...}`.
    NonNegInt,
    /// Unconstrained real/rational variable.
    Real,
}

impl IntKind {
    pub(super) fn accepts_int(self, v: i64) -> bool {
        match self {
            Self::Int | Self::Real => true,
            Self::PosInt => v >= 1,
            Self::NonNegInt => v >= 0,
        }
    }

    pub(super) fn min_int(self) -> Option<i64> {
        match self {
            Self::PosInt => Some(1),
            Self::NonNegInt => Some(0),
            Self::Int | Self::Real => None,
        }
    }
}

pub(super) struct DiophProblem {
    pub(super) vars: Vec<SymbolId>,
    pub(super) kinds: BTreeMap<SymbolId, IntKind>,
    pub(super) rels: Vec<Expr>,
}

impl DiophProblem {
    pub(super) fn var_kind(&self, var: &SymbolId) -> IntKind {
        self.kinds.get(var).copied().unwrap_or(IntKind::Real)
    }

    pub(super) fn all_integer(&self) -> bool {
        self.vars.iter().all(|v| self.var_kind(v) != IntKind::Real)
    }
}

/// Parses a Diophantine `System` or `eval_where(..., System)` problem.
pub(super) fn parse_dioph_problem(input: &Expr) -> Option<DiophProblem> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
        && name.as_str() == "eval_where"
        && args.len() == 2
        && let Expr::System(items) = &args[1]
    {
        return parse_eval_where_dioph(&args[0], items);
    }
    let Expr::System(items) = input else {
        return None;
    };
    parse_system_items(items, &[])
}

fn parse_eval_where_dioph(target: &Expr, items: &[Expr]) -> Option<DiophProblem> {
    let target_syms = extract_target_symbols(target)?;
    if target_syms.is_empty() {
        return None;
    }
    let mut prob = parse_system_items(items, &target_syms)?;
    let explicit_kind = prob.kinds.values().copied().find(|k| *k != IntKind::Real)?;
    for sym in &target_syms {
        prob.kinds.entry(sym.clone()).or_insert(explicit_kind);
    }
    Some(prob)
}

fn extract_target_symbols(target: &Expr) -> Option<Vec<SymbolId>> {
    match target {
        Expr::Symbol(s) => Some(vec![s.clone()]),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "tuple_expr" => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                let Expr::Symbol(s) = a else {
                    return None;
                };
                out.push(s.clone());
            }
            Some(out)
        }
        _ => None,
    }
}

fn parse_system_items(items: &[Expr], extra_vars: &[SymbolId]) -> Option<DiophProblem> {
    let mut kinds = BTreeMap::new();
    let mut rels = Vec::new();
    for item in items {
        if let Some(entries) = parse_set_in_int(item) {
            for (sym, kind) in entries {
                kinds.insert(sym, kind);
            }
        } else if !flatten_rel(item, &mut rels) {
            return None;
        }
    }
    if rels.is_empty() {
        return None;
    }
    let mut all_syms = BTreeSet::new();
    for r in &rels {
        all_syms.extend(r.free_symbols());
    }
    for s in extra_vars {
        all_syms.insert(s.clone());
    }
    if all_syms.is_empty() || all_syms.len() > 4 {
        return None;
    }
    let vars: Vec<SymbolId> = all_syms.into_iter().collect();
    if kinds.is_empty() {
        if !is_implicit_int_two_disk(&vars, &rels) {
            return None;
        }
        for v in &vars {
            kinds.insert(v.clone(), IntKind::Int);
        }
    }
    Some(DiophProblem { vars, kinds, rels })
}

fn is_implicit_int_two_disk(vars: &[SymbolId], rels: &[Expr]) -> bool {
    if vars.len() != 2 || rels.len() != 2 {
        return false;
    }
    let int_names = vars
        .iter()
        .all(|v| matches!(v.as_str(), "m" | "n" | "k" | "p" | "q"));
    if !int_names {
        return false;
    }
    rels.iter().all(|r| {
        matches!(r, Expr::Rel(RelOp::Lt | RelOp::Gt, l, rhs)
            if MultiPoly::from_expr(&diff_expr(l, rhs)).ok().flatten().is_some())
    })
}

pub(super) fn parse_set_in_int(expr: &Expr) -> Option<Vec<(SymbolId, IntKind)>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return None;
    }
    let kind = parse_int_set_name(&args[1])?;
    let syms = extract_target_symbols(&args[0])?;
    Some(syms.into_iter().map(|s| (s, kind)).collect())
}

fn parse_int_set_name(expr: &Expr) -> Option<IntKind> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    match name.as_str() {
        "set_Z" | "set_Z2" => Some(IntKind::Int),
        "set_N" => Some(IntKind::PosInt),
        "set_Z0" => Some(IntKind::NonNegInt),
        _ => None,
    }
}

pub(super) fn flatten_rel(expr: &Expr, out: &mut Vec<Expr>) -> bool {
    match expr {
        Expr::System(items) => items.iter().all(|it| flatten_rel(it, out)),
        Expr::Rel(op, lhs, rhs) => {
            if let Expr::Rel(inner_op, ll, lr) = lhs.as_ref() {
                return flatten_rel(&Expr::rel(*inner_op, (**ll).clone(), (**lr).clone()), out)
                    && flatten_rel(&Expr::rel(*op, (**lr).clone(), (**rhs).clone()), out);
            }
            if let Expr::Rel(inner_op, rl, rr) = rhs.as_ref() {
                return flatten_rel(&Expr::rel(*op, (**lhs).clone(), (**rl).clone()), out)
                    && flatten_rel(&Expr::rel(*inner_op, (**rl).clone(), (**rr).clone()), out);
            }
            out.push(expr.clone());
            true
        }
        _ => false,
    }
}

pub(super) fn diff_expr(a: &Expr, b: &Expr) -> Expr {
    Expr::add(vec![a.clone(), Expr::mul(vec![Expr::int(-1), b.clone()])])
}

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Add(items) => {
            let mut acc = Rat::zero();
            for item in items {
                acc = acc.checked_add(&const_rat(item)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = Rat::one();
            for item in items {
                acc = acc.checked_mul(&const_rat(item)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let b = const_rat(base)?;
            let e = const_rat(exp)?;
            if !e.is_integer() {
                return None;
            }
            let p = i32::try_from(e.numer().to_i64()?).ok()?;
            b.checked_pow(p).ok()
        }
        _ => None,
    }
}

pub(super) fn const_i64(expr: &Expr) -> Option<i64> {
    let r = const_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64()).flatten()
}

pub(super) fn floor_rat_i64(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}

pub(super) fn ceil_rat_i64(r: &Rat) -> Option<i64> {
    let neg_fl = floor_rat_i64(&r.neg_val())?;
    neg_fl.checked_neg()
}

/// Checks whether a rational assignment satisfies every relation in `prob` exactly.
pub(super) fn assignment_satisfies(prob: &DiophProblem, vals: &BTreeMap<SymbolId, Rat>) -> bool {
    for v in &prob.vars {
        let Some(r) = vals.get(v) else {
            return false;
        };
        let kind = prob.var_kind(v);
        if kind != IntKind::Real {
            if !r.is_integer() {
                return false;
            }
            let Some(iv) = r.numer().to_i64() else {
                return false;
            };
            if !kind.accepts_int(iv) {
                return false;
            }
        }
    }
    prob.rels.iter().all(|rel| rel_holds(rel, vals))
}

fn rel_holds(rel: &Expr, vals: &BTreeMap<SymbolId, Rat>) -> bool {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return false;
    };
    if let (Some(lv), Some(rv)) = (eval_exact_rat(lhs, vals), eval_exact_rat(rhs, vals)) {
        return match_rel_ord(*op, lv.cmp(&rv));
    }
    let mut ls = (**lhs).clone();
    let mut rs = (**rhs).clone();
    for (sym, val) in vals {
        let rep = rat_to_expr(val);
        ls = crate::verify::domain_check_substitute(&ls, sym, &rep);
        rs = crate::verify::domain_check_substitute(&rs, sym, &rep);
    }
    if !radicals_valid(&ls) || !radicals_valid(&rs) {
        return false;
    }
    let Some(ord) = prove_real_ordering(&ls, &rs, 0) else {
        return false;
    };
    match_rel_ord(*op, ord)
}

fn match_rel_ord(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

fn radicals_valid(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            eval_exact_rat(&args[0], &BTreeMap::new()).is_some_and(|r| !r.is_negative())
                && radicals_valid(&args[0])
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = const_i64(&args[0]).unwrap_or(0);
            let rad_ok = deg % 2 != 0
                || eval_exact_rat(&args[1], &BTreeMap::new()).is_some_and(|r| !r.is_negative());
            rad_ok && radicals_valid(&args[1])
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().all(radicals_valid),
        Expr::Pow(b, e) => radicals_valid(b) && radicals_valid(e),
        _ => true,
    }
}

pub(super) fn eval_exact_rat(expr: &Expr, vals: &BTreeMap<SymbolId, Rat>) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Symbol(s) => vals.get(s).cloned(),
        Expr::Add(items) => {
            let mut acc = Rat::zero();
            for it in items {
                acc = acc.checked_add(&eval_exact_rat(it, vals)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = Rat::one();
            for it in items {
                acc = acc.checked_mul(&eval_exact_rat(it, vals)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let bv = eval_exact_rat(b, vals)?;
            let ev = eval_exact_rat(e, vals)?;
            if !ev.is_integer() {
                return None;
            }
            bv.checked_pow(i32::try_from(ev.numer().to_i64()?).ok()?)
                .ok()
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            Some(eval_exact_rat(&args[0], vals)?.abs())
        }
        _ => None,
    }
}

pub(super) fn rat_map_to_expr_map(vals: &BTreeMap<SymbolId, Rat>) -> BTreeMap<SymbolId, Expr> {
    vals.iter()
        .map(|(k, v)| (k.clone(), rat_to_expr(v)))
        .collect()
}

/// Returns all positive divisors of `|n|` in ascending order (bounded for safety).
pub(super) fn positive_divisors(n: i64) -> Option<Vec<i64>> {
    let abs_n = n.unsigned_abs();
    if abs_n == 0 || abs_n > 10_000_000_000 {
        return None;
    }
    let mut small = Vec::new();
    let mut large = Vec::new();
    let mut d = 1u64;
    while d.saturating_mul(d) <= abs_n {
        if abs_n.is_multiple_of(d) {
            small.push(i64::try_from(d).ok()?);
            let q = abs_n / d;
            if q != d {
                large.push(i64::try_from(q).ok()?);
            }
        }
        d += 1;
    }
    large.reverse();
    small.extend(large);
    Some(small)
}

pub(super) fn floor_sqrt_i64(n: i64) -> Option<i64> {
    if n < 0 {
        return None;
    }
    let iv = Int::from_i64(n);
    let mut lo = 0i64;
    let mut hi = 3_037_000_499i64.min(n.saturating_add(1));
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if Int::from_i64(mid).checked_mul(&Int::from_i64(mid)).ok()? <= iv {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}
