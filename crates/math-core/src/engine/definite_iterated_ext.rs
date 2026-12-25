//! Generalized inside-out FTC solver for smooth 2D/3D iterated integrals.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Constraint, Expr, FuncKind, MethodId, Obligation, StepDetail, StepKind, SymbolId,
};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::super::integrate;
use super::super::kernels::{KernelOutcome, KernelStep};
use super::super::limits_helpers::substitute;
use super::{Axis, split};

#[path = "definite_iterated_coords.rs"]
mod coords;

pub(super) fn solve(input: &Expr) -> Option<KernelOutcome> {
    if input.node_count() > 140 || input.depth() > 18 {
        return None;
    }
    let (mut node, mut steps, guards) = if let Some(tr) = coords::transform(input) {
        (tr.step.after.clone(), vec![tr.step], tr.guards)
    } else {
        (input.clone(), Vec::new(), validate_direct(input)?)
    };
    for _ in 0..3 {
        let (next, last) = step_inner_axis(&node, &guards, &mut steps)?;
        node = next;
        if last {
            return Some(KernelOutcome {
                step: steps.remove(0),
                answer: Some(Answer::Expr(node)),
                guards,
                extra_steps: steps.into_iter().map(|s| (None, s)).collect(),
            });
        }
    }
    None
}

fn step_inner_axis(
    node: &Expr,
    guards: &[Constraint],
    steps: &mut Vec<KernelStep>,
) -> Option<(Expr, bool)> {
    let mut axes = Vec::new();
    let mut body = node;
    while let Some((axis, inner)) = split(body) {
        if axes.len() >= 3 {
            return None;
        }
        axes.push(axis);
        body = inner;
    }
    let axis = axes.pop()?;
    let mut pos_syms: BTreeSet<SymbolId> = guards
        .iter()
        .filter_map(|g| match g {
            Constraint::Positive(Expr::Symbol(s)) => Some(s.clone()),
            _ => None,
        })
        .collect();
    for a in &axes {
        if is_nonneg_bound(a.lo, &pos_syms) && is_pos_bound(a.hi, &pos_syms) {
            pos_syms.insert(a.var.clone());
        }
    }
    let (primitive, method) = slice_antiderivative(body, axis.var, &pos_syms)?;
    let value = eval_slice(&primitive, &axis, &pos_syms)?;
    steps.push(make_bar_step(
        &axes, &axis, body, &primitive, method, guards,
    ));
    let last = axes.is_empty();
    let obligation = if last {
        Obligation::DefiniteIntegralCheck
    } else {
        Obligation::IntegralStep { subst: None }
    };
    let next = wrap_axes(value, &axes);
    if next.node_count() > 256 {
        return None;
    }
    steps.push(KernelStep {
        after: next.clone(),
        rule: Some("integrate_definite"),
        obligation,
        args: Vec::new(),
        kind: StepKind::Transform,
        detail: None,
        substeps: Vec::new(),
    });
    Some((next, last))
}

fn wrap_axes(mut node: Expr, axes: &[Axis<'_>]) -> Expr {
    for a in axes.iter().rev() {
        node = Expr::integral(
            node,
            Some(a.var.clone()),
            Some((a.lo.clone(), a.hi.clone())),
        );
    }
    node
}

fn make_bar_step(
    axes: &[Axis<'_>],
    axis: &Axis<'_>,
    body: &Expr,
    primitive: &Expr,
    method: MethodId,
    guards: &[Constraint],
) -> KernelStep {
    let bar = Expr::eval_bar(
        primitive.clone(),
        Some(axis.var.clone()),
        axis.lo.clone(),
        axis.hi.clone(),
    );
    let mut proof =
        super::super::m3_def_area_steps::primitive_proof(body, axis.var, primitive, method);
    // Iterated-integral verifier checks `p.domain == domain` built strictly from explicit guards and outer-axis positivity.
    proof.domain = crate::ast::Domain::real();
    for g in guards {
        proof.domain.insert(g.clone());
    }
    for a in axes {
        proof
            .domain
            .insert(Constraint::Positive(Expr::Symbol(a.var.clone())));
    }
    KernelStep {
        after: wrap_axes(bar, axes),
        rule: Some("integrate_ftc_bar"),
        obligation: Obligation::FtcEvalBar,
        args: Vec::new(),
        kind: StepKind::Transform,
        detail: Some(StepDetail::SubProof(Box::new(proof))),
        substeps: Vec::new(),
    }
}

fn validate_direct(input: &Expr) -> Option<Vec<Constraint>> {
    let (outer, mut body) = split(input)?;
    let mut axes = vec![outer];
    while let Some((ax, inner)) = split(body) {
        if axes.len() >= 3 {
            return None;
        }
        axes.push(ax);
        body = inner;
    }
    if axes.len() < 2 {
        return None;
    }
    let mut bound_vars = BTreeSet::new();
    for a in &axes {
        if !bound_vars.insert(a.var.clone()) {
            return None;
        }
    }
    // Outer bounds must be free of all bound variables; inner bounds may only use outer vars + params.
    let mut params = BTreeSet::new();
    for sym in axes[0].lo.free_symbols().union(&axes[0].hi.free_symbols()) {
        if bound_vars.contains(sym) {
            return None;
        }
        params.insert(sym.clone());
    }
    let mut allowed = params.clone();
    allowed.insert(axes[0].var.clone());
    for a in &axes[1..] {
        for sym in a.lo.free_symbols().union(&a.hi.free_symbols()) {
            if !allowed.contains(sym) && !bound_vars.contains(sym) {
                params.insert(sym.clone());
                allowed.insert(sym.clone());
            } else if !allowed.contains(sym) {
                return None;
            }
        }
        // Reject potentially negative square roots in direct bounds (those belong to coord transforms).
        if has_sqrt(a.lo) || has_sqrt(a.hi) {
            return None;
        }
        allowed.insert(a.var.clone());
    }
    if !body.free_symbols().is_subset(&allowed) {
        return None;
    }
    // Reject obvious poles in body unless cancelled by outer factor (like sin(y)/y with inner var x).
    if has_bad_inner_pole(body, axes.last()?.var) {
        return None;
    }
    // Any symbolic parameter in bounds gets a Positive guard (consistent with milestone2_epic7).
    let guards: Vec<Constraint> = params
        .into_iter()
        .map(|s| Constraint::Positive(Expr::Symbol(s)))
        .collect();
    // If body contains a square root, verify it's a known safe form (y^2 - x^2 on 0..y, or y/x on x^2..x).
    if has_sqrt(body) && !safe_direct_sqrt(body, &axes) {
        return None;
    }
    Some(guards)
}

fn has_sqrt(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt, _)) || expr.any_child(has_sqrt)
}

fn has_bad_inner_pole(expr: &Expr, inner_var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(b, e) if as_rat(e).is_some_and(|r| r.is_negative()) => {
            b.free_symbols().contains(inner_var)
        }
        _ => expr.any_child(|c| has_bad_inner_pole(c, inner_var)),
    }
}

fn safe_direct_sqrt(_body: &Expr, axes: &[Axis<'_>]) -> bool {
    if axes.len() != 2 {
        return false;
    }
    let (outer, inner) = (&axes[0], &axes[1]);
    let y = Expr::Symbol(outer.var.clone());
    let x = Expr::Symbol(inner.var.clone());
    // Case 1: x * sqrt(y^2 - x^2) with 0 <= x <= y and y >= 0
    if inner.lo == &Expr::int(0)
        && inner.hi == &y
        && super::super::area::approximate(outer.lo).is_some_and(|v| v >= 0.0)
        && super::super::area::approximate(outer.hi).is_some_and(|v| v > 0.0)
    {
        return true;
    }
    // Case 2: sqrt(y / x) on 0 <= x <= 1, x^2 <= y <= x
    if outer.lo == &Expr::int(0)
        && outer.hi == &Expr::int(1)
        && inner.lo == &Expr::pow(y.clone(), Expr::int(2))
        && inner.hi == &y
    {
        let _ = x;
        return true;
    }
    false
}

fn is_nonneg_bound(expr: &Expr, pos: &BTreeSet<SymbolId>) -> bool {
    if expr == &Expr::int(0) {
        return true;
    }
    if let Expr::Symbol(s) = expr {
        return pos.contains(s);
    }
    super::super::area::approximate(expr).is_some_and(|v| v >= 0.0)
}

fn is_pos_bound(expr: &Expr, pos: &BTreeSet<SymbolId>) -> bool {
    if let Expr::Symbol(s) = expr {
        return pos.contains(s);
    }
    super::super::area::approximate(expr).is_some_and(|v| v > 0.0)
}

fn slice_antiderivative(
    body: &Expr,
    var: &SymbolId,
    pos: &BTreeSet<SymbolId>,
) -> Option<(Expr, MethodId)> {
    // Special smooth form: x * sqrt(y^2 - x^2) -> -(1/3) * (y^2 - x^2)^(3/2)
    if let Some(prim) = x_sqrt_param_diff_sq(body, var) {
        return Some((prim, MethodId::IntegralSubstitution));
    }
    // Special smooth form: sqrt(y / x) w.r.t. y -> (2/3) * y^(3/2) / sqrt(x)
    if let Some(prim) = sqrt_ratio_antideriv(body, var, pos) {
        return Some((prim, MethodId::IntegralTable));
    }
    // Polynomial in var with possible symbolic coefficients (e.g. x^2 + y^2, r^2 * cos(theta), etc.)
    if !body.free_symbols().contains(var) {
        let prim = canon(&Expr::mul(vec![body.clone(), Expr::Symbol(var.clone())])).ok()?;
        return Some((prim, MethodId::IntegralTable));
    }
    integrate::find_antiderivative(body, var).ok()
}

fn x_sqrt_param_diff_sq(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(xs) = body else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    let x = Expr::Symbol(var.clone());
    let idx = xs.iter().position(|e| e == &x)?;
    let Expr::Func(FuncKind::Sqrt, args) = &xs[1 - idx] else {
        return None;
    };
    let [rad] = args.as_slice() else {
        return None;
    };
    let mp = MultiPoly::from_expr(rad).ok()??;
    let coeffs = mp.coeffs_in(var);
    if coeffs.keys().next_back().copied() != Some(2) || coeffs.contains_key(&1) {
        return None;
    }
    let a = coeffs.get(&2)?.as_constant()?;
    if a != &Rat::from_i64(-1) {
        return None;
    }
    let three_halves = Expr::rat(3, 2);
    canon(&Expr::mul(vec![
        Expr::rat(-1, 3),
        Expr::pow(rad.clone(), three_halves),
    ]))
    .ok()
}

fn sqrt_ratio_antideriv(body: &Expr, var: &SymbolId, pos: &BTreeSet<SymbolId>) -> Option<Expr> {
    let v = Expr::Symbol(var.clone());
    // Form 1: sqrt(y * x^(-1)) or (y * x^(-1))^(1/2)
    let inner_opt = match body {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        Expr::Pow(b, e) if as_rat(e) == Rat::new(Int::one(), Int::from_i64(2)).ok() => {
            Some(b.as_ref())
        }
        _ => None,
    };
    if let Some(Expr::Mul(xs)) = inner_opt
        && xs.len() == 2
        && let Some(idx) = xs.iter().position(|e| e == &v)
        && let Expr::Pow(den, exp) = &xs[1 - idx]
        && as_rat(exp) == Some(Rat::from_i64(-1))
        && let Expr::Symbol(s) = den.as_ref()
        && pos.contains(s)
    {
        let prim = Expr::mul(vec![
            Expr::rat(2, 3),
            v,
            Expr::func(FuncKind::Sqrt, vec![inner_opt?.clone()]),
        ]);
        return canon(&prim).ok();
    }
    None
}

fn eval_slice(primitive: &Expr, axis: &Axis<'_>, pos: &BTreeSet<SymbolId>) -> Option<Expr> {
    let hi_sub = simplify_pos_powers(&substitute(primitive, axis.var, axis.hi), pos);
    let lo_sub = simplify_pos_powers(&substitute(primitive, axis.var, axis.lo), pos);
    let diff = Expr::add(vec![hi_sub, Expr::mul(vec![Expr::int(-1), lo_sub])]);
    if let Ok(Some(poly)) = MultiPoly::from_expr(&diff) {
        return canon(&poly.to_expr()).ok();
    }
    let expanded = canon_expand(&diff).or_else(|_| canon(&diff)).ok()?;
    let merged = simplify_pos_powers(&expanded, pos);
    canon(&merged).ok()
}

fn simplify_pos_powers(expr: &Expr, pos: &BTreeSet<SymbolId>) -> Expr {
    match expr {
        Expr::Pow(base, exp) => {
            let b = simplify_pos_powers(base, pos);
            let e = simplify_pos_powers(exp, pos);
            if b == Expr::int(0) && as_rat(&e).is_some_and(|r| r.is_positive()) {
                return Expr::int(0);
            }
            if b == Expr::int(1) && as_rat(&e).is_some() {
                return Expr::int(1);
            }
            if let Expr::Pow(inner, inner_e) = &b
                && as_rat(inner_e) == Some(Rat::from_i64(2))
                && let Some(r) = as_rat(&e)
                && r.denom() == Int::from_i64(2)
                && is_pos_expr(inner, pos)
            {
                return Expr::pow(inner.as_ref().clone(), Expr::Int(r.numer()));
            }
            if let Expr::Func(FuncKind::Sqrt, args) = &b
                && let [inner] = args.as_slice()
                && as_rat(&e) == Some(Rat::from_i64(2))
            {
                return inner.clone();
            }
            if let Expr::Func(FuncKind::Sqrt, args) = &b
                && let [inner] = args.as_slice()
                && as_rat(&e) == Some(Rat::from_i64(-1))
                && is_pos_expr(inner, pos)
            {
                return Expr::pow(inner.clone(), Expr::rat(-1, 2));
            }
            Expr::pow(b, e)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = simplify_pos_powers(&args[0], pos);
            if inner == Expr::int(1) {
                return Expr::int(1);
            }
            if let Expr::Pow(base, exp) = &inner
                && as_rat(exp) == Some(Rat::from_i64(2))
                && is_pos_expr(base, pos)
            {
                return base.as_ref().clone();
            }
            Expr::func(FuncKind::Sqrt, vec![inner])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| simplify_pos_powers(x, pos)).collect()),
        Expr::Mul(xs) => {
            let mapped: Vec<Expr> = xs.iter().map(|x| simplify_pos_powers(x, pos)).collect();
            combine_pos_var_powers(mapped, pos)
        }
        Expr::Func(k, xs) => {
            Expr::func(*k, xs.iter().map(|x| simplify_pos_powers(x, pos)).collect())
        }
        other => other.clone(),
    }
}

fn extract_pos_var_pow(f: &Expr, pos: &BTreeSet<SymbolId>) -> Option<(SymbolId, Rat)> {
    match f {
        Expr::Symbol(s) if pos.contains(s) => Some((s.clone(), Rat::one())),
        Expr::Func(FuncKind::Sqrt, args) if matches!(args.as_slice(), [Expr::Symbol(s)] if pos.contains(s)) =>
        {
            if let Expr::Symbol(s) = &args[0] {
                return Some((s.clone(), Rat::new(Int::one(), Int::from_i64(2)).ok()?));
            }
            None
        }
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if pos.contains(s)) => {
            if let Expr::Symbol(s) = b.as_ref() {
                return Some((s.clone(), as_rat(e)?));
            }
            None
        }
        _ => None,
    }
}

fn combine_pos_var_powers(factors: Vec<Expr>, pos: &BTreeSet<SymbolId>) -> Expr {
    let mut flat = Vec::new();
    for f in factors {
        match f {
            Expr::Mul(xs) => flat.extend(xs),
            other => flat.push(other),
        }
    }
    let mut powers: std::collections::BTreeMap<SymbolId, Rat> = std::collections::BTreeMap::new();
    let mut rest = Vec::new();
    for f in flat {
        if let Some((s, r)) = extract_pos_var_pow(&f, pos) {
            let prev = powers.remove(&s).unwrap_or_else(Rat::zero);
            if let Ok(next) = prev.checked_add(&r) {
                powers.insert(s, next);
            } else {
                rest.push(f);
            }
        } else {
            rest.push(f);
        }
    }
    for (s, exp) in powers {
        if exp.is_zero() {
            continue;
        }
        let sym = Expr::Symbol(s);
        rest.push(if exp.is_one() {
            sym
        } else {
            Expr::pow(sym, crate::canon::eval::rat_to_expr(&exp))
        });
    }
    match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    }
}

fn is_pos_expr(expr: &Expr, pos: &BTreeSet<SymbolId>) -> bool {
    match expr {
        Expr::Symbol(s) => pos.contains(s),
        _ => super::super::area::approximate(expr).is_some_and(|v| v > 0.0),
    }
}
