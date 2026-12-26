//! Additional 2-variable trigonometric system routes: angle relations,
//! product-to-sum angle reduction, zero-product branching, mixed linear-atom
//! elimination, and sequential triangular systems.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::common::{
    diff_expr, flatten_add, flatten_mul, fold_trig_consts, fresh_params, map_expr, neg_expr,
    pi_expr, sub_var, sum_expr,
};
use super::eval::eval_f64_const;
use super::poly::{linearize_trig, solve_periodic_eq};
use super::sys::{SysOutcome, SysTuple, family_expr};
use super::sys_uv::solve_atom_eq;

pub(super) fn try_angle_rel_sys(
    eqs: &[Expr],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    for (li, oi) in [(0, 1), (1, 0)] {
        let Some(branches) = extract_angle_rel_branches(&eqs[li], &vars[0], &vars[1]) else {
            continue;
        };
        let mut tuples = Vec::new();
        let params = fresh_params(input, 2);
        for (target_v, other_v, expr_of_other) in branches {
            let sub_eq = fold_trig_consts(&sub_var(&eqs[oi], &target_v, &expr_of_other));
            for f in &solve_periodic_eq(&sub_eq, &other_v)? {
                let ov_e = family_expr(f, &params[0]);
                let mut t = BTreeMap::new();
                t.insert(other_v.clone(), ov_e.clone());
                t.insert(
                    target_v.clone(),
                    canon(&sub_var(&expr_of_other, &other_v, &ov_e)).ok()?,
                );
                tuples.push(t);
            }
        }
        return Some(SysOutcome::Tuples(tuples, "trig_sys_linear_subst"));
    }
    None
}

fn extract_angle_rel_branches(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<(SymbolId, SymbolId, Expr)>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let (Expr::Func(FuncKind::Abs, a), c) | (c, Expr::Func(FuncKind::Abs, a)) =
        (l.as_ref(), r.as_ref())
        && a.len() == 1
        && c.free_symbols().is_empty()
    {
        if eval_f64_const(c)? < -1e-11 {
            return Some(Vec::new());
        }
        let out: Vec<_> = [c.clone(), neg_expr(c.clone())]
            .into_iter()
            .filter_map(|rhs| {
                Some((
                    y.clone(),
                    x.clone(),
                    super::bounded::solve_linear_in_var(&diff_expr(&a[0], &rhs), y)?,
                ))
            })
            .collect();
        return (!out.is_empty()).then_some(out);
    }
    if super::common::has_trig_or_inv(eq) {
        return None;
    }
    Some(vec![(
        y.clone(),
        x.clone(),
        super::bounded::solve_linear_in_var(&diff_expr(l, r), y)?,
    )])
}

pub(super) fn try_prod_to_sum_sys(
    eqs: &[Expr],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    let (x, y) = (&vars[0], &vars[1]);
    for (pi, oi) in [(0, 1), (1, 0)] {
        let Expr::Rel(RelOp::Eq, l, r) = &eqs[pi] else {
            continue;
        };
        let lin = canon_expand(&linearize_trig(&linearize_trig(&diff_expr(l, r), x), y)).ok()?;
        let Some((fk, arg)) = single_trig_zero_form(&lin, x, y) else {
            continue;
        };
        let params = fresh_params(input, 2);
        let (pk, pm) = (&params[0], &params[1]);
        let pi_k = Expr::mul(vec![
            Expr::constant(MathConst::Pi),
            Expr::Symbol(pk.clone()),
        ]);
        let angle_rhs = if fk == FuncKind::Sin {
            pi_k
        } else {
            Expr::add(vec![
                pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?),
                pi_k,
            ])
        };
        let Some(y_of_x) = super::bounded::solve_linear_in_var(&diff_expr(&arg, &angle_rhs), y)
        else {
            continue;
        };
        let tuples = expand_parity_subst(&y_of_x, &eqs[oi], x, y, pk, pm)?;
        return Some(SysOutcome::Tuples(tuples, "trig_sys_linear_subst"));
    }
    None
}

fn expand_parity_subst(
    y_of_x: &Expr,
    other_eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    pk: &SymbolId,
    pm: &SymbolId,
) -> Option<Vec<SysTuple>> {
    for step in [2i64, 4i64] {
        let mut tuples = Vec::new();
        let mut ok = true;
        for parity in 0..step {
            let k_e = Expr::add(vec![
                Expr::mul(vec![Expr::int(step), Expr::Symbol(pk.clone())]),
                Expr::int(parity),
            ]);
            let y_p = canon(&sub_var(y_of_x, pk, &k_e)).ok()?;
            let sub_eq = fold_trig_consts(&strip_2pi_int_shifts(&sub_var(other_eq, y, &y_p), pk));
            if sub_eq.free_symbols().contains(pk) {
                ok = false;
                break;
            }
            let Some(fams) = solve_periodic_eq(&sub_eq, x) else {
                ok = false;
                break;
            };
            for xf in &fams {
                let xe = family_expr(xf, pm);
                let ye = canon(&sub_var(&y_p, x, &xe)).ok()?;
                tuples.push(BTreeMap::from([(x.clone(), xe), (y.clone(), ye)]));
            }
        }
        if ok {
            return Some(tuples);
        }
    }
    None
}

fn single_trig_zero_form(lin: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(FuncKind, Expr)> {
    let mut facs = Vec::new();
    flatten_mul(lin, &mut facs);
    let mut found = None;
    for f in facs {
        if f.free_symbols().is_empty() {
            continue;
        }
        if found.is_none()
            && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), ref a) = f
            && a.len() == 1
            && a[0].free_symbols().contains(x)
            && a[0].free_symbols().contains(y)
        {
            found = Some((k, a[0].clone()));
        } else {
            return None;
        }
    }
    found
}

fn strip_2pi_int_shifts(expr: &Expr, param: &SymbolId) -> Expr {
    map_expr(expr, &mut |e| {
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) = e
        else {
            return None;
        };
        if a.len() != 1 || !a[0].free_symbols().contains(param) {
            return None;
        }
        let mut terms = Vec::new();
        flatten_add(&canon_expand(&a[0]).ok()?, &mut terms);
        let (mut kept, mut flip) = (Vec::new(), false);
        for t in terms {
            if !t.free_symbols().contains(param) {
                kept.push(t);
            } else if param_pi_coeff(&t, param)? % 2 != 0
                && matches!(k, FuncKind::Sin | FuncKind::Cos)
            {
                flip = !flip;
            }
        }
        let call = Expr::func(*k, vec![canon(&sum_expr(kept)).ok()?]);
        Some(if flip { neg_expr(call) } else { call })
    })
}

fn param_pi_coeff(term: &Expr, param: &SymbolId) -> Option<i64> {
    let mut facs = Vec::new();
    flatten_mul(term, &mut facs);
    let (mut seen_p, mut seen_pi, mut c) = (false, false, 1i64);
    for f in facs {
        match f {
            Expr::Symbol(s) if s == *param && !seen_p => seen_p = true,
            Expr::Const(MathConst::Pi) if !seen_pi => seen_pi = true,
            Expr::Int(v) => c = c.checked_mul(v.to_i64()?)?,
            _ => return None,
        }
    }
    (seen_p && seen_pi).then_some(c)
}

pub(super) fn try_zero_prod_sys(
    eqs: &[Expr],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    for (zi, oi) in [(0, 1), (1, 0)] {
        let Expr::Rel(RelOp::Eq, l, r) = &eqs[zi] else {
            continue;
        };
        let target = if r.as_ref() == &Expr::int(0) {
            l.as_ref()
        } else if l.as_ref() == &Expr::int(0) {
            r.as_ref()
        } else {
            continue;
        };
        let mut facs = Vec::new();
        flatten_mul(target, &mut facs);
        let var_facs: Vec<Expr> = facs
            .into_iter()
            .filter(|f| !f.free_symbols().is_empty())
            .collect();
        if !(2..=3).contains(&var_facs.len()) {
            continue;
        }
        let mut all_tuples = Vec::new();
        for f in var_facs {
            let base = match &f {
                Expr::Func(FuncKind::Sqrt | FuncKind::Abs, a) if a.len() == 1 => a[0].clone(),
                Expr::Pow(b, e) if matches!(e.as_ref(), Expr::Int(v) if v.is_positive()) => {
                    b.as_ref().clone()
                }
                other => other.clone(),
            };
            let sub_eqs = vec![Expr::rel(RelOp::Eq, base, Expr::int(0)), eqs[oi].clone()];
            let branch = try_angle_rel_sys(&sub_eqs, vars, input)
                .or_else(|| try_triangular_sys(&sub_eqs, vars, input))?;
            if let SysOutcome::Tuples(ts, _) = branch {
                all_tuples.extend(ts);
            }
        }
        return Some(SysOutcome::Tuples(all_tuples, "trig_sys_separable"));
    }
    None
}

pub(super) fn try_mixed_atom_elim(
    eqs: &[Expr],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    for (ti, li) in [(0, 1), (1, 0)] {
        for (xi, yi) in [(0, 1), (1, 0)] {
            if let Some(res) = solve_mixed_pair(&eqs[ti], &eqs[li], &vars[xi], &vars[yi], input) {
                return Some(res);
            }
        }
    }
    None
}

fn extract_trig_const_eq(eq: &Expr) -> Option<(FuncKind, &Expr, &Expr)> {
    let Expr::Rel(RelOp::Eq, tl, tr) = eq else {
        return None;
    };
    match (tl.as_ref(), tr.as_ref()) {
        (Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a), r)
            if a.len() == 1 && r.free_symbols().is_empty() =>
        {
            Some((*k, &a[0], r))
        }
        (l, Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a))
            if a.len() == 1 && l.free_symbols().is_empty() =>
        {
            Some((*k, &a[0], l))
        }
        _ => None,
    }
}

fn solve_mixed_pair(
    trig_eq: &Expr,
    lin_eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    input: &Expr,
) -> Option<SysOutcome> {
    let (fk, inner, rhs) = extract_trig_const_eq(trig_eq)?;
    let atom_y = find_bounded_y_atom(lin_eq, y)?;
    let t_sym = SymbolId::new("__t_mix");
    let lin_t = map_expr(lin_eq, &mut |e| {
        (e == &atom_y).then(|| Expr::Symbol(t_sym.clone()))
    });
    if lin_t.free_symbols().contains(y) {
        return None;
    }
    let Expr::Rel(RelOp::Eq, ll, lr) = lin_t else {
        return None;
    };
    let x_of_t = super::bounded::solve_linear_in_var(&diff_expr(&ll, &lr), x)?;
    let in_t = map_expr(&sub_var(inner, x, &x_of_t), &mut |e| {
        (e == &atom_y).then(|| Expr::Symbol(t_sym.clone()))
    });
    if in_t.free_symbols().contains(x) || in_t.free_symbols().contains(y) {
        return None;
    }
    let fams_t = solve_periodic_eq(
        &Expr::rel(RelOp::Eq, Expr::func(fk, vec![in_t]), rhs.clone()),
        &t_sym,
    )?;
    let box_01 = super::finite::FiniteBox {
        lo: 0.0,
        hi: 1.0,
        lo_expr: Expr::int(0),
        hi_expr: Expr::int(1),
        lo_closed: true,
        hi_closed: true,
    };
    let ts = super::finite::enumerate_fams_in_box(&fams_t, &box_01)?;
    let pk = &fresh_params(input, 1)[0];
    let mut tuples = Vec::new();
    for tv in &ts {
        let xe = canon(&sub_var(&x_of_t, &t_sym, tv)).ok()?;
        for yf in &solve_periodic_eq(&Expr::rel(RelOp::Eq, atom_y.clone(), tv.clone()), y)? {
            tuples.push(BTreeMap::from([
                (x.clone(), xe.clone()),
                (y.clone(), family_expr(yf, pk)),
            ]));
        }
    }
    Some(SysOutcome::Tuples(tuples, "trig_sys_linear_subst"))
}

fn find_bounded_y_atom(eq: &Expr, y: &SymbolId) -> Option<Expr> {
    let mut found = None;
    let _ = map_expr(eq, &mut |e| {
        if found.is_none()
            && let Expr::Pow(b, p) = e
            && matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2))
            && let Expr::Func(FuncKind::Sin | FuncKind::Cos, a) = b.as_ref()
            && a.len() == 1
            && a[0].free_symbols().contains(y)
        {
            found = Some(e.clone());
        }
        None
    });
    found
}

pub(super) fn try_triangular_sys(
    eqs: &[Expr],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    let params = fresh_params(input, 2);
    let (pk, pm) = (&params[0], &params[1]);
    for (ui, oi) in [(0, 1), (1, 0)] {
        let syms = eqs[ui].free_symbols();
        if syms.len() != 1 {
            continue;
        }
        let x = syms.iter().next()?;
        let y = vars.iter().find(|v| *v != x)?;
        let xs: Vec<Expr> = if let Some(fams) = solve_periodic_eq(&eqs[ui], x) {
            fams.iter().map(|f| family_expr(f, pk)).collect()
        } else if let Some(sol) = super::guarded::try_solve_guarded(&eqs[ui], x) {
            match sol.answer {
                Answer::RootSet { roots, .. } => roots.into_iter().map(|r| r.expr).collect(),
                Answer::PeriodicSet { families, .. } => families
                    .into_iter()
                    .map(|f| {
                        Expr::add(vec![
                            f.base,
                            Expr::mul(vec![f.period, Expr::Symbol(pk.clone())]),
                        ])
                    })
                    .collect(),
                Answer::NoSolution { .. } => return Some(SysOutcome::NoSolution),
                _ => continue,
            }
        } else {
            continue;
        };
        let mut tuples = Vec::new();
        for xe in xs {
            let sub_eq = fold_trig_consts(&strip_2pi_int_shifts(&sub_var(&eqs[oi], x, &xe), pk));
            if sub_eq.free_symbols().contains(pk) {
                tuples.extend(expand_parity_subst(&xe, &eqs[oi], y, x, pk, pm)?);
                continue;
            }
            let Expr::Rel(RelOp::Eq, l, r) = sub_eq else {
                return None;
            };
            for ye in solve_atom_eq(&diff_expr(&l, &r), &Expr::int(0), y, pm)? {
                tuples.push(BTreeMap::from([(x.clone(), xe.clone()), (y.clone(), ye)]));
            }
        }
        return Some(SysOutcome::Tuples(tuples, "trig_sys_separable"));
    }
    None
}
