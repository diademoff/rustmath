//! Independent TCB verifier for Family C1 (part 2): O5 (tangent-derivative &
//! linear-`y` elimination), O6 (two-circle Cauchy-Schwarz), O7 (convex quad on
//! bounded polygon), and O8 (Vieta optimization).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, FuncKind, Obligation, RelOp, Step, SymbolId, VerifyFailure,
};

use crate::num::Rat;

use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{diff, numeric_eval, sturm};
use super::common::{
    v_cmp, v_const_eq, v_const_rat, v_diff, v_flatten_items, v_flip_rel, v_func_args,
    v_probe_1d_opt, v_rat_expr, v_sub_one,
};
use super::opt_v::VOptKind;

/// Checks Family C1 (part 2) optimization steps.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.obligation != Obligation::ExprIdentity
        || step.before != *ctx.original_problem
    {
        return None;
    }
    let Some(Answer::Expr(ans)) = ctx.answer else {
        return None;
    };
    if ans != &step.after {
        return None;
    }
    if super::opt_cs_v::check_two_circle_cs(ctx.original_problem, ans)
        || super::opt_poly_v::check_polygon_quad(ctx.original_problem, ans, &step.args)
        || super::opt_vieta_v::check_vieta_opt(ctx.original_problem, ans)
        || super::opt_poly_v::check_linear_y_opt(ctx.original_problem, ans)
        || check_elim_system_opt(ctx.original_problem, ans, &step.args)
    {
        return Some(Ok(Confidence::Proved));
    }
    None
}

fn check_elim_system_opt(problem: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::System(items) = problem else {
        return false;
    };
    if items.len() < 3 {
        return false;
    }
    let Some(Expr::FuncCall {
        name,
        order: 0,
        args,
    }) = items.last()
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    if kind.is_arg() || args.len() != 2 {
        return false;
    }
    let expanded: Vec<Expr> = items[..items.len() - 1]
        .iter()
        .map(expand_deriv_v)
        .collect();
    let (mut eqs, mut bounds) = (Vec::new(), Vec::new());
    for it in v_flatten_items(&expanded) {
        if let Expr::Rel(RelOp::Eq, _, r) = &it {
            if v_func_args(r, "tuple_expr", 2).is_some() {
                continue;
            }
            eqs.push(it);
        } else if matches!(it, Expr::Rel(RelOp::Le | RelOp::Ge, _, _)) {
            bounds.push(it);
        }
    }
    if let Expr::Symbol(ov) = &args[0] {
        return verify_1d_tangent_v(kind, ov, &args[1], &eqs, &bounds, claimed, step_args);
    }
    if let Some([Expr::Symbol(v1), Expr::Symbol(v2)]) = v_func_args(&args[0], "tuple_expr", 2) {
        return super::opt_poly_v::verify_2d_factored_v(
            kind, v1, v2, &args[1], &eqs, &bounds, claimed, step_args,
        );
    }
    false
}

fn expand_deriv_v(expr: &Expr) -> Expr {
    if let Some(
        [
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            Expr::Rel(RelOp::Eq, l, r),
        ],
    ) = v_func_args(expr, "eval_where", 2)
        && **l == Expr::Symbol(v.clone())
        && let Ok(df) = diff::differentiate(body, v)
    {
        return v_sub_one(&df, v, r);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_deriv_v).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_deriv_v).collect()),
        Expr::Pow(b, e) => Expr::pow(expand_deriv_v(b), expand_deriv_v(e)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_deriv_v).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, expand_deriv_v(l), expand_deriv_v(r)),
        Expr::System(xs) => Expr::system(xs.iter().map(expand_deriv_v).collect()),
        other => other.clone(),
    }
}

fn verify_1d_tangent_v(
    kind: VOptKind,
    ov: &SymbolId,
    obj: &Expr,
    eqs: &[Expr],
    bounds: &[Expr],
    claimed: &Expr,
    step_args: &[Expr],
) -> bool {
    let [witness] = step_args else {
        return false;
    };
    let Some((lo, hi)) = extract_box_v(bounds, ov) else {
        return false;
    };
    if v_cmp(witness, &v_rat_expr(&lo)).is_none_or(|o| o == Ordering::Less)
        || v_cmp(witness, &v_rat_expr(&hi)).is_none_or(|o| o == Ordering::Greater)
    {
        return false;
    }
    let (wv, rem, wlo, whi, w_pt) = if eqs.iter().any(has_cb_v) {
        let u = SymbolId::new("__vu_cb");
        let u3 = Expr::pow(Expr::Symbol(u.clone()), Expr::int(3));
        let mapped = eqs
            .iter()
            .map(|e| simp_cb_v(&v_sub_one(e, ov, &u3), &u))
            .collect();
        (
            u,
            mapped,
            Expr::root(Expr::int(3), v_rat_expr(&lo)),
            Expr::root(Expr::int(3), v_rat_expr(&hi)),
            Expr::root(Expr::int(3), witness.clone()),
        )
    } else {
        (
            ov.clone(),
            eqs.to_vec(),
            v_rat_expr(&lo),
            v_rat_expr(&hi),
            witness.clone(),
        )
    };
    let Some(cur) = elim_aux_v(rem, &wv, obj) else {
        return false;
    };
    let Some(res) = resolve_abs_v(&cur, &wv, &wlo, &whi) else {
        return false;
    };
    verify_rational_opt_1d(kind, &res, &wv, &wlo, &whi, &w_pt, claimed)
}

fn elim_aux_v(mut rem: Vec<Expr>, wv: &SymbolId, obj: &Expr) -> Option<Expr> {
    let mut cur = obj.clone();
    for _ in 0..8 {
        let Some((idx, sym, repl)) =
            (0..rem.len()).find_map(|i| solve_aux_v(&rem[i], wv).map(|(s, r)| (i, s, r)))
        else {
            break;
        };
        rem.remove(idx);
        cur = v_sub_one(&cur, &sym, &repl);
        rem = rem
            .into_iter()
            .map(|e| v_sub_one(&e, &sym, &repl))
            .collect();
    }
    (rem.is_empty() && cur.free_symbols().iter().all(|s| s == wv)).then_some(cur)
}

fn verify_rational_opt_1d(
    kind: VOptKind,
    res: &Expr,
    wv: &SymbolId,
    wlo: &Expr,
    whi: &Expr,
    w_pt: &Expr,
    claimed: &Expr,
) -> bool {
    if !v_const_eq(&v_sub_one(res, wv, w_pt), claimed) {
        return false;
    }
    let Ok(Some(form)) = extract_rational(res, wv) else {
        return false;
    };
    let (Ok(dn), Ok(dd)) = (form.numer.derivative(), form.denom.derivative()) else {
        return false;
    };
    let Ok(crit) = dn.checked_mul(&form.denom).and_then(|t1| {
        form.numer
            .checked_mul(&dd)
            .and_then(|t2| t1.checked_sub(&t2))
    }) else {
        return false;
    };
    let (Some(lo_f), Some(hi_f), Some(val_f)) = (
        numeric_eval::numeric_value(wlo),
        numeric_eval::numeric_value(whi),
        numeric_eval::numeric_value(claimed),
    ) else {
        return false;
    };
    if !v_probe_1d_opt(res, wv, lo_f, hi_f, kind.is_min(), val_f) {
        return false;
    }
    if !crit.is_zero() && !v_const_eq(w_pt, wlo) && !v_const_eq(w_pt, whi) {
        let ok = sturm::real_root_count(&crit).is_ok_and(|c| c >= 1)
            && v_const_eq(&v_sub_one(&crit.to_expr(wv), wv, w_pt), &Expr::int(0));
        if !ok {
            return false;
        }
    }
    [wlo, whi].iter().all(|ep| {
        v_cmp(&v_sub_one(res, wv, ep), claimed).is_some_and(|o| {
            if kind.is_min() {
                o != Ordering::Less
            } else {
                o != Ordering::Greater
            }
        })
    })
}

fn has_cb_v(e: &Expr) -> bool {
    match e {
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && v_const_rat(&a[0]) == Some(Rat::from_i64(3)) =>
        {
            true
        }
        Expr::Pow(_, ex) => v_const_rat(ex).is_some_and(|r| r.denom().to_i64() == Some(3)),
        _ => e.any_child(has_cb_v),
    }
}

fn simp_cb_v(e: &Expr, u: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && v_const_rat(&a[0]) == Some(Rat::from_i64(3)) =>
        {
            let inn = simp_cb_v(&a[1], u);
            if let Ok(Some(p)) = UniPoly::from_expr(&inn, u)
                && let Some(d) = p.degree()
                && d > 0
                && d % 3 == 0
                && p.coeffs().iter().take(d).all(Rat::is_zero)
                && p.leading_coeff() == Some(&Rat::one())
            {
                let d3 = i64::try_from(d / 3).unwrap_or(1);
                return if d3 == 1 {
                    Expr::Symbol(u.clone())
                } else {
                    Expr::pow(Expr::Symbol(u.clone()), Expr::int(d3))
                };
            }
            Expr::root(a[0].clone(), inn)
        }
        Expr::Pow(b, ex) => {
            let sb = simp_cb_v(b, u);
            if let Some(r) = v_const_rat(ex)
                && r.denom().to_i64() == Some(3)
                && let Ok(Some(p)) = UniPoly::from_expr(&sb, u)
                && let Some(d) = p.degree()
                && d > 0
                && d % 3 == 0
                && p.coeffs().iter().take(d).all(Rat::is_zero)
                && p.leading_coeff() == Some(&Rat::one())
            {
                let exp_i = i64::try_from(d / 3)
                    .unwrap_or(1)
                    .saturating_mul(r.numer().to_i64().unwrap_or(0));
                return Expr::pow(Expr::Symbol(u.clone()), Expr::int(exp_i));
            }
            Expr::pow(sb, simp_cb_v(ex, u))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| simp_cb_v(x, u)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| simp_cb_v(x, u)).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| simp_cb_v(x, u)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, simp_cb_v(l, u), simp_cb_v(r, u)),
        _ => e.clone(),
    }
}

fn solve_aux_v(eq: &Expr, keep: &SymbolId) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && s != keep
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && s != keep
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    let res = v_diff(l, r);
    for sym in res.free_symbols() {
        if &sym == keep {
            continue;
        }
        let f0 = v_sub_one(&res, &sym, &Expr::int(0));
        let f1 = v_sub_one(&res, &sym, &Expr::int(1));
        let slope = v_diff(&f1, &f0);
        if f0.free_symbols().contains(&sym) || slope.free_symbols().contains(&sym) {
            continue;
        }
        let f2 = v_sub_one(&res, &sym, &Expr::int(2));
        let lin2 = Expr::add(vec![
            f0.clone(),
            Expr::mul(vec![Expr::int(2), slope.clone()]),
        ]);
        if super::super::eval::eval_diff_is_zero(&f2, &lin2) {
            return Some((
                sym,
                Expr::mul(vec![Expr::int(-1), f0, Expr::pow(slope, Expr::int(-1))]),
            ));
        }
    }
    None
}

pub(super) fn resolve_abs_v(expr: &Expr, var: &SymbolId, lo: &Expr, hi: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => {
            let inn = resolve_abs_v(&xs[0], var, lo, hi)?;
            let form = extract_rational(&inn, var).ok()??;
            let (lo_r, hi_r) = match (v_const_rat(lo), v_const_rat(hi)) {
                (Some(a), Some(b)) => (a, b),
                _ => (Rat::zero(), Rat::from_i64(2)),
            };
            for poly in [&form.numer, &form.denom] {
                if !poly.is_zero() && sturm::real_root_count_in(poly, &lo_r, &hi_r).ok()? > 0 {
                    return None;
                }
            }
            let mid = Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::add(vec![lo.clone(), hi.clone()]),
            ]);
            match v_cmp(&v_sub_one(&inn, var, &mid), &Expr::int(0))? {
                Ordering::Greater => Some(inn),
                Ordering::Less => Some(Expr::mul(vec![Expr::int(-1), inn])),
                Ordering::Equal => None,
            }
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| resolve_abs_v(x, var, lo, hi))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| resolve_abs_v(x, var, lo, hi))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            resolve_abs_v(b, var, lo, hi)?,
            resolve_abs_v(e, var, lo, hi)?,
        )),
        _ => Some(expr.clone()),
    }
}

pub(super) fn extract_box_v(bounds: &[Expr], var: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut lo, mut hi): (Option<Rat>, Option<Rat>) = (None, None);
    for rel in bounds {
        let Expr::Rel(op, l, r) = rel else {
            return None;
        };
        let (eff, c) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), c) if s == var => (*op, v_const_rat(c)?),
            (c, Expr::Symbol(s)) if s == var => (v_flip_rel(*op), v_const_rat(c)?),
            _ => continue,
        };
        match eff {
            RelOp::Ge => lo = Some(lo.map_or(c.clone(), |p| p.max(c))),
            RelOp::Le => hi = Some(hi.map_or(c.clone(), |p| p.min(c))),
            _ => return None,
        }
    }
    let (a, b) = (lo?, hi?);
    (a < b).then_some((a, b))
}
