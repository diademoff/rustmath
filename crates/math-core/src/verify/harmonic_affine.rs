//! Affine change-of-variables completeness lift (`u = a*x + b`) for `harmonic`.

use crate::ast::{Answer, Completeness, Expr, FuncKind, MathConst, PeriodicFamily, Step, SymbolId};
use crate::num::Rat;

use super::obligations::VerificationContext;

/// Verifies a shifted harmonic transform/conclusion step under `u = a*x + b`.
pub(super) fn valid_shifted(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let x = ctx.target_var?;
    let (a, b) = common_affine_shift(ctx.original_problem, x)?;
    let u = SymbolId::new("__u");
    let shifted_problem = rewrite_affine_trig(ctx.original_problem, x, &u, &a, &b)?;
    let shifted_after = rewrite_affine_trig(&step.after, x, &u, &a, &b)?;
    let shifted_before = if step.before == step.after {
        shifted_after.clone()
    } else {
        rewrite_affine_trig(&step.before, x, &u, &a, &b)?
    };
    let mut shifted_step = step.clone();
    shifted_step.before = shifted_before;
    shifted_step.after = shifted_after;
    let shifted_ans = match ctx.answer {
        None => None,
        Some(Answer::PeriodicSet {
            var,
            families,
            completeness: Completeness::Complete,
        }) if var == x && !families.is_empty() => {
            let mut fams = Vec::with_capacity(families.len());
            for fam in families {
                fams.push(PeriodicFamily {
                    base: simplify_affine_const(&fam.base, &a, &b)?,
                    period: simplify_affine_const(&fam.period, &a.abs(), &Rat::zero())?,
                    param: fam.param.clone(),
                });
            }
            Some(Answer::PeriodicSet {
                var: u.clone(),
                families: fams,
                completeness: Completeness::Complete,
            })
        }
        _ => return None,
    };
    let vars = [u.clone()];
    let shifted_ctx = VerificationContext::new(
        &shifted_problem,
        Some(&u),
        &vars,
        ctx.active_domain,
        shifted_ans.as_ref(),
    );
    super::harmonic::valid(&shifted_ctx, &shifted_step)
}

/// Rewrites `problem` and `answer` via constant special-angle folding or
/// the exact bijection `u = a*x + b` when all trig arguments share `a*x + b`.
pub(super) fn affine_coverage(ctx: &VerificationContext<'_>) -> Option<bool> {
    let folded = fold_const_special_trig(ctx.original_problem);
    if folded != *ctx.original_problem {
        let folded_ctx = VerificationContext::new(
            &folded,
            ctx.target_var,
            ctx.target_vars,
            ctx.active_domain,
            ctx.answer,
        );
        if let Some(ok) = super::harmonic::direct_coverage(&folded_ctx) {
            return Some(ok);
        }
    }
    let problem = &folded;
    let x = ctx.target_var?;
    let Answer::PeriodicSet {
        var,
        families,
        completeness: Completeness::Complete,
    } = ctx.answer?
    else {
        return None;
    };
    if var != x || families.is_empty() {
        return None;
    }
    let (a, b) = common_affine_shift(problem, x)?;
    let u = SymbolId::new("__u");
    let shifted_problem = rewrite_affine_trig(problem, x, &u, &a, &b)?;
    let mut shifted_families = Vec::with_capacity(families.len());
    for fam in families {
        let base = simplify_affine_const(&fam.base, &a, &b)?;
        let period = simplify_affine_const(&fam.period, &a.abs(), &Rat::zero())?;
        shifted_families.push(PeriodicFamily {
            base,
            period,
            param: fam.param.clone(),
        });
    }
    let shifted_ans = Answer::PeriodicSet {
        var: u.clone(),
        families: shifted_families,
        completeness: Completeness::Complete,
    };
    let vars = [u.clone()];
    let shifted_ctx = VerificationContext::new(
        &shifted_problem,
        Some(&u),
        &vars,
        ctx.active_domain,
        Some(&shifted_ans),
    );
    super::harmonic::direct_coverage(&shifted_ctx)
}

fn common_affine_shift(expr: &Expr, x: &SymbolId) -> Option<(Rat, Rat)> {
    let mut args = Vec::new();
    collect_trig_args_with_var(expr, x, &mut args);
    if args.is_empty() {
        return None;
    }
    let mut base: Option<(Rat, Rat)> = None;
    for arg in &args {
        let poly = crate::poly::unipoly::UniPoly::from_expr(arg, x).ok()??;
        if poly.degree() != Some(1) {
            return None;
        }
        let (a, b) = (poly.coeff(1), poly.coeff(0));
        if b.is_zero() {
            return None;
        }
        match &base {
            None => base = Some((a, b)),
            Some((a0, b0)) => {
                let ratio = a.checked_div(a0).ok()?;
                if b0.checked_mul(&ratio).ok()? != b {
                    return None;
                }
                if a.abs() < a0.abs() {
                    base = Some((a, b));
                }
            }
        }
    }
    base
}

fn collect_trig_args_with_var<'a>(expr: &'a Expr, x: &SymbolId, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) if args.len() == 1 && args[0].free_symbols().contains(x) => out.push(&args[0]),
        Expr::Add(v) | Expr::Mul(v) | Expr::Func(_, v) => {
            v.iter().for_each(|e| collect_trig_args_with_var(e, x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_trig_args_with_var(a, x, out);
            collect_trig_args_with_var(b, x, out);
        }
        _ => {}
    }
}

fn rewrite_affine_trig(expr: &Expr, x: &SymbolId, u: &SymbolId, a: &Rat, b: &Rat) -> Option<Expr> {
    match expr {
        Expr::Func(kind, args)
            if matches!(
                kind,
                FuncKind::Sin
                    | FuncKind::Cos
                    | FuncKind::Tan
                    | FuncKind::Cot
                    | FuncKind::Sec
                    | FuncKind::Csc
            ) && args.len() == 1
                && args[0].free_symbols().contains(x) =>
        {
            let arg_u = rewrite_affine_angle(&args[0], x, u, a, b)?;
            Some(Expr::func(*kind, vec![arg_u]))
        }
        Expr::Symbol(s) if s == x => None,
        Expr::Add(v) => v
            .iter()
            .map(|e| rewrite_affine_trig(e, x, u, a, b))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(v) => v
            .iter()
            .map(|e| rewrite_affine_trig(e, x, u, a, b))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(l, r) => Some(Expr::pow(
            rewrite_affine_trig(l, x, u, a, b)?,
            rewrite_affine_trig(r, x, u, a, b)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_affine_trig(l, x, u, a, b)?,
            rewrite_affine_trig(r, x, u, a, b)?,
        )),
        other => Some(other.clone()),
    }
}

fn rewrite_affine_angle(arg: &Expr, x: &SymbolId, u: &SymbolId, a: &Rat, b: &Rat) -> Option<Expr> {
    let mut non_pi = Vec::new();
    let mut pi_terms = Vec::new();
    let items = match arg {
        Expr::Add(v) => v.as_slice(),
        other => core::slice::from_ref(other),
    };
    for item in items {
        if has_pi(item) {
            if item.free_symbols().contains(x) {
                return None;
            }
            pi_terms.push(item.clone());
        } else {
            non_pi.push(item.clone());
        }
    }
    let lin = match non_pi.len() {
        0 => return None,
        1 => non_pi.remove(0),
        _ => Expr::add(non_pi),
    };
    let poly = crate::poly::unipoly::UniPoly::from_expr(&lin, x).ok()??;
    let k = poly.coeff(1).checked_div(a).ok()?;
    if poly.degree() != Some(1) || b.checked_mul(&k).ok()? != poly.coeff(0) {
        return None;
    }
    let ku = if k.is_one() {
        Expr::Symbol(u.clone())
    } else {
        Expr::mul(vec![Expr::Rat(k), Expr::Symbol(u.clone())])
    };
    if pi_terms.is_empty() {
        Some(ku)
    } else {
        let mut all = vec![ku];
        all.extend(pi_terms);
        Some(Expr::add(all))
    }
}

fn has_pi(e: &Expr) -> bool {
    matches!(e, Expr::Const(MathConst::Pi)) || e.any_child(has_pi)
}

fn simplify_affine_const(expr: &Expr, a: &Rat, b: &Rat) -> Option<Expr> {
    let pi_sym = SymbolId::new("__pi");
    let replaced = replace_pi(expr, &pi_sym);
    let poly = crate::poly::unipoly::UniPoly::from_expr(&replaced, &pi_sym).ok()??;
    if poly.degree().unwrap_or(0) > 1 {
        return None;
    }
    let c0 = poly.coeff(0).checked_mul(a).ok()?.checked_add(b).ok()?;
    let c1 = poly.coeff(1).checked_mul(a).ok()?;
    if !c0.is_zero() {
        return None;
    }
    Some(if c1.is_zero() {
        Expr::int(0)
    } else {
        Expr::mul(vec![Expr::Rat(c1), Expr::constant(MathConst::Pi)])
    })
}

fn replace_pi(expr: &Expr, sym: &SymbolId) -> Expr {
    match expr {
        Expr::Const(MathConst::Pi) => Expr::Symbol(sym.clone()),
        Expr::Add(v) => Expr::add(v.iter().map(|e| replace_pi(e, sym)).collect()),
        Expr::Mul(v) => Expr::mul(v.iter().map(|e| replace_pi(e, sym)).collect()),
        Expr::Pow(l, r) => Expr::pow(replace_pi(l, sym), replace_pi(r, sym)),
        other => other.clone(),
    }
}

fn fold_const_special_trig(expr: &Expr) -> Expr {
    let rebuilt = match expr {
        Expr::Func(kind, args) if args.len() == 1 && args[0].free_symbols().is_empty() => {
            if let Some(val) = const_special_value(*kind, &args[0]) {
                return val;
            }
            expr.clone()
        }
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(fold_const_special_trig).collect())
        }
        Expr::Add(v) => Expr::add(v.iter().map(fold_const_special_trig).collect()),
        Expr::Mul(v) => Expr::mul(v.iter().map(fold_const_special_trig).collect()),
        Expr::Pow(l, r) => Expr::pow(fold_const_special_trig(l), fold_const_special_trig(r)),
        Expr::Rel(op, l, r) => {
            Expr::rel(*op, fold_const_special_trig(l), fold_const_special_trig(r))
        }
        other => other.clone(),
    };
    if rebuilt.free_symbols().is_empty() {
        if let Some(r) = const_pi_multiple(&rebuilt) {
            return if r.is_zero() {
                Expr::int(0)
            } else if r.is_one() {
                Expr::constant(MathConst::Pi)
            } else {
                Expr::mul(vec![Expr::Rat(r), Expr::constant(MathConst::Pi)])
            };
        }
        if let Some(surd) = super::exact_eval::constant_expr_value(&rebuilt) {
            return surd.to_expr();
        }
    }
    rebuilt
}

fn const_pi_multiple(expr: &Expr) -> Option<Rat> {
    let pi_sym = SymbolId::new("__pi");
    let replaced = replace_pi(expr, &pi_sym);
    let poly = crate::poly::unipoly::UniPoly::from_expr(&replaced, &pi_sym).ok()??;
    (poly.degree() == Some(1) && poly.coeff(0).is_zero()).then(|| poly.coeff(1))
}

fn const_special_value(kind: FuncKind, arg: &Expr) -> Option<Expr> {
    let val = match kind {
        FuncKind::Sin | FuncKind::Cos => super::trig_equiv_angles::special_value(kind, arg)?,
        FuncKind::Tan => {
            let s = super::trig_equiv_angles::special_value(FuncKind::Sin, arg)?;
            let c = super::trig_equiv_angles::special_value(FuncKind::Cos, arg)?;
            Expr::mul(vec![s, Expr::pow(c, Expr::int(-1))])
        }
        FuncKind::Cot => {
            let c = super::trig_equiv_angles::special_value(FuncKind::Cos, arg)?;
            let s = super::trig_equiv_angles::special_value(FuncKind::Sin, arg)?;
            Expr::mul(vec![c, Expr::pow(s, Expr::int(-1))])
        }
        _ => return None,
    };
    Some(
        super::exact_eval::constant_expr_value(&val)
            .map(|s| s.to_expr())
            .unwrap_or(val),
    )
}
