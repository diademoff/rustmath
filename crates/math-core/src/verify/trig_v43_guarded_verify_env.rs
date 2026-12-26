//! Independent TCB envelope derivations for product, abs, radical, and
//! rational guarded trigonometric equations.

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, Obligation, RelOp, RuleId, Step, SymbolId};

use super::super::obligations::VerificationContext;
use super::log_exp::{derive_exp_env, derive_log_env};
use super::{
    flatten_mul_refs, has_non_rat_guard, has_var_kind, has_var_neg_pow, is_guarded_trig,
    is_zero_const,
};

/// Recursively derives pure trig superset branches covering every real root of `l = r`.
pub(super) fn derive_env(
    ctx: &VerificationContext<'_>,
    l: &Expr,
    r: &Expr,
    wit: Option<&Expr>,
    var: &SymbolId,
    depth: usize,
) -> Option<Vec<Expr>> {
    if depth > 2 {
        return None;
    }
    let eq = Expr::rel(RelOp::Eq, l.clone(), r.clone());
    if !is_guarded_trig(&eq, var) {
        return Some(vec![eq]);
    }
    let raw = derive_log_env(l, r)
        .or_else(|| derive_exp_env(l, r, wit, var))
        .or_else(|| derive_product_env(l, r, var))
        .or_else(|| derive_abs_env(&eq, l, r, var))
        .or_else(|| derive_rad_rat_env(ctx, &eq, l, r, wit, var));
    let Some(raw) = raw else {
        return (!has_non_rat_guard(&eq, var)).then(|| vec![eq]);
    };
    let mut out = Vec::new();
    for item in raw {
        let Expr::Rel(RelOp::Eq, il, ir) = &item else {
            return None;
        };
        if is_guarded_trig(&item, var) {
            out.extend(derive_env(ctx, il, ir, None, var, depth + 1)?);
        } else {
            out.push(item);
        }
    }
    Some(out)
}

fn derive_product_env(l: &Expr, r: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let prod = if is_zero_const(r) {
        l
    } else if is_zero_const(l) {
        r
    } else {
        return None;
    };
    let mut facs = Vec::new();
    flatten_mul_refs(prod, &mut facs);
    let vf: Vec<&Expr> = facs
        .into_iter()
        .filter(|f| f.free_symbols().contains(var))
        .collect();
    if vf.len() == 1 {
        return match vf[0] {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
                Some(vec![Expr::rel(RelOp::Eq, a[0].clone(), Expr::int(0))])
            }
            _ => None,
        };
    }
    let has_neg = |f: &&Expr| {
        matches!(f, Expr::Pow(_, e)
            if super::super::exact_eval::constant_rational(e).is_some_and(|r| r.is_negative()))
    };
    if vf.len() < 2 || vf.iter().any(has_neg) {
        return None;
    }
    Some(
        vf.into_iter()
            .map(|mut f| {
                loop {
                    match f {
                        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
                            return Expr::rel(RelOp::Eq, a[0].clone(), Expr::int(0));
                        }
                        Expr::Pow(b, e)
                            if super::super::exact_eval::constant_rational(e)
                                .is_some_and(|r| r.is_integer() && r.is_positive()) =>
                        {
                            f = b;
                        }
                        o => return Expr::rel(RelOp::Eq, o.clone(), Expr::int(0)),
                    }
                }
            })
            .collect(),
    )
}

fn derive_abs_env(eq: &Expr, l: &Expr, r: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if !has_var_kind(eq, var, FuncKind::Abs) {
        return None;
    }
    if let (Expr::Func(FuncKind::Abs, la), Expr::Func(FuncKind::Abs, ra)) = (l, r)
        && la.len() == 1
        && ra.len() == 1
        && !has_var_kind(&la[0], var, FuncKind::Abs)
        && !has_var_kind(&ra[0], var, FuncKind::Abs)
    {
        return Some(vec![
            Expr::rel(RelOp::Eq, la[0].clone(), ra[0].clone()),
            Expr::rel(
                RelOp::Eq,
                la[0].clone(),
                Expr::mul(vec![Expr::int(-1), ra[0].clone()]),
            ),
        ]);
    }
    let mut atoms = Vec::new();
    collect_inner_abs(eq, var, &mut atoms);
    if atoms.is_empty() || atoms.len() > 2 {
        return None;
    }
    Some(
        (0..(1usize << atoms.len()))
            .map(|mask| {
                let mut cur = eq.clone();
                for (i, inner) in atoms.iter().enumerate() {
                    let needle = Expr::func(FuncKind::Abs, vec![inner.clone()]);
                    let repl = if (mask >> i) & 1 == 0 {
                        inner.clone()
                    } else {
                        Expr::mul(vec![Expr::int(-1), inner.clone()])
                    };
                    cur = replace_expr(&cur, &needle, &repl);
                }
                cur
            })
            .collect(),
    )
}

fn derive_rad_rat_env(
    ctx: &VerificationContext<'_>,
    eq: &Expr,
    l: &Expr,
    r: &Expr,
    wit: Option<&Expr>,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if let Some(w @ Expr::Rel(RelOp::Eq, wl, wr)) = wit {
        let fake = Step::transform(
            RuleId::new("implication"),
            eq.clone(),
            w.clone(),
            Obligation::ImplicationStep,
            Confidence::Proved,
            Vec::new(),
        );
        if !is_guarded_trig(w, var)
            && super::super::domain_filter::check_implication_step(ctx, &fake).is_none()
        {
            return Some(vec![w.clone()]);
        }
        if (has_var_neg_pow(l, var) || has_var_neg_pow(r, var))
            && !has_var_neg_pow(wl, var)
            && !has_var_neg_pow(wr, var)
            && rat_cleared_equiv(l, r, wl, wr, var)
        {
            return Some(vec![w.clone()]);
        }
    }
    if let Some(poly) = super::super::radical_imply::product_sqrt_poly(l, r) {
        return Some(vec![Expr::rel(RelOp::Eq, poly, Expr::int(0))]);
    }
    if let Some((a, b, c)) = super::super::radical_imply::split_two_sqrts(l, r) {
        let out = if super::super::eval::eval_diff_is_zero(&c, &Expr::int(0)) {
            Expr::rel(RelOp::Eq, a, b)
        } else {
            let sq = super::super::interval_scan::sqrt_sum_square(&a, &b, &c);
            Expr::rel(RelOp::Eq, sq, Expr::int(0))
        };
        return Some(vec![out]);
    }
    None
}

fn rat_cleared_equiv(l: &Expr, r: &Expr, wl: &Expr, wr: &Expr, var: &SymbolId) -> bool {
    let od = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
    let wd = Expr::add(vec![wl.clone(), Expr::mul(vec![Expr::int(-1), wr.clone()])]);
    let nw = Expr::mul(vec![Expr::int(-1), wd.clone()]);
    for wt in [false, true] {
        let mut fs = Vec::new();
        collect_denom_facs(l, var, wt, &mut fs);
        collect_denom_facs(r, var, wt, &mut fs);
        if !fs.is_empty() && fs.len() <= 8 {
            fs.push(od.clone());
            let sc = Expr::mul(fs);
            if super::super::trig_equiv::equivalent(&sc, &wd)
                || super::super::trig_equiv::equivalent(&sc, &nw)
            {
                return true;
            }
        }
    }
    false
}

fn collect_denom_facs(e: &Expr, var: &SymbolId, wt: bool, out: &mut Vec<Expr>) {
    match e {
        Expr::Pow(b, p) => {
            if b.free_symbols().contains(var)
                && let Some(r) = super::super::exact_eval::constant_rational(p)
                && r.is_integer()
                && r.is_negative()
                && let Some(k) = r.numer().to_i64().map(i64::abs)
                && (1..=4).contains(&k)
            {
                let f = if k == 1 {
                    b.as_ref().clone()
                } else {
                    Expr::pow(b.as_ref().clone(), Expr::int(k))
                };
                if !out.contains(&f) {
                    out.push(f);
                }
            }
            collect_denom_facs(b, var, wt, out);
            collect_denom_facs(p, var, wt, out);
        }
        Expr::Func(k, a) => {
            if wt && a.len() == 1 && a[0].free_symbols().contains(var) {
                let d = match k {
                    FuncKind::Tan | FuncKind::Sec => Some(Expr::func(FuncKind::Cos, a.clone())),
                    FuncKind::Cot | FuncKind::Csc => Some(Expr::func(FuncKind::Sin, a.clone())),
                    _ => None,
                };
                if let Some(f) = d
                    && !out.contains(&f)
                {
                    out.push(f);
                }
            }
            a.iter().for_each(|x| collect_denom_facs(x, var, wt, out));
        }
        Expr::Add(xs) | Expr::Mul(xs) => {
            xs.iter().for_each(|x| collect_denom_facs(x, var, wt, out));
        }
        _ => {}
    }
}

fn collect_inner_abs(e: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if has_var_kind(&a[0], var, FuncKind::Abs) {
                collect_inner_abs(&a[0], var, out);
            } else if a[0].free_symbols().contains(var) && !out.contains(&a[0]) {
                out.push(a[0].clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_inner_abs(x, var, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_inner_abs(a, var, out);
            collect_inner_abs(b, var, out);
        }
        _ => {}
    }
}

fn replace_expr(e: &Expr, needle: &Expr, repl: &Expr) -> Expr {
    if e == needle {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_expr(x, needle, repl)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_expr(x, needle, repl)).collect()),
        Expr::Pow(a, b) => Expr::pow(replace_expr(a, needle, repl), replace_expr(b, needle, repl)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| replace_expr(x, needle, repl)).collect(),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            replace_expr(a, needle, repl),
            replace_expr(b, needle, repl),
        ),
        o => o.clone(),
    }
}
