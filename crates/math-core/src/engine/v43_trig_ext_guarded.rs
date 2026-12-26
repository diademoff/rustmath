//! Guarded periodic equations (log/exp) and non-periodic complementary inv-trig
//! / constant-trig-folded algebraic fallback routes.

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Solution, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::common::{
    EVAL_TOL, Family, compute_period, diff_expr, flatten_add, flatten_mul, fold_trig_consts,
    has_trig_or_inv, has_var_trig, neg_expr, pi_expr, prod_expr, simplify_trig_identities,
    sum_expr,
};
use super::eval::{
    build_periodic_sol, build_roots_sol, eval_f64_const, eval_f64_var, guards_hold_f64,
    intrinsic_domain,
};
use super::guarded_rad::{try_periodic_abs_eq, try_periodic_radical_eq};
use super::ms::{ms_from_expr, ms_i64, ms_mul, solve_ms_quad_expr};
use super::ms_poly::solve_ms_poly;
use super::poly::solve_periodic_eq;
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};
use super::poly_weier::filter_and_dedup;

/// Tries guarded periodic, complementary inverse-trig, and const-folded algebraic routes.
pub(super) fn try_solve_guarded(input: &Expr, var: &SymbolId) -> Option<Solution> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return None;
    };
    let (fl, fr) = (
        simplify_trig_identities(&fold_trig_consts(left)),
        simplify_trig_identities(&fold_trig_consts(right)),
    );
    if !has_var_trig(&fl, var) && !has_var_trig(&fr, var) {
        return try_complementary_inv_trig(input, &fl, &fr, var)
            .or_else(|| try_const_folded_algebraic(input, &fl, &fr, var));
    }
    let prob_per = compute_period(&diff_expr(&fl, &fr), var)?;
    let raw = try_factored_periodic(&fl, &fr, var)
        .or_else(|| try_periodic_log_eq(&fl, &fr, var))
        .or_else(|| try_periodic_exp_eq(&fl, &fr, var))
        .or_else(|| try_periodic_abs_eq(&fl, &fr, var))
        .or_else(|| try_periodic_radical_eq(&fl, &fr, var))?;
    let kept = filter_and_dedup(input, var, &prob_per, raw)?;
    Some(build_periodic_sol(
        input,
        var,
        &kept,
        "trig_eq_subst_quad",
        Confidence::Numeric,
    ))
}

/// Solves zero-product periodic equations `F_1(x) * F_2(x) * ... = 0` by unioning
/// candidate families of every variable factor (requiring ALL factors to be solvable).
fn try_factored_periodic(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let target = if *fr == Expr::int(0) {
        fl
    } else if *fl == Expr::int(0) {
        fr
    } else {
        return None;
    };
    let mut facs = Vec::new();
    flatten_mul(target, &mut facs);
    let var_facs: Vec<Expr> = facs
        .into_iter()
        .filter(|f| {
            f.free_symbols().contains(var)
                && !matches!(f, Expr::Pow(_, e) if matches!(e.as_ref(), Expr::Int(v) if v.is_negative()))
        })
        .collect();
    if var_facs.len() < 2 {
        return None;
    }
    let mut out = Vec::new();
    for f in var_facs {
        let inner = match &f {
            Expr::Func(FuncKind::Sqrt | FuncKind::Abs, a) if a.len() == 1 => a[0].clone(),
            Expr::Pow(b, e) if matches!(e.as_ref(), Expr::Int(v) if v.is_positive()) => {
                b.as_ref().clone()
            }
            other => other.clone(),
        };
        let zero = Expr::int(0);
        let fams = solve_periodic_eq(&Expr::rel(RelOp::Eq, inner.clone(), zero.clone()), var)
            .or_else(|| try_periodic_log_eq(&inner, &zero, var))
            .or_else(|| try_periodic_exp_eq(&inner, &zero, var))
            .or_else(|| try_periodic_abs_eq(&inner, &zero, var))
            .or_else(|| try_periodic_radical_eq(&inner, &zero, var))?;
        out.extend(fams);
    }
    Some(out)
}

fn try_periodic_log_eq(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let (a, b, rhs) = match (fl, fr) {
        (Expr::Func(FuncKind::Log, la), Expr::Func(FuncKind::Log, ra))
            if la.len() == 2 && ra.len() == 2 && la[1] == ra[1] =>
        {
            return solve_periodic_eq(&Expr::rel(RelOp::Eq, la[0].clone(), ra[0].clone()), var);
        }
        (Expr::Func(FuncKind::Log, la), other)
            if la.len() == 2 && !other.free_symbols().contains(var) =>
        {
            (la[0].clone(), la[1].clone(), other.clone())
        }
        (other, Expr::Func(FuncKind::Log, ra))
            if ra.len() == 2 && !other.free_symbols().contains(var) =>
        {
            (ra[0].clone(), ra[1].clone(), other.clone())
        }
        _ => return try_log_sum_eq(&canon_expand(&diff_expr(fl, fr)).ok()?, var),
    };
    solve_periodic_eq(
        &Expr::rel(RelOp::Eq, a, canon(&Expr::pow(b, rhs)).ok()?),
        var,
    )
}

fn try_log_sum_eq(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let (mut base, mut num, mut den, mut c_terms) = (None, Vec::new(), Vec::new(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_terms.push(t);
            continue;
        }
        let (sgn, arg, b) = parse_signed_log(&t)?;
        if base.as_ref().is_some_and(|prev| prev != &b) {
            return None;
        }
        base = Some(b);
        if sgn > 0 {
            num.push(arg)
        } else {
            den.push(arg)
        };
    }
    let b = base?;
    if num.is_empty() && den.is_empty() {
        return None;
    }
    let b_pow = canon(&Expr::pow(b, canon(&neg_expr(sum_expr(c_terms))).ok()?)).ok()?;
    let rhs = if den.is_empty() {
        b_pow
    } else {
        Expr::mul(vec![b_pow, prod_expr(den)])
    };
    solve_periodic_eq(&Expr::rel(RelOp::Eq, prod_expr(num), rhs), var)
}

fn parse_signed_log(t: &Expr) -> Option<(i64, Expr, Expr)> {
    if let Expr::Func(FuncKind::Log, a) = t
        && a.len() == 2
    {
        return Some((1, a[0].clone(), a[1].clone()));
    }
    if let Expr::Mul(xs) = t
        && xs.len() == 2
        && matches!(xs[0], Expr::Int(ref v) if v.to_i64() == Some(-1))
        && let Expr::Func(FuncKind::Log, a) = &xs[1]
        && a.len() == 2
    {
        return Some((-1, a[0].clone(), a[1].clone()));
    }
    None
}

fn try_periodic_exp_eq(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    if let (Expr::Pow(b1, e1), Expr::Pow(b2, e2)) = (fl, fr)
        && b1 == b2
        && !b1.free_symbols().contains(var)
    {
        return solve_periodic_eq(
            &Expr::rel(RelOp::Eq, e1.as_ref().clone(), e2.as_ref().clone()),
            var,
        );
    }
    if let Some(fams) = try_common_base_exp_prod(fl, fr, var) {
        return Some(fams);
    }
    let mut terms = Vec::new();
    flatten_add(&canon_expand(&diff_expr(fl, fr)).ok()?, &mut terms);
    let (mut pow_terms, mut c_terms) = (Vec::new(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_terms.push(t);
        } else {
            pow_terms.push(parse_const_base_pow(&t, var)?);
        }
    }
    if pow_terms.len() == 1 {
        let (coef, base, exp) = &pow_terms[0];
        let rhs = canon(&Expr::mul(vec![
            neg_expr(sum_expr(c_terms)),
            Expr::pow(coef.clone(), Expr::int(-1)),
        ]))
        .ok()?;
        let val = exact_log_base(base, &rhs)?;
        return solve_periodic_eq(&Expr::rel(RelOp::Eq, exp.clone(), val), var);
    }
    try_conjugate_or_quad_exp(&pow_terms, &c_terms, var)
}

fn parse_const_base_pow(t: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Expr)> {
    let mut facs = Vec::new();
    flatten_mul(t, &mut facs);
    let (mut coef, mut pow) = (Vec::new(), None);
    for f in facs {
        if !f.free_symbols().contains(var) {
            coef.push(f);
        } else if pow.is_none()
            && let Expr::Pow(b, e) = f
            && !b.free_symbols().contains(var)
            && e.free_symbols().contains(var)
        {
            pow = Some((b.as_ref().clone(), e.as_ref().clone()));
        } else {
            return None;
        }
    }
    let (b, e) = pow?;
    Some((prod_expr(coef), b, e))
}

fn try_common_base_exp_prod(fl: &Expr, fr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    for base in [2i64, 3, 5, 6, 7, 10] {
        let be = Expr::int(base);
        if let (Some(el), Some(er)) = (
            expr_as_base_pow(fl, &be, var),
            expr_as_base_pow(fr, &be, var),
        ) {
            return solve_periodic_eq(&Expr::rel(RelOp::Eq, el, er), var);
        }
    }
    None
}

fn expr_as_base_pow(expr: &Expr, base: &Expr, var: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return exact_log_base(base, expr);
    }
    match expr {
        Expr::Mul(xs) => {
            let exps: Vec<Expr> = xs
                .iter()
                .map(|x| expr_as_base_pow(x, base, var))
                .collect::<Option<_>>()?;
            canon(&sum_expr(exps)).ok()
        }
        Expr::Pow(b, e) if !b.free_symbols().contains(var) => {
            let lb = exact_log_base(base, b)?;
            canon(&Expr::mul(vec![lb, e.as_ref().clone()])).ok()
        }
        Expr::Pow(b, e) if !e.free_symbols().contains(var) => {
            let lb = expr_as_base_pow(b, base, var)?;
            canon(&Expr::mul(vec![lb, e.as_ref().clone()])).ok()
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let lb = expr_as_base_pow(&a[0], base, var)?;
            canon(&Expr::mul(vec![Expr::rat(1, 2), lb])).ok()
        }
        _ => None,
    }
}

fn try_conjugate_or_quad_exp(
    pow_terms: &[(Expr, Expr, Expr)],
    c_terms: &[Expr],
    var: &SymbolId,
) -> Option<Vec<Family>> {
    if pow_terms.len() != 2 {
        return None;
    }
    let ((c1, b1, e1), (c2, b2, e2)) = (&pow_terms[0], &pow_terms[1]);
    let (mc1, mc2, mc0) = (
        ms_from_expr(c1, 0)?,
        ms_from_expr(c2, 0)?,
        ms_from_expr(&sum_expr(c_terms.to_vec()), 0)?,
    );
    let (t_roots, target_exp) =
        if e1 == e2 && ms_mul(&ms_from_expr(b1, 0)?, &ms_from_expr(b2, 0)?)? == ms_i64(1) {
            (solve_ms_quad_expr(&mc1, &mc0, &mc2)?, e1)
        } else if b1 == b2
            && canon(&diff_expr(e1, &Expr::mul(vec![Expr::int(2), e2.clone()]))).ok()
                == Some(Expr::int(0))
        {
            (solve_ms_quad_expr(&mc1, &mc2, &mc0)?, e2)
        } else {
            return None;
        };
    let mut out = Vec::new();
    for tr in t_roots {
        if let Some(ev) = exact_log_base(b1, &tr) {
            out.extend(solve_periodic_eq(
                &Expr::rel(RelOp::Eq, target_exp.clone(), ev),
                var,
            )?);
        }
    }
    Some(out)
}

fn exact_log_base(base: &Expr, val: &Expr) -> Option<Expr> {
    let (bm, vm) = (ms_from_expr(base, 0)?, ms_from_expr(val, 0)?);
    if vm == ms_i64(1) {
        return Some(Expr::int(0));
    }
    if vm == bm {
        return Some(Expr::int(1));
    }
    if ms_mul(&bm, &vm) == Some(ms_i64(1)) {
        return Some(Expr::int(-1));
    }
    let (bf, vf) = (eval_f64_const(base)?, eval_f64_const(val)?);
    if bf <= 0.0 || vf <= 0.0 || (bf - 1.0).abs() < 1e-12 {
        return None;
    }
    let lv = vf.ln() / bf.ln();
    for d in 1..=6i64 {
        let n = (lv * d as f64).round() as i64;
        if (lv - n as f64 / d as f64).abs() < 1e-9 && n.abs() <= 12 {
            return Some(rat_expr(
                &Rat::new(Int::from_i64(n), Int::from_i64(d)).ok()?,
            ));
        }
    }
    None
}

/// Solves `asin(A) + acos(B) = pi/2` or `atan(A) + acot(B) = pi/2`.
fn try_complementary_inv_trig(
    input: &Expr,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let mut terms = Vec::new();
    flatten_add(&canon_expand(&diff_expr(fl, fr)).ok()?, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let (mut f_args, mut c_terms) = (Vec::new(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(var) {
            c_terms.push(t);
        } else if let Expr::Func(
            k @ (FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot),
            ref a,
        ) = t
            && a.len() == 1
        {
            f_args.push((k, a[0].clone()));
        } else {
            return None;
        }
    }
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if f_args.len() != 2
        || canon(&Expr::add(vec![sum_expr(c_terms), half_pi])).ok() != Some(Expr::int(0))
    {
        return None;
    }
    if !matches!(
        (f_args[0].0, f_args[1].0),
        (FuncKind::Asin, FuncKind::Acos)
            | (FuncKind::Acos, FuncKind::Asin)
            | (FuncKind::Atan, FuncKind::Acot)
            | (FuncKind::Acot, FuncKind::Atan)
    ) {
        return None;
    }
    let eq_e = clear_neg_pow_in(&diff_expr(&f_args[0].1, &f_args[1].1), var)?;
    let roots = solve_ms_poly(&extract_var_ms_poly(&eq_e, var)?)?;
    let dom = intrinsic_domain(input);
    let kept = filter_finite_roots(input, fl, fr, var, &dom.constraints, roots);
    Some(build_roots_sol(
        input,
        var,
        kept,
        "trig_eq_basic",
        Confidence::Proved,
    ))
}

fn try_const_folded_algebraic(
    input: &Expr,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    if !has_trig_or_inv(input) {
        return None;
    }
    let diff = clear_neg_pow_in(&diff_expr(fl, fr), var)?;
    if diff.free_symbols().len() != 1 || has_trig_or_inv(&diff) {
        return None;
    }
    let roots = solve_ms_poly(&extract_var_ms_poly(&diff, var)?)?;
    let dom = intrinsic_domain(input);
    let kept = filter_finite_roots(input, fl, fr, var, &dom.constraints, roots);
    Some(build_roots_sol(
        input,
        var,
        kept,
        "trig_eq_basic",
        Confidence::Proved,
    ))
}

pub(super) fn filter_finite_roots(
    _input: &Expr,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    roots: Vec<Expr>,
) -> Vec<Expr> {
    let mut kept = Vec::new();
    for r in roots {
        let Some(x) = eval_f64_const(&r) else {
            continue;
        };
        if !guards_hold_f64(guards, var, x) {
            continue;
        }
        let (Some(lv), Some(rv)) = (eval_f64_var(fl, var, x), eval_f64_var(fr, var, x)) else {
            continue;
        };
        if (lv - rv).abs() <= EVAL_TOL * (1.0 + lv.abs().max(rv.abs()))
            && !kept
                .iter()
                .any(|e| eval_f64_const(e).is_some_and(|v| (v - x).abs() < 1e-6))
        {
            kept.push(r);
        }
    }
    kept
}
