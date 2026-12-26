//! Breakpoint extraction and region sign-substitution helpers for `v43_lograd_abs`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;

use super::super::poly_extract::rat_expr;
use super::dom::{CritPt, eval_at_f64, eval_const_f64};
use super::norm::{exact_const_log_ratio, log_arg_base, presimplify};
use super::poly::{
    diff_expr, extract_rat_poly, flatten_add, flatten_mul, mul_expr, neg_expr, poly_all_real_crits,
    sum_expr, surd_or_vieta_roots,
};

pub(super) fn abs_arg_breakpoints(arg: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    if let Some((num, den)) = extract_rat_poly(arg, var) {
        let mut out = poly_all_real_crits(&num)?;
        out.extend(poly_all_real_crits(&den)?);
        return Some(out);
    }
    if let Some(rs) = surd_or_vieta_roots(arg, var) {
        return Some(rs);
    }
    simple_trans_abs_zeros(arg, var)
}

fn simple_trans_abs_zeros(arg: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let mut terms = Vec::new();
    flatten_add(arg, &mut terms);
    let (mut c_part, mut v_part) = (Vec::new(), Vec::new());
    for t in terms {
        if t.free_symbols().contains(var) {
            v_part.push(t.clone());
        } else {
            c_part.push(t.clone());
        }
    }
    if v_part.len() != 1 {
        return None;
    }
    let rhs = neg_expr(sum_expr(c_part));
    let (coeff, core) = split_const_coeff(&v_part[0], var)?;
    let target = canon(&Expr::mul(vec![rhs, Expr::pow(coeff, Expr::int(-1))])).ok()?;
    if let Some(out) = log_abs_zeros(&core, &target, var) {
        return Some(out);
    }
    if let Some(out) = exp_abs_zeros(&core, &target, var) {
        return Some(out);
    }
    sqrt_abs_zeros(&core, &target, var)
}

fn log_abs_zeros(core: &Expr, target: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let (a, b) = log_arg_base(core)?;
    if b.free_symbols().contains(var) {
        return None;
    }
    let t_rat = as_rat(target)?;
    let (an, ad) = extract_rat_poly(&a, var)?;
    let rhs_e = Expr::pow(b, rat_expr(&t_rat));
    let mut out = poly_all_real_crits(&ad)?;
    out.extend(poly_all_real_crits(&an)?);
    let diff = diff_expr(&a, &rhs_e);
    if let Some((dn, _)) = extract_rat_poly(&diff, var) {
        out.extend(poly_all_real_crits(&dn)?);
        return Some(out);
    }
    out.extend(surd_or_vieta_roots(&diff, var)?);
    Some(out)
}

fn exp_abs_zeros(core: &Expr, target: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let Expr::Pow(b, e) = core else {
        return None;
    };
    if b.free_symbols().contains(var) {
        return None;
    }
    let r_eq = exact_const_log_ratio(target, b)?;
    let (en, ed) = extract_rat_poly(&diff_expr(e, &rat_expr(&r_eq)), var)?;
    let mut out = poly_all_real_crits(&en)?;
    out.extend(poly_all_real_crits(&ed)?);
    Some(out)
}

fn sqrt_abs_zeros(core: &Expr, target: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let Expr::Func(FuncKind::Sqrt, a) = core else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let (an, ad) = extract_rat_poly(&a[0], var)?;
    let mut out = poly_all_real_crits(&an)?;
    out.extend(poly_all_real_crits(&ad)?);
    if eval_const_f64(target).is_some_and(|v| v >= 0.0) {
        let sq = diff_expr(&a[0], &Expr::pow(target.clone(), Expr::int(2)));
        if let Some((sn, _)) = extract_rat_poly(&sq, var) {
            out.extend(poly_all_real_crits(&sn)?);
        }
    }
    Some(out)
}

fn split_const_coeff(term: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut cs, mut vs) = (Vec::new(), Vec::new());
    for f in fs {
        if f.free_symbols().contains(var) {
            vs.push(f.clone());
        } else {
            cs.push(f.clone());
        }
    }
    (vs.len() == 1).then(|| (mul_expr(cs), vs.remove(0)))
}

pub(super) fn eval_atom_signs(
    atoms: &[Expr],
    var: &SymbolId,
    sample: f64,
    lo: Option<&CritPt>,
    hi: Option<&CritPt>,
) -> Option<Vec<bool>> {
    for x in probe_points(sample, lo, hi) {
        let mut signs = Vec::with_capacity(atoms.len());
        let mut ok = true;
        for a in atoms {
            match eval_at_f64(a, var, x) {
                Some(v) if v.abs() > 1e-12 => signs.push(v < 0.0),
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return Some(signs);
        }
    }
    None
}

fn probe_points(sample: f64, lo: Option<&CritPt>, hi: Option<&CritPt>) -> Vec<f64> {
    match (lo, hi) {
        (Some(l), Some(h)) => vec![
            sample,
            l.approx + 0.25 * (h.approx - l.approx),
            l.approx + 0.75 * (h.approx - l.approx),
        ],
        (None, Some(h)) => vec![h.approx - 1.0, h.approx - 0.1, h.approx - 10.0],
        (Some(l), None) => vec![l.approx + 1.0, l.approx + 0.1, l.approx + 10.0],
        (None, None) => vec![0.5, 2.0, -2.0, 10.0],
    }
}

pub(super) fn subst_abs_signs(
    left: &Expr,
    right: &Expr,
    atoms: &[Expr],
    signs: &[bool],
    var: &SymbolId,
) -> (Expr, Expr) {
    let (mut l2, mut r2) = (left.clone(), right.clone());
    for (atom, &is_neg) in atoms.iter().zip(signs) {
        l2 = replace_abs_atom(&l2, atom, is_neg);
        r2 = replace_abs_atom(&r2, atom, is_neg);
    }
    (presimplify(&l2, var), presimplify(&r2, var))
}

fn replace_abs_atom(expr: &Expr, target: &Expr, is_neg: bool) -> Expr {
    if let Expr::Func(FuncKind::Abs, a) = expr
        && a.len() == 1
        && &a[0] == target
    {
        return if is_neg {
            neg_expr(target.clone())
        } else {
            target.clone()
        };
    }
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| replace_abs_atom(c, target, is_neg))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| replace_abs_atom(c, target, is_neg))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            replace_abs_atom(b, target, is_neg),
            replace_abs_atom(e, target, is_neg),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| replace_abs_atom(c, target, is_neg))
                .collect(),
        ),
        _ => expr.clone(),
    }
}
