//! Homogeneous two-log reduction (`F(u, v) op 0` -> `w = u/v`) and
//! polynomial-coefficient quadratic-in-`u` factoring for `v43_lograd_log_sub`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::canon_expand;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::dom::{RawSet, build_cells_from_crits};
use super::log::{collect_endpoints, invert_log_eq};
use super::norm::{expr_same, log_arg_base, presimplify};
use super::poly::{
    diff_expr, exact_sqrt_unipoly, extract_rat_poly, flatten_add, flatten_mul, int_from_expr,
    mul_expr, poly_all_real_crits, sum_expr,
};
use super::solve_sub;

/// Handles homogeneous degree-2 (or ratio-shifted) two-log relations
/// `a*u^2 + b*u*v + c*v^2 op 0` where `u = log_B(A), v = log_B(C)`.
pub(super) fn try_homogeneous_two_log(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let mut pairs = Vec::new();
    collect_same_base_logs(&diff, var, &mut pairs);
    let (a1, a2, b1) = pick_two_same_base_logs(&pairs, var)?;
    let (u_sym, v_sym) = (SymbolId::new("__v43_hu"), SymbolId::new("__v43_hv"));
    let rewritten = rewrite_two_logs(&diff, &a1, &a2, &b1, var, &u_sym, &v_sym)?;
    if rewritten.free_symbols().contains(var) {
        return None;
    }
    let exp = canon_expand(&rewritten).ok()?;
    let (a, b, c) = extract_homog_quad(&exp, &u_sym, &v_sym)?;
    let poly = UniPoly::from_coeffs(vec![c, b, a]).ok()?;
    let mut x_crits = Vec::new();
    for w in poly_all_real_crits(&poly)? {
        x_crits.extend(invert_log_eq(raw_input, &a1, &a2, &w.expr, var, depth)?);
    }
    if let Some(v0) = invert_log_eq(raw_input, &a2, &b1, &Expr::int(0), var, depth) {
        x_crits.extend(v0);
    }
    build_cells_from_crits(raw_input, op, left, right, var, x_crits)
}

fn pick_two_same_base_logs(pairs: &[(Expr, Expr)], var: &SymbolId) -> Option<(Expr, Expr, Expr)> {
    for (i, (a1, b1)) in pairs.iter().enumerate() {
        let mut group = vec![a1.clone()];
        for (j, (a2, b2)) in pairs.iter().enumerate() {
            if i != j && expr_same(b1, b2, var) && !group.iter().any(|g| expr_same(g, a2, var)) {
                group.push(a2.clone());
            }
        }
        if group.len() == 2 {
            return Some((group.remove(0), group.remove(0), b1.clone()));
        }
    }
    None
}

fn collect_same_base_logs(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Expr)>) {
    if let Some((a, b)) = log_arg_base(expr)
        && a.free_symbols().contains(var)
        && !out
            .iter()
            .any(|(pa, pb)| expr_same(pa, &a, var) && expr_same(pb, &b, var))
    {
        out.push((a, b));
    }
    let _ = expr.any_child(|c| {
        collect_same_base_logs(c, var, out);
        false
    });
}

fn rewrite_two_logs(
    expr: &Expr,
    a1: &Expr,
    a2: &Expr,
    base: &Expr,
    var: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    if let Some((la, lb)) = log_arg_base(expr) {
        return rewrite_two_log_leaf(&la, &lb, a1, a2, base, var, u, v);
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| rewrite_two_logs(c, a1, a2, base, var, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| rewrite_two_logs(c, a1, a2, base, var, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_two_logs(b, a1, a2, base, var, u, v)?,
            rewrite_two_logs(e, a1, a2, base, var, u, v)?,
        )),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_two_log_leaf(
    la: &Expr,
    lb: &Expr,
    a1: &Expr,
    a2: &Expr,
    base: &Expr,
    var: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if expr_same(lb, base, var) && expr_same(la, a1, var) {
        return Some(Expr::Symbol(u.clone()));
    }
    if expr_same(lb, base, var) && expr_same(la, a2, var) {
        return Some(Expr::Symbol(v.clone()));
    }
    if expr_same(la, a1, var) && expr_same(lb, a2, var) {
        return Some(Expr::mul(vec![
            Expr::Symbol(u.clone()),
            Expr::pow(Expr::Symbol(v.clone()), Expr::int(-1)),
        ]));
    }
    if expr_same(la, a2, var) && expr_same(lb, a1, var) {
        return Some(Expr::mul(vec![
            Expr::Symbol(v.clone()),
            Expr::pow(Expr::Symbol(u.clone()), Expr::int(-1)),
        ]));
    }
    None
}

fn extract_homog_quad(expr: &Expr, u: &SymbolId, v: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let mut total_deg: Option<i64> = None;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for t in terms {
        let (du, dv, coef) = homog_monomial(t, u, v)?;
        let td = du + dv;
        match total_deg {
            None => total_deg = Some(td),
            Some(prev) if prev == td => {}
            Some(_) => return None,
        }
        match du {
            2 => a = a.checked_add(&coef).ok()?,
            1 => b = b.checked_add(&coef).ok()?,
            0 => c = c.checked_add(&coef).ok()?,
            _ => return None,
        }
    }
    (!a.is_zero() && !c.is_zero()).then_some((a, b, c))
}

fn homog_monomial(term: &Expr, u: &SymbolId, v: &SymbolId) -> Option<(i64, i64, Rat)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut du, mut dv, mut coef) = (0i64, 0i64, Rat::one());
    for f in fs {
        if let Some(r) = as_rat(f) {
            coef = coef.checked_mul(&r).ok()?;
        } else if matches!(f, Expr::Symbol(s) if s == u) {
            du += 1;
        } else if matches!(f, Expr::Symbol(s) if s == v) {
            dv += 1;
        } else if let Expr::Pow(b, e) = f
            && let Some(k) = int_from_expr(e)
        {
            if matches!(b.as_ref(), Expr::Symbol(s) if s == u) {
                du += k;
            } else if matches!(b.as_ref(), Expr::Symbol(s) if s == v) {
                dv += k;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    Some((du, dv, coef))
}

/// Handles `A(x)*u^2 + B(x)*u + C(x) op 0` where `u = log_B(G(x))` and
/// `B(x)^2 - 4*A(x)*C(x) = S(x)^2` (or `A(x) == 0` linear in `u`).
pub(super) fn try_poly_coeff_log_quad(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let mut logs = Vec::new();
    collect_same_base_logs(&diff, var, &mut logs);
    if logs.len() != 1 {
        return None;
    }
    let (arg, base) = logs.remove(0);
    let u_sym = SymbolId::new("__v43_qu");
    let exp = canon_expand(&replace_exact_log(&diff, &arg, &base, var, &u_sym)?).ok()?;
    let (a_p, b_p, c_p) = extract_poly_u_coeffs(&exp, var, &u_sym)?;
    let u_expr = Expr::log(arg, base);
    let mut crits = Vec::new();
    if a_p.is_zero() {
        crits.extend(poly_all_real_crits(&b_p)?);
        let rhs = simplify_rat_ratio(&c_p.checked_neg().ok()?, &b_p, var);
        let (sub, _, _) = solve_sub(raw_input, RelOp::Eq, &u_expr, &rhs, var, depth + 1)?;
        crits.extend(collect_endpoints(&sub));
    } else {
        let four_ac = UniPoly::constant(Rat::from_i64(4))
            .checked_mul(&a_p)
            .ok()?
            .checked_mul(&c_p)
            .ok()?;
        let s_p = exact_sqrt_unipoly(&b_p.checked_mul(&b_p).ok()?.checked_sub(&four_ac).ok()?)?;
        crits.extend(poly_all_real_crits(&a_p)?);
        let two_a = UniPoly::constant(Rat::from_i64(2)).checked_mul(&a_p).ok()?;
        let neg_b = b_p.checked_neg().ok()?;
        for branch in [neg_b.checked_add(&s_p).ok()?, neg_b.checked_sub(&s_p).ok()?] {
            let rhs = simplify_rat_ratio(&branch, &two_a, var);
            let (sub, _, _) = solve_sub(raw_input, RelOp::Eq, &u_expr, &rhs, var, depth + 1)?;
            crits.extend(collect_endpoints(&sub));
        }
    }
    build_cells_from_crits(raw_input, op, left, right, var, crits)
}

fn simplify_rat_ratio(num: &UniPoly, den: &UniPoly, var: &SymbolId) -> Expr {
    let raw = Expr::mul(vec![
        num.to_expr(var),
        Expr::pow(den.to_expr(var), Expr::int(-1)),
    ]);
    if let Some((rn, rd)) = extract_rat_poly(&raw, var) {
        if rd == UniPoly::one() {
            return presimplify(&rn.to_expr(var), var);
        }
        return presimplify(
            &Expr::mul(vec![
                rn.to_expr(var),
                Expr::pow(rd.to_expr(var), Expr::int(-1)),
            ]),
            var,
        );
    }
    presimplify(&raw, var)
}

fn replace_exact_log(
    expr: &Expr,
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    u: &SymbolId,
) -> Option<Expr> {
    if let Some((la, lb)) = log_arg_base(expr)
        && (la.free_symbols().contains(var) || lb.free_symbols().contains(var))
    {
        return (expr_same(&la, arg, var) && expr_same(&lb, base, var))
            .then(|| Expr::Symbol(u.clone()));
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| replace_exact_log(c, arg, base, var, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| replace_exact_log(c, arg, base, var, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            replace_exact_log(b, arg, base, var, u)?,
            replace_exact_log(e, arg, base, var, u)?,
        )),
        _ => Some(expr.clone()),
    }
}

fn extract_poly_u_coeffs(
    expr: &Expr,
    var: &SymbolId,
    u: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut c0, mut c1, mut c2) = (Vec::new(), Vec::new(), Vec::new());
    for t in terms {
        let (deg, rest) = split_u_degree(t, u)?;
        match deg {
            0 => c0.push(rest),
            1 => c1.push(rest),
            2 => c2.push(rest),
            _ => return None,
        }
    }
    let to_poly = |xs: Vec<Expr>| -> Option<UniPoly> {
        let (n, d) = extract_rat_poly(&sum_expr(xs), var)?;
        (d == UniPoly::one()).then_some(n)
    };
    let (a, b, c) = (to_poly(c2)?, to_poly(c1)?, to_poly(c0)?);
    (!a.is_zero() || !b.is_zero()).then_some((a, b, c))
}

fn split_u_degree(term: &Expr, u: &SymbolId) -> Option<(i64, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut deg, mut rest) = (0i64, Vec::new());
    for f in fs {
        if matches!(f, Expr::Symbol(s) if s == u) {
            deg += 1;
        } else if let Expr::Pow(b, e) = f
            && matches!(b.as_ref(), Expr::Symbol(s) if s == u)
        {
            deg += int_from_expr(e)?;
        } else if !f.free_symbols().contains(u) {
            rest.push(f.clone());
        } else {
            return None;
        }
    }
    (0..=2).contains(&deg).then(|| (deg, mul_expr(rest)))
}
