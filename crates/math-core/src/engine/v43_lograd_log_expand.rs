//! Targeted domain-preserving logarithmic product/quotient expansion pass.
//!
//! Expands `log_B(c * prod P_i^{e_i} / prod Q_j^{f_j})` whenever factors overlap
//! another log's base/argument or form a perfect-square exponential quadratic,
//! exposing cancellations and single-atom substitutions while the caller retains
//! untouched `raw_input` for domain admissibility.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::super::poly_extract::rat_expr;
use super::dom::eval_const_f64;
use super::exp::extract_exp_monomial;
use super::norm::{exact_const_log_ratio, expr_same, log_arg_base, presimplify};
use super::poly::{
    exact_sqrt_unipoly, extract_rat_poly, flatten_add, flatten_mul, mul_expr, sum_expr,
};

/// Expands shared polynomial, rational, and exponential-quadratic products
/// inside `log(...)` across `(left, right)`, then re-runs `presimplify`.
pub(super) fn expand_shared_logs(left: &Expr, right: &Expr, var: &SymbolId) -> (Expr, Expr) {
    let mut known_pos = Vec::new();
    let mut atoms = Vec::new();
    collect_log_context(left, var, &mut known_pos, &mut atoms);
    collect_log_context(right, var, &mut known_pos, &mut atoms);
    if atoms.is_empty() {
        return (left.clone(), right.clone());
    }
    let l2 = expand_node(left, var, &known_pos, &atoms, 0);
    let r2 = expand_node(right, var, &known_pos, &atoms, 0);
    if l2 == *left && r2 == *right {
        return (l2, r2);
    }
    (presimplify(&l2, var), presimplify(&r2, var))
}

fn collect_log_context(
    expr: &Expr,
    var: &SymbolId,
    known_pos: &mut Vec<Expr>,
    atoms: &mut Vec<Expr>,
) {
    if let Some((arg, base)) = log_arg_base(expr) {
        for slot in [&arg, &base] {
            if slot.free_symbols().contains(var) {
                if !known_pos.contains(slot) {
                    known_pos.push(slot.clone());
                }
                if !atoms.iter().any(|a| expr_same(a, slot, var)) {
                    atoms.push(slot.clone());
                }
            }
        }
    }
    let _ = expr.any_child(|c| {
        collect_log_context(c, var, known_pos, atoms);
        false
    });
}

fn expand_node(
    expr: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
    atoms: &[Expr],
    depth: usize,
) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let next = depth + 1;
    if let Some((arg, base)) = log_arg_base(expr)
        && arg.free_symbols().contains(var)
        && let Some(expanded) = expand_one_log(&arg, &base, var, known_pos, atoms)
    {
        return expanded;
    }
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| expand_node(c, var, known_pos, atoms, next))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| expand_node(c, var, known_pos, atoms, next))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            expand_node(b, var, known_pos, atoms, next),
            expand_node(e, var, known_pos, atoms, next),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| expand_node(c, var, known_pos, atoms, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn expand_one_log(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
    atoms: &[Expr],
) -> Option<Expr> {
    if let Some(e) = expand_rat_poly_log(arg, base, var, known_pos, atoms) {
        return Some(e);
    }
    if let Some(e) = expand_exp_quad_log(arg, base, var, known_pos) {
        return Some(e);
    }
    expand_mul_quot_log(arg, base, var, known_pos, atoms)
}

fn expand_rat_poly_log(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
    atoms: &[Expr],
) -> Option<Expr> {
    let (num, den) = extract_rat_poly(arg, var)?;
    let fn_ = factor_unipoly(&num).ok()?;
    let fd_ = factor_unipoly(&den).ok()?;
    let mut content = fn_.content.checked_div(&fd_.content).ok()?;
    let mut items: Vec<(i64, Expr)> = Vec::new();
    let mut shared = false;
    for (sign, fac_list) in [(1i64, fn_.factors), (-1i64, fd_.factors)] {
        for f in fac_list {
            let mult = sign * i64::from(f.multiplicity);
            let pe = f.poly.to_expr(var);
            let neg_pe = f.poly.checked_neg().ok()?.to_expr(var);
            let (chosen, flipped) = pick_signed_factor(&pe, &neg_pe, var, known_pos, atoms);
            if flipped && (f.multiplicity % 2 != 0) {
                content = content.neg_val();
            }
            if atoms.iter().any(|a| expr_same(a, &chosen, var)) && !expr_same(&chosen, arg, var) {
                shared = true;
            }
            items.push((mult, chosen));
        }
    }
    let has_c = !content.is_one() && content.is_positive();
    if !content.is_positive() || (!shared && !(items.len() >= 2 && has_c)) {
        return None;
    }
    let mut sum_terms = Vec::new();
    if has_c {
        sum_terms.push(const_log_expr(rat_expr(&content), base));
    }
    for (m, f_e) in items {
        sum_terms.push(scaled_pos_log(f_e, base, m, var, known_pos));
    }
    Some(sum_expr(sum_terms))
}

fn const_log_expr(ce: Expr, base: &Expr) -> Expr {
    exact_const_log_ratio(&ce, base)
        .map(|r| rat_expr(&r))
        .unwrap_or_else(|| Expr::log(ce, base.clone()))
}

fn scaled_pos_log(expr: Expr, base: &Expr, mult: i64, var: &SymbolId, known_pos: &[Expr]) -> Expr {
    let inner = if known_pos.iter().any(|k| expr_same(k, &expr, var)) {
        expr
    } else {
        Expr::func(FuncKind::Abs, vec![expr])
    };
    let log_e = Expr::log(inner, base.clone());
    if mult == 1 {
        log_e
    } else {
        Expr::mul(vec![Expr::int(mult), log_e])
    }
}

fn pick_signed_factor(
    pe: &Expr,
    neg_pe: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
    atoms: &[Expr],
) -> (Expr, bool) {
    if known_pos.iter().any(|k| expr_same(k, neg_pe, var))
        || (!known_pos.iter().any(|k| expr_same(k, pe, var))
            && atoms.iter().any(|a| expr_same(a, neg_pe, var)))
    {
        (neg_pe.clone(), true)
    } else {
        (pe.clone(), false)
    }
}

/// Factors `c * (b^x - d)^2` or `c * (b^x - d)` inside `log_B(...)`.
fn expand_exp_quad_log(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
) -> Option<Expr> {
    let (pb, poly) = collect_exp_quad_poly(arg, var)?;
    let (lead, lin, mult) = if poly.degree() == Some(2) {
        let lead = poly.leading_coeff()?.clone();
        if !lead.is_positive() {
            return None;
        }
        let monic = poly.checked_scale(&lead.checked_recip().ok()?).ok()?;
        (lead, exact_sqrt_unipoly(&monic)?, 2i64)
    } else if poly.degree() == Some(1) {
        let lead = poly.leading_coeff()?.clone();
        if !lead.is_positive() || lead.is_one() {
            return None;
        }
        let monic = poly.checked_scale(&lead.checked_recip().ok()?).ok()?;
        (lead, monic, 1i64)
    } else {
        return None;
    };
    let atom = canon(&Expr::add(vec![
        Expr::pow(pb, Expr::Symbol(var.clone())),
        rat_expr(&lin.coeff(0)),
    ]))
    .ok()?;
    let inner = if mult % 2 != 0 || known_pos.iter().any(|k| expr_same(k, &atom, var)) {
        atom
    } else {
        Expr::func(FuncKind::Abs, vec![atom])
    };
    let c_log = const_log_expr(rat_expr(&lead), base);
    let term = if mult == 1 {
        Expr::log(inner, base.clone())
    } else {
        Expr::mul(vec![Expr::int(mult), Expr::log(inner, base.clone())])
    };
    Some(Expr::add(vec![c_log, term]))
}

fn collect_exp_quad_poly(arg: &Expr, var: &SymbolId) -> Option<(Expr, UniPoly)> {
    let mut terms = Vec::new();
    flatten_add(arg, &mut terms);
    if !(2..=3).contains(&terms.len()) {
        return None;
    }
    let mut exp_base: Option<Expr> = None;
    let (mut c0, mut c1, mut c2) = (Rat::zero(), Rat::zero(), Rat::zero());
    for t in terms {
        let (coef_e, b_opt, e) = extract_exp_monomial(t, var)?;
        let Some(b) = b_opt else {
            c0 = c0.checked_add(&as_rat(&coef_e)?).ok()?;
            continue;
        };
        let coef = as_rat(&coef_e)?;
        let (pb, ratio) = match &exp_base {
            None => {
                exp_base = Some(b.clone());
                (b, Rat::one())
            }
            Some(prev) => (prev.clone(), exact_const_log_ratio(&b, prev)?),
        };
        let scaled = presimplify(&Expr::mul(vec![rat_expr(&ratio), e]), var);
        let (en, ed) = extract_rat_poly(&scaled, var)?;
        if ed.degree() != Some(0) || en.degree() != Some(1) {
            return None;
        }
        let dc = ed.coeff(0);
        let slope = en.coeff(1).checked_div(&dc).ok()?;
        let shift = en.coeff(0).checked_div(&dc).ok()?;
        let sh_i = shift.is_integer().then(|| shift.numer().to_i64())??;
        let br = as_rat(&pb)?;
        let total = coef
            .checked_mul(&br.checked_pow(i32::try_from(sh_i).ok()?).ok()?)
            .ok()?;
        if slope == Rat::one() {
            c1 = c1.checked_add(&total).ok()?;
        } else if slope == Rat::from_i64(2) {
            c2 = c2.checked_add(&total).ok()?;
        } else {
            return None;
        }
    }
    Some((exp_base?, UniPoly::from_coeffs(vec![c0, c1, c2]).ok()?))
}

/// Expands `log_B(c * A / D)` for non-poly `A` or `D` sharing a logarithmic atom.
fn expand_mul_quot_log(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
    atoms: &[Expr],
) -> Option<Expr> {
    let mut fs = Vec::new();
    flatten_mul(arg, &mut fs);
    if fs.len() < 2 {
        return None;
    }
    let (mut cs, mut vs) = (Vec::new(), Vec::new());
    for f in fs {
        if !f.free_symbols().contains(var) {
            cs.push(f.clone());
        } else if let Expr::Pow(b, e) = f
            && as_rat(e) == Some(Rat::from_i64(-1))
        {
            vs.push((-1i64, b.as_ref().clone()));
        } else {
            vs.push((1i64, f.clone()));
        }
    }
    let hit = vs
        .iter()
        .any(|(_, v)| atoms.iter().any(|a| expr_same(a, v, var)) && !expr_same(v, arg, var));
    if !hit {
        return None;
    }
    let mut out = Vec::new();
    if !cs.is_empty() {
        let ce = canon(&mul_expr(cs)).ok()?;
        if !eval_const_f64(&ce).is_some_and(|v| v > 0.0) {
            return None;
        }
        out.push(const_log_expr(ce, base));
    }
    for (sgn, v) in vs {
        out.push(scaled_pos_log(v, base, sgn, var, known_pos));
    }
    Some(sum_expr(out))
}
