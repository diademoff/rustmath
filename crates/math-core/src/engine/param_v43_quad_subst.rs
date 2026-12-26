//! Algebraic variable substitutions and quartic reductions for 1D parametric queries.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::ir::{BiPoly, EndSpec, VarDom};
use super::subst_trans::try_exp_subst;
use super::subst_trig::try_trig_subst;

/// Result of reducing an expression in `x` via a substitution `t = g(x)`.
pub(super) struct SubstResult {
    pub(super) expr: Expr,
    pub(super) range: VarDom,
    pub(super) bijective: bool,
}

/// Attempts to reduce a relation or expression in `x` to a rational expression in `t_sym`.
pub(super) fn try_substitute_expr(
    expr: &Expr,
    x: &SymbolId,
    x_dom: &VarDom,
    t_sym: &SymbolId,
    need_bijection: bool,
) -> Option<SubstResult> {
    if !need_bijection && let Some(res) = try_rat_quad_frac(expr, x, x_dom, t_sym) {
        return Some(res);
    }
    if !need_bijection && let Some(res) = try_sqrt_over_linear(expr, x, x_dom, t_sym) {
        return Some(res);
    }
    if let Some(res) = try_exp_subst(expr, x, x_dom, t_sym, need_bijection) {
        return Some(res);
    }
    if !need_bijection && let Some(res) = try_trig_subst(expr, x, x_dom, t_sym) {
        return Some(res);
    }
    None
}

/// Attempts monotone outer-exponential reduction `b^(E(x, p)) op c` -> `E(x, p) op' k`.
pub(super) fn try_strip_outer_exp(rel: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let (pow_side, const_side, flipped_sides) = match (l.as_ref(), r.as_ref()) {
        (Expr::Pow(b, e), c) if e.free_symbols().contains(x) && c.free_symbols().is_empty() => {
            ((b.as_ref(), e.as_ref()), c, false)
        }
        (c, Expr::Pow(b, e)) if e.free_symbols().contains(x) && c.free_symbols().is_empty() => {
            ((b.as_ref(), e.as_ref()), c, true)
        }
        _ => return None,
    };
    let base = const_rat(pow_side.0)?;
    let rhs = const_rat(const_side)?;
    if !base.is_positive() || base.is_one() || !rhs.is_positive() {
        return None;
    }
    let k = exact_log_int(&base, &rhs)?;
    let mut eff_op = if flipped_sides { flip_op(*op) } else { *op };
    if base < Rat::one() {
        eff_op = flip_op(eff_op);
    }
    Some(Expr::rel(eff_op, pow_side.1.clone(), Expr::int(k)))
}

/// Detects a shifted biquadratic `A(p)(x - s(p))^4 + B(p)(x - s(p))^2 + C(p) = 0`.
pub(super) fn detect_shifted_biquad(
    poly: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, BiPoly)> {
    if poly.degree_in(x) != 4 {
        return None;
    }
    let c = poly.coeffs_in(x);
    let a4 = c.get(&4)?.clone();
    let a3 = c.get(&3).cloned().unwrap_or_else(MultiPoly::zero);
    let four_a4 = a4.checked_scale(&Rat::from_i64(4)).ok()?;
    let shift_mp = a3.exact_div_by(&four_a4).ok()??.checked_neg().ok()?;
    let shift_uni = UniPoly::from_expr(&shift_mp.to_expr(), param).ok()??;
    let repl = MultiPoly::var(x.clone()).checked_add(&shift_mp).ok()?;
    let sc = poly.substitute_var(x, &repl).ok()?.coeffs_in(x);
    if sc.get(&3).is_some_and(|p| !p.is_zero()) || sc.get(&1).is_some_and(|p| !p.is_zero()) {
        return None;
    }
    let coeff_uni = |k: u32| -> Option<UniPoly> {
        let mp = sc.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
        UniPoly::from_expr(&mp.to_expr(), param).ok()?
    };
    Some((
        shift_uni,
        BiPoly::from_coeffs(vec![coeff_uni(0)?, coeff_uni(2)?, coeff_uni(4)?]),
    ))
}

/// Detects anti-palindromic quartic `a x^4 + b x^3 + c x^2 - b x + a = 0` on `(-inf, -1)` or `(1, +inf)`.
pub(super) fn detect_antipalindromic_quartic(
    poly: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    x_dom: &VarDom,
) -> Option<(BiPoly, VarDom)> {
    if poly.degree_in(x) != 4 || !x_dom.excl.is_empty() || x_dom.ivs.len() != 1 {
        return None;
    }
    let iv = &x_dom.ivs[0];
    let t_dom = match (&iv.lo, &iv.hi) {
        (EndSpec::NegInf, EndSpec::Poly(hi)) if hi == &UniPoly::constant(Rat::from_i64(-1)) => {
            VarDom::const_iv(None, Some((Rat::zero(), iv.hi_incl)))
        }
        (EndSpec::Poly(lo), EndSpec::PosInf) if lo == &UniPoly::constant(Rat::one()) => {
            VarDom::const_iv(Some((Rat::zero(), iv.lo_incl)), None)
        }
        _ => return None,
    };
    let c = poly.coeffs_in(x);
    let get = |k: u32| c.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
    let (a4, a3, a2, a1, a0) = (get(4), get(3), get(2), get(1), get(0));
    if a4 != a0 || !a3.checked_add(&a1).ok()?.is_zero() {
        return None;
    }
    let u2 = UniPoly::from_expr(&a4.to_expr(), param).ok()??;
    let u1 = UniPoly::from_expr(&a3.to_expr(), param).ok()??;
    let two_a4 = a4.checked_scale(&Rat::from_i64(2)).ok()?;
    let u0 = UniPoly::from_expr(&a2.checked_add(&two_a4).ok()?.to_expr(), param).ok()??;
    Some((BiPoly::from_coeffs(vec![u0, u1, u2]), t_dom))
}

/// Attempts homogeneous quadratic factoring in `(x^2, x + c)` (degree 4 -> two quadratics).
pub(super) fn try_split_homog_quartic(
    poly: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(BiPoly, BiPoly)> {
    if poly.degree_in(x) != 4 {
        return None;
    }
    for shift in [-2_i64, -1, 1, 2] {
        if let Some(pair) = try_homog_shift(poly, x, param, shift) {
            return Some(pair);
        }
    }
    None
}

fn try_homog_shift(
    poly: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    shift: i64,
) -> Option<(BiPoly, BiPoly)> {
    let u = MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::constant(Rat::from_i64(shift)))
        .ok()?;
    let x2 = MultiPoly::var(x.clone()).checked_pow(2).ok()?;
    let (a, b, c_mp) = homog_coeffs(poly, x, &x2, &u)?;
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &a.checked_mul(&c_mp)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let (q_sq, scale) = super::super::parametric_guards::perfect_square_poly(&disc)?;
    if !scale.is_positive() {
        return None;
    }
    let q = q_sq
        .checked_scale(&scale.checked_exact_sqrt().ok()??)
        .ok()?;
    let two_a = a.checked_scale(&Rat::from_i64(2)).ok()?;
    let f1 = two_a
        .checked_mul(&x2)
        .ok()?
        .checked_add(&b.checked_add(&q).ok()?.checked_mul(&u).ok()?)
        .ok()?;
    let f2 = two_a
        .checked_mul(&x2)
        .ok()?
        .checked_add(&b.checked_sub(&q).ok()?.checked_mul(&u).ok()?)
        .ok()?;
    Some((
        BiPoly::from_multi(&f1, x, param)?,
        BiPoly::from_multi(&f2, x, param)?,
    ))
}

fn homog_coeffs(
    poly: &MultiPoly,
    x: &SymbolId,
    x2: &MultiPoly,
    u: &MultiPoly,
) -> Option<(MultiPoly, MultiPoly, MultiPoly)> {
    let a = poly.coeffs_in(x).get(&4)?.clone();
    let rem1 = poly
        .checked_sub(&a.checked_mul(&x2.checked_pow(2).ok()?).ok()?)
        .ok()?;
    let q1 = rem1.exact_div_by(u).ok()??;
    let b = q1
        .coeffs_in(x)
        .get(&2)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let rem2 = rem1
        .checked_sub(&b.checked_mul(x2).ok()?.checked_mul(u).ok()?)
        .ok()?;
    let c_mp = rem2.exact_div_by(&u.checked_mul(u).ok()?).ok()??;
    (c_mp.degree_in(x) == 0).then_some((a, b, c_mp))
}

fn try_rat_quad_frac(
    expr: &Expr,
    x: &SymbolId,
    x_dom: &VarDom,
    t_sym: &SymbolId,
) -> Option<SubstResult> {
    if !is_all_reals_dom(x_dom) {
        return None;
    }
    let mut replaced = false;
    let out = replace_x2_over_1_plus_x2(expr, x, t_sym, &mut replaced);
    if !replaced || out.free_symbols().contains(x) {
        return None;
    }
    Some(SubstResult {
        expr: out,
        range: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::one(), false))),
        bijective: false,
    })
}

fn replace_x2_over_1_plus_x2(
    expr: &Expr,
    x: &SymbolId,
    t_sym: &SymbolId,
    replaced: &mut bool,
) -> Expr {
    if is_x2_over_1_plus_x2(expr, x) {
        *replaced = true;
        return Expr::Symbol(t_sym.clone());
    }
    map_children(expr, |c| replace_x2_over_1_plus_x2(c, x, t_sym, replaced))
}

fn is_x2_over_1_plus_x2(expr: &Expr, x: &SymbolId) -> bool {
    let Ok(Some((num, den))) = extract_multivar_rational(expr) else {
        return false;
    };
    let Ok(x2) = MultiPoly::var(x.clone()).checked_pow(2) else {
        return false;
    };
    let Ok(x2_p1) = x2.checked_add(&MultiPoly::one()) else {
        return false;
    };
    num == x2 && den == x2_p1
}

fn try_sqrt_over_linear(
    expr: &Expr,
    x: &SymbolId,
    x_dom: &VarDom,
    t_sym: &SymbolId,
) -> Option<SubstResult> {
    if !is_nonneg_dom(x_dom) {
        return None;
    }
    let mut replaced = false;
    let out = replace_sqrt_over_1_plus_x(expr, x, t_sym, &mut replaced);
    if !replaced || out.free_symbols().contains(x) {
        return None;
    }
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    Some(SubstResult {
        expr: out,
        range: VarDom::const_iv(Some((Rat::zero(), true)), Some((half, true))),
        bijective: false,
    })
}

fn replace_sqrt_over_1_plus_x(
    expr: &Expr,
    x: &SymbolId,
    t_sym: &SymbolId,
    replaced: &mut bool,
) -> Expr {
    if let Expr::Mul(items) = expr {
        let (mut has_sqrt, mut has_x, mut inv_p, mut rest) = (false, false, 0_i64, Vec::new());
        for it in items {
            if matches!(it, Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && args[0] == Expr::Symbol(x.clone()))
            {
                has_sqrt = true;
            } else if it == &Expr::Symbol(x.clone()) {
                has_x = true;
            } else if let Expr::Pow(b, e) = it
                && is_one_plus_x(b, x)
                && let Some(k) = const_i64(e)
                && k < 0
            {
                inv_p += -k;
            } else {
                rest.push(replace_sqrt_over_1_plus_x(it, x, t_sym, replaced));
            }
        }
        if has_sqrt && inv_p == 1 {
            *replaced = true;
            rest.push(Expr::Symbol(t_sym.clone()));
            return collapse_mul(rest);
        }
        if has_x && inv_p == 2 {
            *replaced = true;
            rest.push(Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2)));
            return collapse_mul(rest);
        }
    }
    map_children(expr, |c| replace_sqrt_over_1_plus_x(c, x, t_sym, replaced))
}

fn collapse_mul(mut items: Vec<Expr>) -> Expr {
    if items.len() == 1 {
        items.remove(0)
    } else {
        Expr::mul(items)
    }
}

fn is_one_plus_x(expr: &Expr, x: &SymbolId) -> bool {
    MultiPoly::from_expr(expr).ok().flatten().is_some_and(|mp| {
        MultiPoly::var(x.clone())
            .checked_add(&MultiPoly::one())
            .is_ok_and(|t| mp == t)
    })
}

pub(super) fn map_children(expr: &Expr, mut f: impl FnMut(&Expr) -> Expr) -> Expr {
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(&mut f).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(&mut f).collect()),
        Expr::Pow(a, b) => Expr::pow(f(a), f(b)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(&mut f).collect()),
        Expr::Rel(op, a, b) => Expr::rel(*op, f(a), f(b)),
        Expr::System(xs) => Expr::system(xs.iter().map(&mut f).collect()),
        Expr::FuncCall { name, order, args } => {
            Expr::func_call(name.clone(), *order, args.iter().map(&mut f).collect())
        }
        other => other.clone(),
    }
}

pub(super) fn is_all_reals_dom(dom: &VarDom) -> bool {
    dom.excl.is_empty()
        && dom.ivs.len() == 1
        && matches!(dom.ivs[0].lo, EndSpec::NegInf)
        && matches!(dom.ivs[0].hi, EndSpec::PosInf)
}

fn is_nonneg_dom(dom: &VarDom) -> bool {
    dom.excl.is_empty()
        && dom.ivs.len() == 1
        && matches!(&dom.ivs[0].lo, EndSpec::Poly(p) if p.is_zero())
        && dom.ivs[0].lo_incl
        && matches!(dom.ivs[0].hi, EndSpec::PosInf)
}

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(xs) => {
            let mut acc = Rat::one();
            for x in xs {
                acc = acc.checked_mul(&const_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let br = const_rat(b)?;
            let k32 = i32::try_from(const_i64(e)?).ok()?;
            (k32.unsigned_abs() <= 16).then(|| br.checked_pow(k32).ok())?
        }
        _ => None,
    }
}

pub(super) fn const_i64(expr: &Expr) -> Option<i64> {
    let r = const_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64())?
}

pub(super) fn exact_log_int(base: &Rat, val: &Rat) -> Option<i64> {
    if val.is_one() {
        return Some(0);
    }
    for k in -8_i32..=8 {
        if k != 0 && base.checked_pow(k).ok().as_ref() == Some(val) {
            return Some(i64::from(k));
        }
    }
    None
}

pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn negate_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Eq => RelOp::Neq,
        RelOp::Neq => RelOp::Eq,
        RelOp::Lt => RelOp::Ge,
        RelOp::Le => RelOp::Gt,
        RelOp::Gt => RelOp::Le,
        RelOp::Ge => RelOp::Lt,
    }
}
