//! Logarithmic power/base extraction and exact constant log-ratio helpers
//! for `v43_lograd_norm`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::eval::{as_rat, exact_log, exact_nth_root_rat};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::super::poly_extract::rat_expr;
use super::norm::is_known_pos;
use super::poly::{
    denest_quad_surd, exact_sqrt_unipoly, extract_rat_poly, flatten_mul, int_from_expr,
};

pub(super) fn simplify_log(
    mut arg: Expr,
    mut base: Expr,
    var: &SymbolId,
    known_pos: &[Expr],
) -> Expr {
    arg = simplify_rat_slot(arg, var);
    base = simplify_rat_slot(base, var);
    if let Some(c) = fold_trivial_log(&arg, &base, var) {
        return c;
    }
    if let Some(expanded) = expand_const_base_exp_in_log(&arg, &base, var) {
        return expanded;
    }
    let mut scale = Rat::one();
    if let Some((new_base, b_exp)) = extract_base_power(&base, var, known_pos)
        && let Ok(next) = scale.checked_div(&b_exp)
    {
        base = new_base;
        scale = next;
    }
    if let Some((shift_c, new_arg, a_exp)) = extract_arg_power(&arg, &base, var, known_pos)
        && let Ok(next) = scale.checked_mul(&a_exp)
    {
        if !shift_c.is_zero() {
            let core_log = Expr::log(new_arg, base);
            let scaled = scale_expr(core_log, &next);
            let shifted = scale.checked_mul(&shift_c).unwrap_or(shift_c);
            return Expr::add(vec![rat_expr(&shifted), scaled]);
        }
        arg = new_arg;
        scale = next;
    }
    let core = fold_trivial_log(&arg, &base, var).unwrap_or_else(|| Expr::log(arg, base));
    scale_expr(core, &scale)
}

fn simplify_rat_slot(expr: Expr, var: &SymbolId) -> Expr {
    if expr.free_symbols().contains(var)
        && let Some((num, den)) = extract_rat_poly(&expr, var)
        && den == UniPoly::one()
    {
        return num.to_expr(var);
    }
    expr
}

fn fold_trivial_log(arg: &Expr, base: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Some(r) = exact_const_log_ratio(arg, base) {
        return Some(rat_expr(&r));
    }
    if *arg == Expr::int(1) {
        return Some(Expr::int(0));
    }
    if expr_same(arg, base, var) {
        return Some(Expr::int(1));
    }
    None
}

/// Expands `log_B(c * a^E)` -> `log_B(c) + E * log_B(a)` when `a, c, B` are
/// positive constants and `E` contains `var`.
fn expand_const_base_exp_in_log(arg: &Expr, base: &Expr, var: &SymbolId) -> Option<Expr> {
    if base.free_symbols().contains(var) {
        return None;
    }
    let mut fs = Vec::new();
    flatten_mul(arg, &mut fs);
    let mut const_facs = Vec::new();
    let mut exp_terms = Vec::new();
    for f in fs {
        if !f.free_symbols().contains(var) {
            const_facs.push(f.clone());
        } else if let Expr::Pow(a, e) = f
            && !a.free_symbols().contains(var)
            && super::dom::eval_const_f64(a).is_some_and(|v| v > 0.0)
        {
            let log_a = exact_const_log_ratio(a, base)
                .map(|r| rat_expr(&r))
                .unwrap_or_else(|| Expr::log(a.as_ref().clone(), base.clone()));
            exp_terms.push(Expr::mul(vec![e.as_ref().clone(), log_a]));
        } else {
            return None;
        }
    }
    if exp_terms.is_empty() {
        return None;
    }
    if !const_facs.is_empty() {
        let c_e = super::poly::mul_expr(const_facs);
        if super::dom::eval_const_f64(&c_e).is_some_and(|v| v > 0.0) {
            let log_c = exact_const_log_ratio(&c_e, base)
                .map(|r| rat_expr(&r))
                .unwrap_or_else(|| Expr::log(c_e, base.clone()));
            exp_terms.push(log_c);
        } else {
            return None;
        }
    }
    Some(super::poly::sum_expr(exp_terms))
}

fn scale_expr(core: Expr, scale: &Rat) -> Expr {
    if scale.is_one() {
        core
    } else {
        Expr::mul(vec![rat_expr(scale), core])
    }
}

fn extract_base_power(base: &Expr, var: &SymbolId, known_pos: &[Expr]) -> Option<(Expr, Rat)> {
    if let Expr::Func(FuncKind::Sqrt, a) = base
        && a.len() == 1
    {
        return Some((a[0].clone(), Rat::new(Int::one(), Int::from_i64(2)).ok()?));
    }
    if let Expr::Pow(b, e) = base
        && let Some(r) = as_rat(e)
        && !r.is_zero()
    {
        if r == Rat::from_i64(-1)
            || (r.is_integer() && r.numer().to_i64().is_some_and(|k| k % 2 != 0))
        {
            return Some((b.as_ref().clone(), r));
        }
        if r.is_integer() && r.numer().to_i64().is_some_and(|k| k != 0 && k % 2 == 0) {
            let inner = if is_known_pos(b, known_pos) {
                b.as_ref().clone()
            } else {
                Expr::func(FuncKind::Abs, vec![b.as_ref().clone()])
            };
            return Some((inner, r));
        }
    }
    if let Some(pair) = const_base_power(base) {
        return Some(pair);
    }
    if base.free_symbols().contains(var)
        && let Ok(Some(p)) = UniPoly::from_expr(base, var)
        && p.degree().is_some_and(|d| d >= 2)
        && let Some(q) = exact_sqrt_unipoly(&p)
    {
        let qe = q.to_expr(var);
        let neg_qe = q.checked_neg().ok().map(|nq| nq.to_expr(var));
        let inner = if is_known_pos(&qe, known_pos) {
            qe
        } else if let Some(nqe) = neg_qe
            && is_known_pos(&nqe, known_pos)
        {
            nqe
        } else {
            Expr::func(FuncKind::Abs, vec![qe])
        };
        return Some((inner, Rat::from_i64(2)));
    }
    None
}

fn const_base_power(base: &Expr) -> Option<(Expr, Rat)> {
    if let Some(r) = as_rat(base)
        && r.is_positive()
        && !r.is_one()
        && let Some((prim, k)) = rational_primitive_base(&r)
        && !k.is_one()
    {
        return Some((rat_expr(&prim), k));
    }
    if base.free_symbols().is_empty()
        && let Ok(Some(s)) = QuadSurd::try_from_expr(base)
        && !s.b().is_zero()
        && s.sign_real().ok() == Some(Ordering::Greater)
    {
        if let Some(root) = denest_quad_surd(&s)
            && root != s
        {
            return Some((root.to_expr(), Rat::from_i64(2)));
        }
        if s.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok() == Some(Ordering::Less)
            && let Ok(inv) = QuadSurd::from_rat(&Rat::one()).checked_div(&s)
            && inv.a().is_integer()
            && inv.b().is_integer()
        {
            return Some((inv.to_expr(), Rat::from_i64(-1)));
        }
    }
    None
}

fn extract_arg_power(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
) -> Option<(Rat, Expr, Rat)> {
    if let Expr::Func(FuncKind::Sqrt, a) = arg
        && a.len() == 1
    {
        return Some((
            Rat::zero(),
            a[0].clone(),
            Rat::new(Int::one(), Int::from_i64(2)).ok()?,
        ));
    }
    if let Expr::Func(FuncKind::Root, a) = arg
        && a.len() == 2
        && let Some(n) = int_from_expr(&a[0]).filter(|&v| v >= 2)
    {
        return Some((
            Rat::zero(),
            a[1].clone(),
            Rat::new(Int::one(), Int::from_i64(n)).ok()?,
        ));
    }
    if let Expr::Pow(b, e) = arg
        && let Some(r) = as_rat(e)
        && !r.is_zero()
    {
        let even = r.is_integer() && r.numer().to_i64().is_some_and(|k| k % 2 == 0);
        let inner = if even && !is_known_pos(b, known_pos) {
            Expr::func(FuncKind::Abs, vec![b.as_ref().clone()])
        } else {
            b.as_ref().clone()
        };
        return Some((Rat::zero(), inner, r));
    }
    extract_poly_arg_power(arg, base, var, known_pos)
}

fn extract_poly_arg_power(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    known_pos: &[Expr],
) -> Option<(Rat, Expr, Rat)> {
    if !arg.free_symbols().contains(var) {
        return None;
    }
    let p = UniPoly::from_expr(arg, var).ok()??;
    if !p.degree().is_some_and(|d| d >= 2) {
        return None;
    }
    let fac = factor_unipoly(&p).ok()?;
    if !fac.content.is_positive() || fac.factors.len() != 1 || fac.factors[0].multiplicity < 2 {
        return None;
    }
    let shift = if fac.content.is_one() {
        Rat::zero()
    } else {
        exact_const_log_ratio(&rat_expr(&fac.content), base)?
    };
    let m = i64::from(fac.factors[0].multiplicity);
    let qe = fac.factors[0].poly.to_expr(var);
    let neg_qe = fac.factors[0]
        .poly
        .checked_neg()
        .ok()
        .map(|nq| nq.to_expr(var));
    let inner = if m % 2 != 0 || is_known_pos(&qe, known_pos) {
        qe
    } else if let Some(nqe) = neg_qe
        && is_known_pos(&nqe, known_pos)
    {
        nqe
    } else {
        Expr::func(FuncKind::Abs, vec![qe])
    };
    Some((shift, inner, Rat::from_i64(m)))
}

pub(super) fn rational_primitive_base(r: &Rat) -> Option<(Rat, Rat)> {
    if !r.is_positive() || r.is_one() {
        return None;
    }
    let (flipped, val) = if *r < Rat::one() {
        (true, r.checked_recip().ok()?)
    } else {
        (false, r.clone())
    };
    let sign = if flipped { -1i64 } else { 1i64 };
    for deg in (2u32..=8).rev() {
        if let Ok(Some(root)) = exact_nth_root_rat(&val, deg) {
            return Some((root, Rat::from_i64(sign * i64::from(deg))));
        }
    }
    Some(if flipped {
        (val, Rat::from_i64(-1))
    } else {
        (val, Rat::one())
    })
}

pub(super) fn log_arg_base(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((a[0].clone(), a[1].clone())),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => {
            Some((a[0].clone(), Expr::constant(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((a[0].clone(), Expr::int(10))),
        _ => None,
    }
}

pub(super) fn scaled_log_expr(expr: &Expr) -> Option<(Rat, Expr, Expr)> {
    if let Some((a, b)) = log_arg_base(expr) {
        return Some((Rat::one(), a, b));
    }
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut c, mut log_part) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = as_rat(f) {
            c = c.checked_mul(&r).ok()?;
        } else if log_part.is_none()
            && let Some(p) = log_arg_base(f)
        {
            log_part = Some(p);
        } else {
            return None;
        }
    }
    let (a, b) = log_part?;
    Some((c, a, b))
}

pub(super) fn exact_const_log_ratio(arg: &Expr, base: &Expr) -> Option<Rat> {
    if !arg.free_symbols().is_empty() || !base.free_symbols().is_empty() {
        return None;
    }
    if let (Some(a), Some(b)) = (as_rat(arg), as_rat(base)) {
        return exact_log(&b, &a).ok().flatten();
    }
    if let (Ok(Some(sa)), Ok(Some(sb))) =
        (QuadSurd::try_from_expr(arg), QuadSurd::try_from_expr(base))
    {
        return exact_surd_log(&sa, &sb);
    }
    if let Expr::Func(FuncKind::Sqrt, a) = arg
        && a.len() == 1
    {
        return exact_const_log_ratio(&a[0], base)?
            .checked_div(&Rat::from_i64(2))
            .ok();
    }
    if let Expr::Func(FuncKind::Sqrt, b) = base
        && b.len() == 1
    {
        return exact_const_log_ratio(arg, &b[0])?
            .checked_mul(&Rat::from_i64(2))
            .ok();
    }
    None
}

pub(super) fn exact_surd_log(arg: &QuadSurd, base: &QuadSurd) -> Option<Rat> {
    let one = QuadSurd::from_rat(&Rat::one());
    if base.sign_real().ok()? != Ordering::Greater
        || *base == one
        || arg.sign_real().ok()? != Ordering::Greater
    {
        return None;
    }
    if *arg == one {
        return Some(Rat::zero());
    }
    for k in 1u32..=6 {
        if base.checked_pow(k).ok().as_ref() == Some(arg) {
            return Some(Rat::from_i64(i64::from(k)));
        }
        if let Ok(inv) = one.checked_div(&base.checked_pow(k).ok()?)
            && &inv == arg
        {
            return Some(Rat::from_i64(-i64::from(k)));
        }
    }
    if let Ok(sq) = arg.checked_mul(arg) {
        for k in [1u32, 3, 5] {
            if base.checked_pow(k).ok().as_ref() == Some(&sq) {
                return Rat::new(Int::from_i64(i64::from(k)), Int::from_i64(2)).ok();
            }
            if let Ok(inv) = one.checked_div(&base.checked_pow(k).ok()?)
                && inv == sq
            {
                return Rat::new(Int::from_i64(-i64::from(k)), Int::from_i64(2)).ok();
            }
        }
    }
    None
}

pub(super) fn expr_same(a: &Expr, b: &Expr, var: &SymbolId) -> bool {
    if a == b {
        return true;
    }
    if let (Some((n1, d1)), Some((n2, d2))) = (extract_rat_poly(a, var), extract_rat_poly(b, var)) {
        return n1.checked_mul(&d2).ok() == n2.checked_mul(&d1).ok();
    }
    false
}
