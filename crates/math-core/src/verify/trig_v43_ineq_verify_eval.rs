//! Pure exact TCB utilities: `pi`-linear angle parsing, exact special-angle
//! folding, and constant comparison (zero floats).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{BaseSet, Domain, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::Rat;

use super::super::{
    compare_verify, eval, exact_eval, rat_interval, trans_const_eq_holds, trig_equiv,
    trig_equiv_angles, trig_equiv_inv, trig_equiv_radicals,
};

/// Exact period representation (`r * pi` or rational `r`, with `r > 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PeriodKind {
    Pi(Rat),
    Rat(Rat),
}

/// Pure TCB linear angle `slope * var + shift`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AngleLin {
    pub(super) slope: PeriodKind,
    pub(super) shift: Expr,
}

pub(super) fn is_circ(k: FuncKind) -> bool {
    matches!(
        k,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    )
}

pub(super) fn is_inv_trig(k: FuncKind) -> bool {
    matches!(
        k,
        FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot
    )
}

pub(super) fn any_node(e: &Expr, pred: &impl Fn(&Expr) -> bool) -> bool {
    pred(e) || e.any_child(|c| any_node(c, pred))
}

pub(super) fn has_trig_or_inv(e: &Expr) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Func(k, _) if is_circ(*k) || is_inv_trig(*k)),
    )
}

pub(super) fn has_var_trig(e: &Expr, var: &SymbolId) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Func(k, a) if is_circ(*k) && a.iter().any(|c| c.free_symbols().contains(var))),
    )
}

pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(super) fn holds_ord(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
    }
}

pub(super) fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, out)),
        other => out.push(other),
    }
}

pub(super) fn flatten_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

pub(super) fn rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::Const(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::Const(MathConst::Pi)])
    }
}

pub(super) fn period_expr(p: &PeriodKind) -> Expr {
    match p {
        PeriodKind::Pi(r) => pi_expr(r),
        PeriodKind::Rat(r) => rat_expr(r),
    }
}

pub(super) fn lcm_rat(a: &Rat, b: &Rat) -> Option<Rat> {
    let (na, da, nb, db) = (a.numer().abs(), a.denom(), b.numer().abs(), b.denom());
    if na.is_zero() || nb.is_zero() {
        return None;
    }
    let num = na
        .checked_div_euclid(&na.gcd(&nb))
        .ok()?
        .checked_mul(&nb)
        .ok()?;
    Rat::new(num, da.gcd(&db)).ok()
}

pub(super) fn lcm_period(a: &PeriodKind, b: &PeriodKind) -> Option<PeriodKind> {
    match (a, b) {
        (PeriodKind::Pi(x), PeriodKind::Pi(y)) => lcm_rat(x, y).map(PeriodKind::Pi),
        (PeriodKind::Rat(x), PeriodKind::Rat(y)) => lcm_rat(x, y).map(PeriodKind::Rat),
        _ => None,
    }
}

/// Extracts exact rational multiple `r` when `expr == r * pi` (supports nested Add/Mul).
pub(super) fn pi_multiple_deep(expr: &Expr, depth: usize) -> Option<Rat> {
    if depth > 24 || !expr.free_symbols().is_empty() {
        return None;
    }
    if matches!(expr, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    if exact_eval::constant_rational(expr).is_some_and(|r| r.is_zero()) {
        return Some(Rat::zero());
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |acc, x| {
            acc.checked_add(&pi_multiple_deep(x, depth + 1)?).ok()
        }),
        Expr::Mul(xs) => {
            let (mut coeff, mut pi_seen) = (Rat::one(), false);
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if !pi_seen && let Some(p) = pi_multiple_deep(x, depth + 1) {
                    pi_seen = true;
                    coeff = coeff.checked_mul(&p).ok()?;
                } else {
                    return None;
                }
            }
            (pi_seen || coeff.is_zero()).then_some(coeff)
        }
        _ => None,
    }
}

pub(super) fn parse_period(expr: &Expr) -> Option<PeriodKind> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    if let Some(p) = pi_multiple_deep(expr, 0)
        && p.is_positive()
    {
        return Some(PeriodKind::Pi(p));
    }
    let r = exact_eval::constant_rational(expr)?;
    r.is_positive().then_some(PeriodKind::Rat(r))
}

/// Pure TCB linear angle extraction `u = (k or k*pi)*var + shift`.
pub(super) fn linear_angle(expr: &Expr, var: &SymbolId) -> Option<AngleLin> {
    let (kr, kp, sh) = lin_parts(expr, var, 0)?;
    let slope = match (!kr.is_zero(), !kp.is_zero()) {
        (true, false) => PeriodKind::Rat(kr),
        (false, true) => PeriodKind::Pi(kp),
        _ => return None,
    };
    Some(AngleLin { slope, shift: sh })
}

fn lin_parts(expr: &Expr, var: &SymbolId, depth: usize) -> Option<(Rat, Rat, Expr)> {
    if depth > 24 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return Some((Rat::zero(), Rat::zero(), expr.clone()));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), Rat::zero(), Expr::int(0))),
        Expr::Add(xs) => lin_parts_add(xs, var, depth + 1),
        Expr::Mul(xs) => lin_parts_mul(xs, var, depth + 1),
        _ => None,
    }
}

fn lin_parts_add(xs: &[Expr], var: &SymbolId, depth: usize) -> Option<(Rat, Rat, Expr)> {
    let (mut kr, mut kp, mut sh) = (Rat::zero(), Rat::zero(), Vec::new());
    for x in xs {
        let (xr, xp, xs_e) = lin_parts(x, var, depth)?;
        kr = kr.checked_add(&xr).ok()?;
        kp = kp.checked_add(&xp).ok()?;
        if xs_e != Expr::int(0) {
            sh.push(xs_e);
        }
    }
    let shift = match sh.len() {
        0 => Expr::int(0),
        1 => sh.remove(0),
        _ => Expr::add(sh),
    };
    Some((kr, kp, shift))
}

fn lin_parts_mul(xs: &[Expr], var: &SymbolId, depth: usize) -> Option<(Rat, Rat, Expr)> {
    let (mut c_r, mut c_pi, mut var_part) = (Rat::one(), false, None);
    for x in xs {
        if !x.free_symbols().contains(var) {
            if let Some(r) = exact_eval::constant_rational(x) {
                c_r = c_r.checked_mul(&r).ok()?;
            } else if !c_pi && let Some(p) = pi_multiple_deep(x, 0) {
                c_pi = true;
                c_r = c_r.checked_mul(&p).ok()?;
            } else {
                return None;
            }
        } else if var_part.is_none() {
            var_part = Some(lin_parts(x, var, depth)?);
        } else {
            return None;
        }
    }
    let (vr, vp, vs) = var_part?;
    if c_pi && !vp.is_zero() {
        return None;
    }
    let (nr, np) = if c_pi {
        (Rat::zero(), vr.checked_mul(&c_r).ok()?)
    } else {
        (vr.checked_mul(&c_r).ok()?, vp.checked_mul(&c_r).ok()?)
    };
    let scale = if c_pi { pi_expr(&c_r) } else { rat_expr(&c_r) };
    let ns = if vs == Expr::int(0) {
        Expr::int(0)
    } else {
        Expr::mul(vec![scale, vs])
    };
    Some((nr, np, ns))
}

/// Pure TCB exact special-angle / inverse-trig value (supports all 6 circular + 4 inverse).
pub(super) fn tcb_special_trig(k: FuncKind, arg: &Expr) -> Option<Expr> {
    if let Some(v) = trig_equiv_inv::exact_inv_composition(k, arg) {
        return Some(v);
    }
    if is_inv_trig(k) {
        return trig_equiv_angles::special_value(k, arg);
    }
    if !is_circ(k) {
        return None;
    }
    let pa = pi_expr(&pi_multiple_deep(arg, 0)?);
    match k {
        FuncKind::Sin | FuncKind::Cos => trig_equiv_angles::special_value(k, &pa),
        FuncKind::Tan => ratio_const(
            trig_equiv_angles::special_value(FuncKind::Sin, &pa)?,
            trig_equiv_angles::special_value(FuncKind::Cos, &pa)?,
        ),
        FuncKind::Cot => ratio_const(
            trig_equiv_angles::special_value(FuncKind::Cos, &pa)?,
            trig_equiv_angles::special_value(FuncKind::Sin, &pa)?,
        ),
        FuncKind::Sec => ratio_const(
            Expr::int(1),
            trig_equiv_angles::special_value(FuncKind::Cos, &pa)?,
        ),
        FuncKind::Csc => ratio_const(
            Expr::int(1),
            trig_equiv_angles::special_value(FuncKind::Sin, &pa)?,
        ),
        _ => None,
    }
}

fn ratio_const(num: Expr, den: Expr) -> Option<Expr> {
    if eval::constant_value(&den).is_some_and(|v| v.is_zero()) {
        return None;
    }
    if let (Some(nv), Some(dv)) = (eval::constant_value(&num), eval::constant_value(&den))
        && let Ok(q) = nv.checked_div(&dv)
    {
        return Some(q.to_expr());
    }
    Some(Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]))
}

/// Pure TCB closed-expression simplifier (special angles, `inv_trig`, `abs`).
pub(super) fn simplify_const(expr: &Expr, d: usize) -> Expr {
    if d > 24 {
        return expr.clone();
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| simplify_const(x, d + 1)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| simplify_const(x, d + 1)).collect()),
        Expr::Pow(b, e) => Expr::pow(simplify_const(b, d + 1), simplify_const(e, d + 1)),
        Expr::Func(k, args) => {
            let sa: Vec<Expr> = args.iter().map(|a| simplify_const(a, d + 1)).collect();
            if let [arg] = sa.as_slice() {
                if let Some(v) = tcb_special_trig(*k, arg) {
                    return v;
                }
                if *k == FuncKind::Sqrt
                    && let Some(v) = exact_eval::constant_expr_value(arg)
                {
                    if v.is_zero() {
                        return Expr::int(0);
                    }
                    if v.b().is_zero()
                        && v.a().is_positive()
                        && let Some(r) = super::super::exact_nth_root_rat(v.a(), 2)
                    {
                        return rat_expr(&r);
                    }
                }
                if *k == FuncKind::Abs
                    && let Some((lo, hi)) = rat_interval::rat_interval(arg, 0)
                {
                    if !lo.is_negative() {
                        return arg.clone();
                    }
                    if hi.is_negative() {
                        return Expr::mul(vec![Expr::int(-1), arg.clone()]);
                    }
                }
            }
            Expr::func(*k, sa)
        }
        other => other.clone(),
    }
}

pub(super) fn const_eq(a: &Expr, b: &Expr) -> bool {
    if a == b || eval::eval_diff_is_zero(a, b) {
        return true;
    }
    let (sa, sb) = (simplify_const(a, 0), simplify_const(b, 0));
    sa == sb
        || eval::eval_diff_is_zero(&sa, &sb)
        || trig_equiv::equivalent(&sa, &sb)
        || trig_equiv_radicals::equivalent_with_radicals(&sa, &sb, &Domain::real(), BaseSet::Real)
        || trans_const_eq_holds(&sa, &sb)
}

pub(super) fn cmp_const_real(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if const_eq(lhs, rhs) {
        return Some(Ordering::Equal);
    }
    if let Some(ord) = compare_verify::prove_real_ordering(lhs, rhs, 0) {
        return Some(ord);
    }
    let (sl, sr) = (simplify_const(lhs, 0), simplify_const(rhs, 0));
    let diff = Expr::add(vec![sl, Expr::mul(vec![Expr::int(-1), sr])]);
    let (lo, hi) = rat_interval::rat_interval(&diff, 0)?;
    if lo.is_positive() {
        Some(Ordering::Greater)
    } else if hi.is_negative() {
        Some(Ordering::Less)
    } else {
        None
    }
}

pub(super) fn pow_rat_u32(base: &Rat, exp: u32) -> Option<Rat> {
    if exp == 0 {
        return Some(Rat::one());
    }
    if base.is_zero() {
        return Some(Rat::zero());
    }
    let num = base.numer().checked_pow(exp).ok()?;
    let den = base.denom().checked_pow(exp).ok()?;
    Rat::new(num, den).ok()
}
