//! Model parsing and exponential sub-checks for single outer-logarithm verification.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Bound, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{
    add_scaled_vec, const_base_primes, eval_const_exp_rat, flatten_scaled, prime_vec_pow_expr,
    rat_expr, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::ineq_exp_subst_parse::{PrimeVec, norm_unit_gt_one, poly_of_exp, root_mult};
use super::super::ineq_varbase_verify::{assemble_intervals, flip_op};
use super::super::ineq_verify::holds;
use super::super::interval_scan::{cell_samples, sorted_critical};
use super::super::{exact_eval, rational_eval};
use super::{cert_roots, eval_factored_poly, rat_to_i32, scaled_log, surd_pow_int};

#[derive(Clone, PartialEq, Eq)]
pub(super) enum BaseKind {
    Prime(PrimeVec),
    Surd(QuadSurd),
    TwoRad(QuadSurd),
    Trans(MathConst),
}

pub(super) struct OuterLogModel {
    pub(super) arg: Expr,
    pub(super) eff_op: RelOp,
    pub(super) target: QuadSurd,
}

type VarLog = (Rat, Expr, BaseKind, bool);

pub(super) fn expected_exp_sub(
    op: RelOp,
    lhs: &Expr,
    rhs_e: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs_e.clone()]),
    ]);
    let (mut shared_u, mut unit, mut t_roots) = (None, None, Vec::new());
    let poly_t = poly_of_exp(&diff, var, &mut shared_u, &mut unit)?;
    cert_roots(&poly_t, &mut t_roots)?;
    let (u, unit_vec) = (shared_u?, unit?);
    let t_pos = sorted_critical(
        t_roots
            .into_iter()
            .filter(|r| r.sign_real().ok() == Some(Ordering::Greater))
            .collect(),
    )?;
    expected_exp_rat_roots(op, &poly_t, &t_pos, &u, &unit_vec, var)
        .or_else(|| expected_exp_linear_log(op, &poly_t, &t_pos, &u, &unit_vec, var))
}

fn exp_rat_root_factor(r: &QuadSurd, poly_t: &UniPoly, unit: &PrimeVec) -> Option<(Rat, usize)> {
    if r.b().is_zero() {
        return Some((
            vec_ratio(&rat_prime_vec(r.a())?, unit)?,
            root_mult(poly_t, r.a())?,
        ));
    }
    if !(r.a().is_zero() && r.b().is_positive()) {
        return None;
    }
    let b = r.b();
    let sq = b
        .checked_mul(b)
        .ok()?
        .checked_mul(&Rat::from_int(r.d().clone()))
        .ok()?;
    let fac = UniPoly::from_coeffs(vec![sq.neg_val(), Rat::zero(), Rat::one()]).ok()?;
    let (mut cur, mut m) = (poly_t.clone(), 0usize);
    while m < 6
        && let Ok((q, rem)) = cur.checked_div_rem(&fac)
        && rem.is_zero()
    {
        (cur, m) = (q, m + 1);
    }
    let half = vec_ratio(&rat_prime_vec(&sq)?, unit)?
        .checked_div(&Rat::from_i64(2))
        .ok()?;
    Some((half, m.max(1)))
}

fn expected_exp_rat_roots(
    op: RelOp,
    poly_t: &UniPoly,
    t_pos: &[QuadSurd],
    u: &Expr,
    unit: &PrimeVec,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let lead = if poly_t.leading_coeff()?.is_positive() {
        Rat::one()
    } else {
        Rat::from_i64(-1)
    };
    let (un, ud) = rational_eval::univariate_fraction(u, &Expr::int(0), var)?;
    let (mut factors, mut odd_den) = (vec![UniPoly::constant(lead)], 0usize);
    for r in t_pos {
        let (k, mult) = exp_rat_root_factor(r, poly_t, unit)?;
        let f = un.checked_sub(&ud.checked_scale(&k).ok()?).ok()?;
        for _ in 0..mult {
            factors.push(f.clone());
        }
        odd_den += mult % 2;
    }
    if odd_den % 2 == 1 {
        factors.push(ud.clone());
    }
    let neq = if ud.degree().unwrap_or(0) > 0 {
        vec![ud]
    } else {
        Vec::new()
    };
    eval_factored_poly(op, &factors, &neq)
}

fn map_linear_log_bound(
    b: &Bound,
    neg: bool,
    lin: &(Rat, Rat, Rat),
    unit: &PrimeVec,
) -> Option<Bound> {
    let (c0, inv_m, base_r) = lin;
    let Endpoint::Finite(e) = b.endpoint() else {
        let inf_neg = matches!(b.endpoint(), Endpoint::NegInf) ^ neg;
        return Some(if inf_neg {
            Bound::neg_inf()
        } else {
            Bound::pos_inf()
        });
    };
    let tv = exact_eval::constant_expr_value(e)?;
    let xe = if tv.b().is_zero()
        && let Some(k) = rat_prime_vec(tv.a()).and_then(|v| vec_ratio(&v, unit))
    {
        rat_expr(&k.checked_sub(c0).ok()?.checked_mul(inv_m).ok()?)
    } else {
        let lg = Expr::log(tv.to_expr(), rat_expr(base_r));
        let s = if c0.is_zero() {
            lg
        } else {
            Expr::add(vec![lg, rat_expr(&c0.neg_val())])
        };
        if inv_m.is_one() {
            s
        } else {
            Expr::mul(vec![rat_expr(inv_m), s])
        }
    };
    Some(if b.is_inclusive() {
        Bound::closed(xe)
    } else {
        Bound::open(xe)
    })
}

fn expected_exp_linear_log(
    op: RelOp,
    poly_t: &UniPoly,
    t_pos: &[QuadSurd],
    u: &Expr,
    unit: &PrimeVec,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (base_r, up) = (vec_to_const_rat(unit)?, UniPoly::from_expr(u, var).ok()??);
    if up.degree() != Some(1) {
        return None;
    }
    let (m, c0, inv_m) = (
        up.coeff(1),
        up.coeff(0),
        Rat::one().checked_div(&up.coeff(1)).ok()?,
    );
    let mut all_t = vec![QuadSurd::from_rat(&Rat::zero())];
    all_t.extend_from_slice(t_pos);
    let cell_ok: Vec<bool> = cell_samples(&all_t)?[1..]
        .iter()
        .map(|s| Some(holds(op, poly_t.eval_surd(s).ok()?.sign_real().ok()?)))
        .collect::<Option<_>>()?;
    let t_ivs = assemble_intervals(
        t_pos,
        &cell_ok,
        &vec![holds(op, Ordering::Equal); t_pos.len()],
    )?;
    let neg = m.is_negative();
    let lin = (c0, inv_m, base_r);
    let mut out: Vec<Interval> = t_ivs
        .iter()
        .map(|iv| {
            let (a, b) = if neg {
                (iv.upper(), iv.lower())
            } else {
                (iv.lower(), iv.upper())
            };
            let lo = map_linear_log_bound(a, neg, &lin, unit)?;
            let hi = map_linear_log_bound(b, neg, &lin, unit)?;
            Interval::new(lo, hi).ok()
        })
        .collect::<Option<_>>()?;
    if neg {
        out.reverse();
    }
    Some(out)
}

struct ModelAcc {
    const_sum: Rat,
    const_logs: Vec<(Rat, Expr, BaseKind)>,
    var_log: Option<VarLog>,
}

fn absorb_model_term(scale: Rat, term: Expr, var: &SymbolId, acc: &mut ModelAcc) -> Option<()> {
    if !term.free_symbols().contains(var) {
        if let Some(r) = eval_const_exp_rat(&term, 0) {
            acc.const_sum = acc
                .const_sum
                .checked_add(&scale.checked_mul(&r).ok()?)
                .ok()?;
        } else {
            let (k, arg_c, base_c) = scaled_log(&term)?;
            acc.const_logs
                .push((scale.checked_mul(&k).ok()?, arg_c, parse_base(&base_c)?.0));
        }
        return Some(());
    }
    let (k, arg_v, base_v) = scaled_log(&term)?;
    if base_v.free_symbols().contains(var) {
        return None;
    }
    let ((bk, inc), eff_k) = (parse_base(&base_v)?, scale.checked_mul(&k).ok()?);
    match &mut acc.var_log {
        None => acc.var_log = Some((eff_k, arg_v, bk, inc)),
        Some((ec, ea, eb, _)) if *ea == arg_v => {
            *ec = ec
                .checked_add(&eff_k.checked_mul(&base_ratio(eb, &bk)?).ok()?)
                .ok()?;
        }
        _ => return None,
    }
    Some(())
}

pub(super) fn parse_model(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    allow_simple: bool,
) -> Option<OuterLogModel> {
    let mut terms = Vec::new();
    flatten_scaled(left, &Rat::one(), &mut terms)?;
    flatten_scaled(right, &Rat::from_i64(-1), &mut terms)?;
    let mut acc = ModelAcc {
        const_sum: Rat::zero(),
        const_logs: Vec::new(),
        var_log: None,
    };
    for (scale, term) in terms {
        absorb_model_term(scale, term, var, &mut acc)?;
    }
    let (coeff, arg, base, inc) = acc.var_log?;
    if coeff.is_zero() {
        return None;
    }
    let rhs_exp = acc.const_sum.neg_val().checked_div(&coeff).ok()?;
    let target = eval_target(&base, &rhs_exp, &coeff, &acc.const_logs)?;
    let simple = acc.const_logs.is_empty()
        && target.b().is_zero()
        && (rational_eval::univariate_fraction(&arg, &Expr::int(0), var).is_some()
            || matches!(&arg, Expr::Func(FuncKind::Abs, a) if a.len() == 1 && UniPoly::from_expr(&a[0], var).ok().flatten().is_some()));
    if !allow_simple && simple {
        return None;
    }
    let op1 = if coeff.is_negative() { flip_op(op) } else { op };
    Some(OuterLogModel {
        arg,
        eff_op: if inc { op1 } else { flip_op(op1) },
        target,
    })
}

fn eval_target(
    base: &BaseKind,
    rhs_exp: &Rat,
    coeff: &Rat,
    const_logs: &[(Rat, Expr, BaseKind)],
) -> Option<QuadSurd> {
    let one = QuadSurd::from_rat(&Rat::one());
    let (mut pv_acc, mut surd_acc) = match base {
        BaseKind::Prime(bp) => (scale_vec(bp, rhs_exp)?, one.clone()),
        BaseKind::Surd(s) => (BTreeMap::new(), surd_pow_int(s, rat_to_i32(rhs_exp)?)?),
        BaseKind::TwoRad(sq) => (
            BTreeMap::new(),
            surd_pow_int(sq, rat_to_i32(rhs_exp).filter(|k| k % 2 == 0)? / 2)?,
        ),
        BaseKind::Trans(_) if rhs_exp.is_zero() => (BTreeMap::new(), one.clone()),
        BaseKind::Trans(_) => return None,
    };
    for (k_i, arg_i, bk_i) in const_logs {
        let exp = k_i
            .neg_val()
            .checked_div(coeff)
            .ok()?
            .checked_mul(&base_ratio(base, bk_i)?)
            .ok()?;
        if let Some(vp) = const_base_primes(arg_i) {
            add_scaled_vec(&mut pv_acc, &vp, &exp)?;
        } else if let Some(s) = exact_eval::constant_expr_value(arg_i)
            && s.sign_real().ok() == Some(Ordering::Greater)
        {
            surd_acc = surd_acc
                .checked_mul(&surd_pow_int(&s, rat_to_i32(&exp)?)?)
                .ok()?;
        } else {
            return None;
        }
    }
    let pv_surd = if pv_acc.is_empty() {
        one
    } else if let Some(r) = vec_to_const_rat(&pv_acc) {
        QuadSurd::from_rat(&r)
    } else {
        exact_eval::constant_expr_value(&prime_vec_pow_expr(&pv_acc, &one)?)?
    };
    let total = pv_surd.checked_mul(&surd_acc).ok()?;
    (total.sign_real().ok() == Some(Ordering::Greater)).then_some(total)
}

fn base_ratio(a: &BaseKind, b: &BaseKind) -> Option<Rat> {
    match (a, b) {
        (BaseKind::Prime(pa), BaseKind::Prime(pb)) => vec_ratio(pa, pb),
        (x, y) => (x == y).then(Rat::one),
    }
}

fn parse_base(expr: &Expr) -> Option<(BaseKind, bool)> {
    if let Expr::Const(c @ (MathConst::E | MathConst::Pi)) = expr {
        return Some((BaseKind::Trans(*c), true));
    }
    if let Some(pv) = const_base_primes(expr) {
        let ratio = (!pv.is_empty())
            .then(|| vec_ratio(&pv, &norm_unit_gt_one(&pv)?))
            .flatten()?;
        return (!ratio.is_zero()).then_some((BaseKind::Prime(pv), ratio.is_positive()));
    }
    let one = QuadSurd::from_rat(&Rat::one());
    let (kind, s) = match exact_eval::constant_expr_value(expr) {
        Some(s) if s.sign_real().ok() == Some(Ordering::Greater) => (BaseKind::Surd(s.clone()), s),
        Some(_) => return None,
        None => {
            let sq = parse_two_rad_sq(expr)?;
            (BaseKind::TwoRad(sq.clone()), sq)
        }
    };
    match s.checked_sub(&one).ok()?.sign_real().ok()? {
        Ordering::Equal => None,
        cmp => Some((kind, cmp == Ordering::Greater)),
    }
}

fn accumulate_two_rad_term(scale: Rat, term: &Expr, map: &mut BTreeMap<Int, Rat>) -> Option<()> {
    let (mut coeff, mut rad) = (scale, Rat::one());
    for f in match term {
        Expr::Mul(v) => v.as_slice(),
        o => core::slice::from_ref(o),
    } {
        if let Some(r) = eval_const_exp_rat(f, 0) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, a) = f
            && a.len() == 1
            && let Some(d) = eval_const_exp_rat(&a[0], 0)
            && d.is_positive()
        {
            rad = rad.checked_mul(&d).ok()?;
        } else {
            return None;
        }
    }
    let s = QuadSurd::from_sqrt_rat(&rad).ok()?;
    let (eff, dk) = (
        coeff
            .checked_mul(if s.b().is_zero() { s.a() } else { s.b() })
            .ok()?,
        if s.b().is_zero() {
            Int::one()
        } else {
            s.d().clone()
        },
    );
    let e = map.entry(dk).or_insert_with(Rat::zero);
    *e = e.checked_add(&eff).ok()?;
    Some(())
}

fn parse_two_rad_sq(expr: &Expr) -> Option<QuadSurd> {
    let (mut raw, mut map): (Vec<_>, BTreeMap<Int, Rat>) = (Vec::new(), BTreeMap::new());
    flatten_scaled(expr, &Rat::one(), &mut raw)?;
    for (scale, term) in raw {
        accumulate_two_rad_term(scale, &term, &mut map)?;
    }
    map.retain(|_, v| !v.is_zero());
    let items: Vec<(Int, Rat)> = map.into_iter().collect();
    let [(d1, c1), (d2, c2)] = items.as_slice() else {
        return None;
    };
    if d1.is_one() || d2.is_one() {
        return None;
    }
    let s1 = c1
        .checked_mul(c1)
        .ok()?
        .checked_mul(&Rat::from_int(d1.clone()))
        .ok()?;
    let s2 = c2
        .checked_mul(c2)
        .ok()?
        .checked_mul(&Rat::from_int(d2.clone()))
        .ok()?;
    let pos = (c1.is_positive() && (c2.is_positive() || s1 > s2)) || (c2.is_positive() && s2 > s1);
    if !pos {
        return None;
    }
    let mid = Rat::from_i64(2)
        .checked_mul(c1)
        .ok()?
        .checked_mul(c2)
        .ok()?;
    QuadSurd::new(s1.checked_add(&s2).ok()?, mid, d1.checked_mul(d2).ok()?).ok()
}
