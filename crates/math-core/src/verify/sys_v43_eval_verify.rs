//! Pure TCB substitution, exact real equality/ordering, and intrinsic domain
//! guard validation for `sys_v43_trans_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BaseSet, Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::Rat;

use super::super::compare_verify::prove_real_ordering;
use super::super::domain_check::collect_required;
use super::super::exp_subst_eval::{const_base_primes, rat_prime_vec, vec_ratio};
use super::super::{exact_eval, exact_log_sum_sign, exact_nth_root_rat, trans_const_eq_holds};
use super::match_v::simplify_const_trans;

pub(super) type Tuple = BTreeMap<SymbolId, Expr>;

pub(super) fn sub_map(expr: &Expr, bindings: &Tuple) -> Expr {
    match expr {
        Expr::Symbol(s) => bindings.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| sub_map(x, bindings)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| sub_map(x, bindings)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_map(b, bindings), sub_map(e, bindings)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(|a| sub_map(a, bindings)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_map(l, bindings), sub_map(r, bindings)),
        Expr::System(items) => Expr::system(items.iter().map(|x| sub_map(x, bindings)).collect()),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|a| sub_map(a, bindings)).collect(),
        ),
        _ => expr.clone(),
    }
}

pub(super) fn sub_one(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    sub_map(expr, &BTreeMap::from([(var.clone(), val.clone())]))
}

pub(super) fn diff_expr(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])])
}

pub(super) fn rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn rat_log_tcb(val: &Rat, base: &Rat) -> Option<Rat> {
    let pv = rat_prime_vec(val)?;
    let bv = rat_prime_vec(base)?;
    vec_ratio(&pv, &bv)
}

pub(super) fn pow_rat_expr_tcb(base: &Rat, exp: &Rat) -> Option<Expr> {
    if !base.is_positive() {
        return None;
    }
    if exp.is_integer() {
        let ei = i32::try_from(exp.numer().to_i64()?).ok()?;
        if (-12..=12).contains(&ei) {
            return Some(rat_expr(&base.checked_pow(ei).ok()?));
        }
    }
    let den = u32::try_from(exp.denom().to_i64()?).ok()?;
    let num = i32::try_from(exp.numer().to_i64()?).ok()?;
    if (2..=12).contains(&den)
        && (-12..=12).contains(&num)
        && let Some(root) = exact_nth_root_rat(base, den)
    {
        return Some(rat_expr(&root.checked_pow(num).ok()?));
    }
    Some(Expr::pow(rat_expr(base), rat_expr(exp)))
}

pub(super) fn eq_holds(l: &Expr, r: &Expr) -> bool {
    let nl = simplify_const_trans(l, 0);
    let nr = simplify_const_trans(r, 0);
    trans_const_eq_holds(&nl, &nr)
}

pub(super) fn cmp_real_exact(l: &Expr, r: &Expr) -> Option<Ordering> {
    let nl = simplify_const_trans(l, 0);
    let nr = simplify_const_trans(r, 0);
    if trans_const_eq_holds(&nl, &nr) {
        return Some(Ordering::Equal);
    }
    if let Some(ord) = prove_real_ordering(&nl, &nr, 0) {
        return Some(ord);
    }
    if let Some(ord) = exact_log_sum_sign(&diff_expr(&nl, &nr)) {
        return Some(ord);
    }
    cmp_log_or_pow(&nl, &nr)
}

fn cmp_log_or_pow(l: &Expr, r: &Expr) -> Option<Ordering> {
    if let (Some((a, b)), Some(rv)) = (log_const_parts(l), exact_eval::constant_rational(r)) {
        return cmp_log_vs_rat(&a, &b, &rv);
    }
    if let (Some(lv), Some((a, b))) = (exact_eval::constant_rational(l), log_const_parts(r)) {
        return cmp_log_vs_rat(&a, &b, &lv).map(Ordering::reverse);
    }
    if let (Some((a, p, q)), Some((b, u, v))) = (pos_pow_parts(l), pos_pow_parts(r)) {
        return Some(
            a.checked_pow(p.checked_mul(v)?)
                .ok()?
                .cmp(&b.checked_pow(u.checked_mul(q)?).ok()?),
        );
    }
    None
}

fn log_const_parts(e: &Expr) -> Option<(Rat, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let (a, b) = (
                exact_eval::constant_rational(&xs[0])?,
                exact_eval::constant_rational(&xs[1])?,
            );
            (a.is_positive() && b.is_positive() && !b.is_one()).then_some((a, b))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            let a = exact_eval::constant_rational(&xs[0])?;
            a.is_positive().then_some((a, Rat::from_i64(10)))
        }
        _ => None,
    }
}

fn cmp_log_vs_rat(arg: &Rat, base: &Rat, rhs: &Rat) -> Option<Ordering> {
    let (p, q) = (
        i32::try_from(rhs.numer().to_i64()?).ok()?,
        i32::try_from(rhs.denom().to_i64()?).ok()?,
    );
    if q <= 0 || p.abs() > 24 || q > 24 {
        return None;
    }
    let ord = arg.checked_pow(q).ok()?.cmp(&base.checked_pow(p).ok()?);
    Some(if *base > Rat::one() {
        ord
    } else {
        ord.reverse()
    })
}

fn pos_pow_parts(e: &Expr) -> Option<(Rat, i32, i32)> {
    if let Some(r) = exact_eval::constant_rational(e) {
        return r.is_positive().then_some((r, 1, 1));
    }
    match e {
        Expr::Pow(b, exp) => {
            let (br, er) = (
                exact_eval::constant_rational(b)?,
                exact_eval::constant_rational(exp)?,
            );
            let (p, q) = (
                i32::try_from(er.numer().to_i64()?).ok()?,
                i32::try_from(er.denom().to_i64()?).ok()?,
            );
            (br.is_positive() && q > 0 && p.abs() <= 16 && q <= 16).then_some((br, p, q))
        }
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => {
            let br = exact_eval::constant_rational(&xs[0])?;
            br.is_positive().then_some((br, 1, 2))
        }
        Expr::Func(FuncKind::Root, xs) if xs.len() == 2 => {
            let q = i32::try_from(exact_eval::constant_rational(&xs[0])?.numer().to_i64()?).ok()?;
            let br = exact_eval::constant_rational(&xs[1])?;
            (br.is_positive() && (2..=12).contains(&q)).then_some((br, 1, q))
        }
        _ => None,
    }
}

pub(super) fn rel_holds(op: RelOp, l: &Expr, r: &Expr) -> bool {
    match op {
        RelOp::Eq => eq_holds(l, r),
        RelOp::Neq => {
            !eq_holds(l, r)
                && matches!(
                    cmp_real_exact(l, r),
                    Some(Ordering::Less | Ordering::Greater)
                )
        }
        RelOp::Lt => cmp_real_exact(l, r) == Some(Ordering::Less),
        RelOp::Le => matches!(cmp_real_exact(l, r), Some(Ordering::Less | Ordering::Equal)),
        RelOp::Gt => cmp_real_exact(l, r) == Some(Ordering::Greater),
        RelOp::Ge => matches!(
            cmp_real_exact(l, r),
            Some(Ordering::Greater | Ordering::Equal)
        ),
    }
}

/// Checks ALL relations in `rels` AND every intrinsic domain guard derived directly
/// from `problem` via `domain_check::collect_required`.
pub(super) fn tuple_valid(problem: &Expr, rels: &[Expr], tuple: &Tuple) -> bool {
    let mut guards = BTreeSet::new();
    collect_required(problem, BaseSet::Real, &mut guards);
    for c in &guards {
        let (op, expr) = match c {
            Constraint::Positive(e) => (RelOp::Gt, e),
            Constraint::NonNegative(e) => (RelOp::Ge, e),
            Constraint::NonZero(e) => (RelOp::Neq, e),
            Constraint::Negative(e) => (RelOp::Lt, e),
            Constraint::Zero(e) => (RelOp::Eq, e),
        };
        if !rel_holds(op, &sub_map(expr, tuple), &Expr::int(0)) {
            return false;
        }
    }
    for rel in rels {
        let Expr::Rel(op, l, r) = rel else { continue };
        if !rel_holds(*op, &sub_map(l, tuple), &sub_map(r, tuple)) {
            return false;
        }
    }
    true
}

pub(super) fn real_vars_tcb(rels: &[Expr]) -> Vec<SymbolId> {
    let mut syms = BTreeSet::new();
    rels.iter().for_each(|r| collect_syms(r, &mut syms));
    syms.into_iter().collect()
}

fn collect_syms(e: &Expr, out: &mut BTreeSet<SymbolId>) {
    match e {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::FuncCall { args, .. } => args.iter().for_each(|a| collect_syms(a, out)),
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let mut inner = BTreeSet::new();
            collect_syms(body, &mut inner);
            inner.remove(var);
            out.extend(inner);
            collect_syms(lower, out);
            collect_syms(upper, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_syms(x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_syms(a, out);
            collect_syms(b, out);
        }
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E | _) => {}
        _ => {}
    }
}

pub(super) fn cancel_pow_log_tcb(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(b, e) => {
            let (nb, ne) = (cancel_pow_log_tcb(b), cancel_pow_log_tcb(e));
            try_cancel_tcb(&nb, &ne).unwrap_or_else(|| Expr::pow(nb, ne))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(cancel_pow_log_tcb).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(cancel_pow_log_tcb).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(cancel_pow_log_tcb).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, cancel_pow_log_tcb(l), cancel_pow_log_tcb(r)),
        _ => expr.clone(),
    }
}

fn try_cancel_tcb(base: &Expr, exp: &Expr) -> Option<Expr> {
    let bpv = const_base_primes(base)?;
    let terms = match exp {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut factors, mut changed) = (Vec::new(), false);
    for t in terms {
        if let Some((coeff, arg, lb)) = extract_prod_log_tcb(t)
            && let Some(lpv) = const_base_primes(&lb)
            && let Some(ratio) = vec_ratio(&bpv, &lpv)
        {
            changed = true;
            let p = if ratio.is_one() {
                coeff
            } else {
                Expr::mul(vec![rat_expr(&ratio), coeff])
            };
            factors.push(Expr::pow(arg, p));
        } else {
            factors.push(Expr::pow(base.clone(), t.clone()));
        }
    }
    changed.then(|| {
        if factors.len() == 1 {
            factors.remove(0)
        } else {
            Expr::mul(factors)
        }
    })
}

fn extract_prod_log_tcb(term: &Expr) -> Option<(Expr, Expr, Expr)> {
    match term {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            Some((Expr::int(1), xs[0].clone(), xs[1].clone()))
        }
        Expr::Mul(xs) => {
            let (mut rest, mut found) = (Vec::new(), None);
            for x in xs {
                if found.is_none()
                    && let Expr::Func(FuncKind::Log, a) = x
                    && a.len() == 2
                {
                    found = Some((a[0].clone(), a[1].clone()));
                } else {
                    rest.push(x.clone());
                }
            }
            let (arg, base) = found?;
            let coeff = match rest.len() {
                0 => Expr::int(1),
                1 => rest.remove(0),
                _ => Expr::mul(rest),
            };
            Some((coeff, arg, base))
        }
        _ => None,
    }
}
