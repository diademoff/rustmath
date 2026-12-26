//! Shared TCB evaluation, guard checking, and exact-equivalence helpers
//! for `eval_where_v43_verify`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{BaseSet, Domain, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::{
    calc_deriv_equiv, compare_verify, domain_check_const, eval, eval_point_verify, exact_eval,
    trans_const_eq_holds, trig_equiv, trig_equiv_angles,
};

pub(crate) enum ClaimedValues<'a> {
    Single(&'a Expr),
    RootSet(Vec<&'a Expr>),
}

pub(crate) fn flatten_cond_tcb(cond: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let mut raw = Vec::new();
    collect_items_tcb(cond, &mut raw);
    let mut eqs = Vec::new();
    let mut guards = Vec::new();
    for item in raw {
        if matches!(item, Expr::Rel(RelOp::Eq, _, _)) {
            eqs.push(item);
        } else if matches!(item, Expr::Rel(..)) {
            guards.push(item);
        }
    }
    (eqs, guards)
}

fn collect_items_tcb(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::System(items) => items.iter().for_each(|it| collect_items_tcb(it, out)),
        Expr::Rel(op, l, r) => match (l.as_ref(), r.as_ref()) {
            (_, Expr::Rel(op2, mid, hi)) => {
                out.push(Expr::rel(*op, l.as_ref().clone(), mid.as_ref().clone()));
                collect_items_tcb(
                    &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                    out,
                );
            }
            (Expr::Rel(op1, lo, mid), _) => {
                collect_items_tcb(
                    &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                    out,
                );
                out.push(Expr::rel(*op, mid.as_ref().clone(), r.as_ref().clone()));
            }
            _ => out.push(expr.clone()),
        },
        _ => {}
    }
}

pub(crate) fn eval_target_tcb(target: &Expr, env: &BTreeMap<SymbolId, Expr>) -> Option<Expr> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
        && name.as_str() == "tuple_expr"
    {
        let out = map_vec(args, |a| eval_target_tcb(a, env))?;
        return Some(Expr::func_call(name.clone(), 0, out));
    }
    eval_target_expr_tcb(&sub_map_tcb(target, env))
}

pub(crate) fn eval_target_expr_tcb(expr: &Expr) -> Option<Expr> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && matches!(name.as_str(), "compare" | "compare_real")
        && args.len() == 2
    {
        let a = eval_target_expr_tcb(&args[0])?;
        let b = eval_target_expr_tcb(&args[1])?;
        let ord = compare_verify::prove_real_ordering(&a, &b, 0)?;
        let op = match ord {
            Ordering::Less => RelOp::Lt,
            Ordering::Equal => RelOp::Eq,
            Ordering::Greater => RelOp::Gt,
        };
        return Some(Expr::rel(op, a, b));
    }
    if domain_check_const::reject_unsatisfiable_const(expr, BaseSet::Real).is_err() {
        return None;
    }
    let val = eval_const_tcb(expr);
    if domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real).is_err() {
        return None;
    }
    Some(val)
}

pub(crate) fn eval_const_tcb(expr: &Expr) -> Expr {
    let rooted = eval_point_verify::eval_exact_roots(expr, 0);
    let trigged = eval_trig_and_abs_tcb(&rooted, 0);
    if trigged.free_symbols().is_empty()
        && let Some(surd) = exact_eval::constant_expr_value(&trigged)
    {
        return surd.to_expr();
    }
    trigged
}

fn eval_trig_and_abs_tcb(expr: &Expr, depth: usize) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| eval_trig_and_abs_tcb(x, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| eval_trig_and_abs_tcb(x, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            eval_trig_and_abs_tcb(b, next),
            eval_trig_and_abs_tcb(e, next),
        ),
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = eval_trig_and_abs_tcb(&args[0], next);
            if let Some(s) = exact_eval::constant_expr_value(&inner)
                && let Ok(ord) = s.sign_real()
            {
                return if ord.is_lt() {
                    Expr::mul(vec![Expr::int(-1), s.to_expr()])
                } else {
                    s.to_expr()
                };
            }
            Expr::func(FuncKind::Abs, vec![inner])
        }
        Expr::Func(kind, args) if args.len() == 1 => {
            let inner = eval_trig_and_abs_tcb(&args[0], next);
            eval_special_trig_tcb(*kind, &inner).unwrap_or_else(|| Expr::func(*kind, vec![inner]))
        }
        other => other.clone(),
    }
}

fn eval_special_trig_tcb(kind: FuncKind, arg: &Expr) -> Option<Expr> {
    let norm = norm_pi_angle_tcb(arg);
    match kind {
        FuncKind::Sin | FuncKind::Cos => trig_equiv_angles::special_value(kind, &norm),
        FuncKind::Tan => {
            let s = trig_equiv_angles::special_value(FuncKind::Sin, &norm)?;
            let c = trig_equiv_angles::special_value(FuncKind::Cos, &norm)?;
            let (sv, cv) = (
                exact_eval::constant_expr_value(&s)?,
                exact_eval::constant_expr_value(&c)?,
            );
            (!cv.is_zero())
                .then(|| sv.checked_div(&cv).ok().map(|v| v.to_expr()))
                .flatten()
        }
        FuncKind::Cot => {
            let s = trig_equiv_angles::special_value(FuncKind::Sin, &norm)?;
            let c = trig_equiv_angles::special_value(FuncKind::Cos, &norm)?;
            let (sv, cv) = (
                exact_eval::constant_expr_value(&s)?,
                exact_eval::constant_expr_value(&c)?,
            );
            (!sv.is_zero())
                .then(|| cv.checked_div(&sv).ok().map(|v| v.to_expr()))
                .flatten()
        }
        _ => None,
    }
}

fn norm_pi_angle_tcb(arg: &Expr) -> Expr {
    let Some(r) = pi_multiple_rat_tcb(arg) else {
        return arg.clone();
    };
    if r.is_zero() {
        return Expr::int(0);
    }
    if r.is_one() {
        return Expr::constant(MathConst::Pi);
    }
    Expr::mul(vec![rat_to_expr_tcb(&r), Expr::constant(MathConst::Pi)])
}

pub(crate) fn pi_multiple_rat_tcb(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) if i.is_zero() => Some(Rat::zero()),
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Add(xs) => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&pi_multiple_rat_tcb(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut seen = false;
            let mut coeff = Rat::one();
            for x in xs {
                if let Some(sub) = pi_multiple_rat_tcb(x) {
                    if sub.is_zero() {
                        return Some(Rat::zero());
                    }
                    if seen {
                        return None;
                    }
                    seen = true;
                    coeff = coeff.checked_mul(&sub).ok()?;
                } else {
                    coeff = coeff.checked_mul(&exact_eval::constant_rational(x)?).ok()?;
                }
            }
            seen.then_some(coeff)
        }
        _ => None,
    }
}

pub(crate) fn guard_holds_tcb(guard: &Expr, env: &BTreeMap<SymbolId, Expr>) -> Option<bool> {
    let Expr::Rel(op, l, r) = guard else {
        return None;
    };
    let sl = eval_const_tcb(&sub_map_tcb(l, env));
    let sr = eval_const_tcb(&sub_map_tcb(r, env));
    if !sl.free_symbols().is_empty() || !sr.free_symbols().is_empty() {
        return None;
    }
    let ord = match (
        exact_eval::constant_expr_value(&sl),
        exact_eval::constant_expr_value(&sr),
    ) {
        (Some(a), Some(b)) => a.cmp_real(&b).ok()?,
        _ => compare_verify::prove_real_ordering(&sl, &sr, 0)?,
    };
    Some(match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    })
}

pub(crate) fn claimed_matches_vals(claimed: &ClaimedValues<'_>, expected: &[Expr]) -> bool {
    match claimed {
        ClaimedValues::Single(v) => expected.len() == 1 && val_equiv_tcb(&expected[0], v),
        ClaimedValues::RootSet(rs) => {
            rs.len() == expected.len()
                && rs
                    .iter()
                    .all(|r| expected.iter().any(|e| val_equiv_tcb(e, r)))
                && expected
                    .iter()
                    .all(|e| rs.iter().any(|r| val_equiv_tcb(e, r)))
        }
    }
}

pub(crate) fn push_unique_tcb(vals: &mut Vec<Expr>, val: Expr) {
    if !vals.iter().any(|prev| val_equiv_tcb(prev, &val)) {
        vals.push(val);
    }
}

pub(crate) fn val_equiv_tcb(a: &Expr, b: &Expr) -> bool {
    if a == b {
        return true;
    }
    if let (
        Expr::FuncCall {
            name: n1,
            order: 0,
            args: a1,
        },
        Expr::FuncCall {
            name: n2,
            order: 0,
            args: a2,
        },
    ) = (a, b)
        && n1 == n2
        && n1.as_str() == "tuple_expr"
        && a1.len() == a2.len()
    {
        return a1.iter().zip(a2).all(|(x, y)| val_equiv_tcb(x, y));
    }
    if let (Expr::Rel(o1, l1, r1), Expr::Rel(o2, l2, r2)) = (a, b) {
        return o1 == o2 && val_equiv_tcb(l1, l2) && val_equiv_tcb(r1, r2);
    }
    let ra = eval_const_tcb(a);
    let rb = eval_const_tcb(b);
    ra == rb
        || eval::eval_diff_is_zero(&ra, &rb)
        || trig_equiv::equivalent(&ra, &rb)
        || calc_deriv_equiv::equivalent_in_domain(&ra, &rb, &Domain::real())
        || trans_const_eq_holds(&ra, &rb)
}

pub(crate) fn sub_map_tcb(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| sub_map_tcb(x, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| sub_map_tcb(x, map)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_map_tcb(b, map), sub_map_tcb(e, map)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| sub_map_tcb(x, map)).collect()),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|x| sub_map_tcb(x, map)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_map_tcb(l, map), sub_map_tcb(r, map)),
        other => other.clone(),
    }
}

pub(crate) fn rat_to_expr_tcb(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(crate) fn as_small_rat_tcb(expr: &Expr) -> Option<Rat> {
    exact_eval::constant_rational(expr)
}

pub(crate) fn half_rat_tcb(n: i64) -> Option<Rat> {
    Rat::new(Int::from_i64(n), Int::from_i64(2)).ok()
}

pub(crate) fn map_vec<T, U>(xs: &[T], mut f: impl FnMut(&T) -> Option<U>) -> Option<Vec<U>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(f(x)?);
    }
    Some(out)
}

pub(crate) fn quad_surd_const_tcb(expr: &Expr) -> Option<QuadSurd> {
    exact_eval::constant_expr_value(&eval_const_tcb(expr))
}
