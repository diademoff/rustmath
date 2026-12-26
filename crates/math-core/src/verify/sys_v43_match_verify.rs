//! Sound closed-constant simplification, equation-row equivalence, and exact
//! tuple/root set matching for `sys_v43_trans_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::super::tcb_gates_v3::nonlinear_tuple_gate_ok;
use super::super::{eval, exact_eval};
use super::eval_v::{Tuple, cmp_real_exact, diff_expr, eq_holds, rat_expr, rat_log_tcb};

/// Applies sound closed-constant identities (`b^(k*log_b2(a))`, `log_b2(b^r)`, exact `abs`).
pub(super) fn simplify_const_trans(expr: &Expr, depth: usize) -> Expr {
    if depth > 24 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| simplify_const_trans(x, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| simplify_const_trans(x, next)).collect()),
        Expr::Pow(b, e) => {
            let (nb, ne) = (simplify_const_trans(b, next), simplify_const_trans(e, next));
            simplify_pow_log(&nb, &ne).unwrap_or_else(|| Expr::pow(nb, ne))
        }
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let (na, nb) = (
                simplify_const_trans(&xs[0], next),
                simplify_const_trans(&xs[1], next),
            );
            simplify_log_pow(&na, &nb).unwrap_or_else(|| Expr::log(na, nb))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            let na = simplify_const_trans(&xs[0], next);
            simplify_log_pow(&na, &Expr::int(10)).unwrap_or_else(|| Expr::log10(na))
        }
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => {
            let na = simplify_const_trans(&xs[0], next);
            match cmp_real_exact(&na, &Expr::int(0)) {
                Some(Ordering::Greater | Ordering::Equal) => na,
                Some(Ordering::Less) => Expr::mul(vec![Expr::int(-1), na]),
                None => Expr::func(FuncKind::Abs, vec![na]),
            }
        }
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|a| simplify_const_trans(a, next)).collect(),
        ),
        _ => expr.clone(),
    }
}

fn simplify_pow_log(base: &Expr, exp: &Expr) -> Option<Expr> {
    let br = exact_eval::constant_rational(base)?;
    if !br.is_positive() || br.is_one() {
        return None;
    }
    let terms = match exp {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut factors, mut changed) = (Vec::new(), false);
    for t in terms {
        if let Some((coeff, arg, lb)) = extract_log_term(t)
            && let Some(lbr) = exact_eval::constant_rational(&lb)
            && let Some(ratio) = rat_log_tcb(&br, &lbr)
        {
            let p = coeff.checked_mul(&ratio).ok()?;
            changed = true;
            factors.push(if p.is_one() {
                arg
            } else {
                Expr::pow(arg, rat_expr(&p))
            });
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

fn simplify_log_pow(arg: &Expr, base: &Expr) -> Option<Expr> {
    let br = exact_eval::constant_rational(base)?;
    if !br.is_positive() || br.is_one() {
        return None;
    }
    if let Some(ar) = exact_eval::constant_rational(arg)
        && let Some(r) = rat_log_tcb(&ar, &br)
    {
        return Some(rat_expr(&r));
    }
    if let Expr::Pow(ib, ie) = arg {
        if let Some(ibr) = exact_eval::constant_rational(ib)
            && let Some(ratio) = rat_log_tcb(&ibr, &br)
        {
            return Some(Expr::mul(vec![rat_expr(&ratio), ie.as_ref().clone()]));
        }
        if cmp_real_exact(ib, &Expr::int(0)) == Some(Ordering::Greater)
            && let Some(inner) = simplify_log_pow(ib, base)
        {
            return Some(Expr::mul(vec![ie.as_ref().clone(), inner]));
        }
    }
    if let Expr::Func(FuncKind::Sqrt, xs) = arg
        && xs.len() == 1
        && let Some(inner) = simplify_log_pow(&xs[0], base)
    {
        return Some(Expr::mul(vec![Expr::rat(1, 2), inner]));
    }
    None
}

fn extract_log_term(term: &Expr) -> Option<(Rat, Expr, Expr)> {
    match term {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            Some((Rat::one(), xs[0].clone(), xs[1].clone()))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            Some((Rat::one(), xs[0].clone(), Expr::int(10)))
        }
        Expr::Mul(xs) => {
            let (mut coeff, mut found) = (Rat::one(), None);
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if found.is_none() {
                    let (c, a, b) = extract_log_term(x)?;
                    coeff = coeff.checked_mul(&c).ok()?;
                    found = Some((a, b));
                } else {
                    return None;
                }
            }
            let (a, b) = found?;
            Some((coeff, a, b))
        }
        _ => None,
    }
}

pub(super) fn eq_rows_equiv(a: &Expr, b: &Expr) -> bool {
    let (Expr::Rel(RelOp::Eq, al, ar), Expr::Rel(RelOp::Eq, bl, br)) = (a, b) else {
        return false;
    };
    let da = diff_expr(al, ar);
    let db = diff_expr(bl, br);
    if eval::eval_diff_is_zero(&da, &db)
        || eval::eval_diff_is_zero(&da, &Expr::mul(vec![Expr::int(-1), db.clone()]))
    {
        return true;
    }
    let (Ok(Some(pa)), Ok(Some(pb))) = (MultiPoly::from_expr(&da), MultiPoly::from_expr(&db))
    else {
        return false;
    };
    if pa.is_zero() || pb.is_zero() {
        return false;
    }
    let Some((m0, ca)) = pa.terms().iter().next() else {
        return false;
    };
    let Some(cb) = pb.terms().get(m0) else {
        return false;
    };
    let Ok(scale) = cb.checked_div(ca) else {
        return false;
    };
    !scale.is_zero() && pa.checked_scale(&scale).is_ok_and(|s| s == pb)
}

pub(super) fn extract_answer_tuples(ans: &Answer, vars: &[SymbolId]) -> Option<Vec<Tuple>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if vars.len() == 1 => Some(
            roots
                .iter()
                .map(|r| BTreeMap::from([(vars[0].clone(), r.expr.clone())]))
                .collect(),
        ),
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        } if free_vars.is_empty() => {
            let mut t = Tuple::new();
            for v in vars {
                t.insert(v.clone(), assignments.get(v)?.clone());
            }
            Some(vec![t])
        }
        Answer::SolutionTuples {
            vars: avars,
            tuples,
            completeness: Completeness::Complete,
        } if avars.len() == vars.len() && vars.iter().all(|v| avars.contains(v)) => {
            Some(tuples.clone())
        }
        _ => None,
    }
}

/// Verifies `ctx.answer` matches `expected` tuples exactly (soundness + completeness + no dups).
pub(super) fn verify_expected_tuples(
    ctx: &VerificationContext<'_>,
    vars: &[SymbolId],
    expected_raw: Vec<Tuple>,
) -> bool {
    let expected = dedup_tcb_tuples(expected_raw, vars);
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        Some(Answer::SolutionTuples {
            vars: avars,
            tuples,
            completeness: Completeness::Complete,
        }) if avars == vars && tuples.len() == expected.len() && !tuples.is_empty() => {
            let mut seen: Vec<&Tuple> = Vec::new();
            for t in tuples {
                let keys_ok = t.len() == vars.len() && vars.iter().all(|v| t.contains_key(v));
                let has_sym = t.values().any(|v| !v.free_symbols().is_empty());
                let dup = seen.iter().any(|p| tuples_eq(p, t, vars));
                if !nonlinear_tuple_gate_ok(vars.len(), tuples.len(), keys_ok, has_sym, dup) {
                    return false;
                }
                seen.push(t);
            }
            let mut used = vec![false; expected.len()];
            tuples.iter().all(|t| {
                expected
                    .iter()
                    .enumerate()
                    .position(|(i, e)| !used[i] && tuples_eq(t, e, vars))
                    .is_some_and(|i| {
                        used[i] = true;
                        true
                    })
            })
        }
        _ => false,
    }
}

/// Verifies `ctx.answer` matches `expected` 1-var roots exactly.
pub(super) fn verify_expected_roots(
    ctx: &VerificationContext<'_>,
    expected_raw: Vec<Expr>,
) -> bool {
    let mut expected: Vec<Expr> = Vec::new();
    for r in expected_raw {
        if r.free_symbols().is_empty() && !expected.iter().any(|p| eq_holds(p, &r)) {
            expected.push(r);
        }
    }
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if roots.len() == expected.len() && !roots.is_empty() => {
            if roots
                .iter()
                .any(|r| r.multiplicity != 1 || !r.expr.free_symbols().is_empty())
            {
                return false;
            }
            let mut used = vec![false; expected.len()];
            roots.iter().all(|r| {
                expected
                    .iter()
                    .enumerate()
                    .position(|(i, e)| !used[i] && eq_holds(&r.expr, e))
                    .is_some_and(|i| {
                        used[i] = true;
                        true
                    })
            })
        }
        _ => false,
    }
}

fn dedup_tcb_tuples(raw: Vec<Tuple>, vars: &[SymbolId]) -> Vec<Tuple> {
    let mut out: Vec<Tuple> = Vec::new();
    for t in raw {
        if t.len() == vars.len()
            && vars.iter().all(|v| t.contains_key(v))
            && !out.iter().any(|p| tuples_eq(p, &t, vars))
        {
            out.push(t);
        }
    }
    out
}

pub(super) fn tuples_eq(a: &Tuple, b: &Tuple, vars: &[SymbolId]) -> bool {
    vars.iter()
        .all(|v| a.get(v).zip(b.get(v)).is_some_and(|(x, y)| eq_holds(x, y)))
}
