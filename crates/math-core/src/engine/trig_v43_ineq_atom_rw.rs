//! Expression rewriting into a single trig atom `t = f(u)` for `trig_v43_ineq_atom`.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::atom::AtomKind;
use super::eval_num::{flatten_add, flatten_mul, is_circ};
use super::ext::{diff_expr, neg_expr};

#[derive(Default)]
pub(super) struct ExtraGuards {
    pub(super) exclude_zero: bool,
    pub(super) exclude_pm_one: bool,
    pub(super) q1_only: bool,
}

pub(super) fn rewrite_pair(
    left: &Expr,
    right: &Expr,
    u: &Expr,
    kind: AtomKind,
    t: &Expr,
    guards: &mut ExtraGuards,
) -> Option<(Expr, Expr)> {
    if matches!(kind, AtomKind::SinMinusCos | AtomKind::SinPlusCos) {
        return rewrite_sin_pm_cos_pair(left, right, u, kind == AtomKind::SinPlusCos, t);
    }
    let u2 = canon(&Expr::mul(vec![Expr::int(2), u.clone()])).ok()?;
    let nl = rewrite_expr(left, u, &u2, kind, t, guards)?;
    let nr = rewrite_expr(right, u, &u2, kind, t, guards)?;
    Some((canon(&nl).ok()?, canon(&nr).ok()?))
}

fn rewrite_sin_pm_cos_pair(
    left: &Expr,
    right: &Expr,
    u: &Expr,
    plus: bool,
    t: &Expr,
) -> Option<(Expr, Expr)> {
    let diff = canon_expand(&diff_expr(left, right)).ok()?;
    let u2 = canon(&Expr::mul(vec![Expr::int(2), u.clone()])).ok()?;
    let (cs, cc, c2, rest) = collect_sin_pm_cos_terms(&diff, u, &u2)?;
    let exp_c = if plus {
        cs.clone()
    } else {
        cs.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?
    };
    if cs.is_zero() || cc != exp_c || c2.is_zero() {
        return None;
    }
    let sin2_t = if plus {
        Expr::add(vec![Expr::pow(t.clone(), Expr::int(2)), Expr::int(-1)])
    } else {
        Expr::add(vec![
            Expr::int(1),
            neg_expr(Expr::pow(t.clone(), Expr::int(2))),
        ])
    };
    let mut out = vec![
        Expr::mul(vec![cs.to_expr(), t.clone()]),
        Expr::mul(vec![c2.to_expr(), sin2_t]),
    ];
    out.extend(rest);
    Some((canon(&Expr::add(out)).ok()?, Expr::int(0)))
}

fn collect_sin_pm_cos_terms(
    diff: &Expr,
    u: &Expr,
    u2: &Expr,
) -> Option<(QuadSurd, QuadSurd, QuadSurd, Vec<Expr>)> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut cs, mut cc, mut c2, mut rest) = (z.clone(), z.clone(), z, Vec::new());
    for term in terms {
        if term.free_symbols().is_empty() {
            rest.push(term.clone());
            continue;
        }
        let (coeff, k, arg) = scaled_circ(term)?;
        if arg == *u && k == FuncKind::Sin {
            cs = cs.checked_add(&coeff).ok()?;
        } else if arg == *u && k == FuncKind::Cos {
            cc = cc.checked_add(&coeff).ok()?;
        } else if arg == *u2 && k == FuncKind::Sin {
            c2 = c2.checked_add(&coeff).ok()?;
        } else {
            return None;
        }
    }
    Some((cs, cc, c2, rest))
}

fn scaled_circ(term: &Expr) -> Option<(QuadSurd, FuncKind, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coeff, mut trig) = (QuadSurd::from_rat(&Rat::one()), None);
    for f in fs {
        if f.free_symbols().is_empty() {
            coeff = coeff
                .checked_mul(&QuadSurd::try_from_expr(&canon(f).ok()?).ok()??)
                .ok()?;
        } else if let Expr::Func(k, a) = f
            && a.len() == 1
            && is_circ(*k)
            && trig.is_none()
        {
            trig = Some((*k, canon(&a[0]).ok()?));
        } else {
            return None;
        }
    }
    let (k, a) = trig?;
    Some((coeff, k, a))
}

fn rewrite_expr(
    e: &Expr,
    u: &Expr,
    u2: &Expr,
    kind: AtomKind,
    t: &Expr,
    guards: &mut ExtraGuards,
) -> Option<Expr> {
    if let Expr::Pow(b, p) = e
        && let Some(n) = crate::canon::eval::as_int(p).and_then(Int::to_i64)
        && let Expr::Func(fk, a) = b.as_ref()
        && a.len() == 1
        && canon(&a[0]).ok().as_ref() == Some(u)
        && let Some(direct) = rewrite_trig_pow(*fk, n, kind, t, guards)
    {
        return Some(direct);
    }
    match e {
        Expr::Func(fk, a) if a.len() == 1 && is_circ(*fk) => {
            rewrite_trig_call(*fk, &canon(&a[0]).ok()?, u, u2, kind, t, guards)
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_expr(x, u, u2, kind, t, guards))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_expr(x, u, u2, kind, t, guards))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, p) => Some(Expr::pow(
            rewrite_expr(b, u, u2, kind, t, guards)?,
            rewrite_expr(p, u, u2, kind, t, guards)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_expr(x, u, u2, kind, t, guards))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(e.clone()),
    }
}

fn rewrite_trig_call(
    fk: FuncKind,
    ca: &Expr,
    u: &Expr,
    u2: &Expr,
    kind: AtomKind,
    t: &Expr,
    guards: &mut ExtraGuards,
) -> Option<Expr> {
    if ca == u {
        return match (fk, kind) {
            (FuncKind::Sin, AtomKind::Sin)
            | (FuncKind::Cos, AtomKind::Cos)
            | (FuncKind::Tan, AtomKind::Tan)
            | (FuncKind::Cot, AtomKind::Cot) => Some(t.clone()),
            (FuncKind::Sec, AtomKind::Cos)
            | (FuncKind::Csc, AtomKind::Sin)
            | (FuncKind::Cot, AtomKind::Tan)
            | (FuncKind::Tan, AtomKind::Cot) => {
                guards.exclude_zero = true;
                Some(Expr::pow(t.clone(), Expr::int(-1)))
            }
            _ => None,
        };
    }
    if ca == u2 && fk == FuncKind::Cos {
        return match kind {
            AtomKind::Sin => Some(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-2), Expr::pow(t.clone(), Expr::int(2))]),
            ])),
            AtomKind::Cos => Some(Expr::add(vec![
                Expr::mul(vec![Expr::int(2), Expr::pow(t.clone(), Expr::int(2))]),
                Expr::int(-1),
            ])),
            _ => None,
        };
    }
    None
}

fn rewrite_trig_pow(
    fk: FuncKind,
    n: i64,
    kind: AtomKind,
    t: &Expr,
    guards: &mut ExtraGuards,
) -> Option<Expr> {
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let one_p_t2 = Expr::add(vec![Expr::int(1), t2]);
    // Direct domain-tracked reciprocals avoid `(t^-1)^-1` surviving canonicalization.
    if n == -1
        && matches!(
            (fk, kind),
            (FuncKind::Cot, AtomKind::Tan) | (FuncKind::Tan, AtomKind::Cot)
        )
    {
        guards.exclude_zero = true;
        return Some(t.clone());
    }
    if n == -2
        && matches!(
            (fk, kind),
            (FuncKind::Cos, AtomKind::Tan) | (FuncKind::Sin, AtomKind::Cot)
        )
    {
        return Some(one_p_t2);
    }
    if n.abs() % 2 == 0 {
        let sq = rewrite_trig_sq(fk, kind, t, guards)?;
        return Some(if n == 2 {
            sq
        } else {
            Expr::pow(sq, Expr::int(n / 2))
        });
    }
    None
}

fn rewrite_trig_sq(
    fk: FuncKind,
    kind: AtomKind,
    t: &Expr,
    guards: &mut ExtraGuards,
) -> Option<Expr> {
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let one_m_t2 = Expr::add(vec![Expr::int(1), neg_expr(t2.clone())]);
    let one_p_t2 = Expr::add(vec![Expr::int(1), t2.clone()]);
    match (fk, kind) {
        (FuncKind::Sin, AtomKind::Sin)
        | (FuncKind::Cos, AtomKind::Cos)
        | (FuncKind::Tan, AtomKind::Tan)
        | (FuncKind::Cot, AtomKind::Cot) => Some(t2),
        (FuncKind::Sin, AtomKind::Cos) | (FuncKind::Cos, AtomKind::Sin) => Some(one_m_t2),
        (FuncKind::Cot, AtomKind::Sin) | (FuncKind::Tan, AtomKind::Cos) => {
            guards.exclude_zero = true;
            Some(Expr::mul(vec![one_m_t2, Expr::pow(t2, Expr::int(-1))]))
        }
        (FuncKind::Tan, AtomKind::Sin) | (FuncKind::Cot, AtomKind::Cos) => {
            guards.exclude_pm_one = true;
            Some(Expr::mul(vec![t2, Expr::pow(one_m_t2, Expr::int(-1))]))
        }
        (FuncKind::Cos, AtomKind::Tan) | (FuncKind::Sin, AtomKind::Cot) => {
            Some(Expr::pow(one_p_t2, Expr::int(-1)))
        }
        (FuncKind::Sin, AtomKind::Tan) | (FuncKind::Cos, AtomKind::Cot) => {
            Some(Expr::mul(vec![t2, Expr::pow(one_p_t2, Expr::int(-1))]))
        }
        (FuncKind::Sec, AtomKind::Tan) | (FuncKind::Csc, AtomKind::Cot) => Some(one_p_t2),
        (FuncKind::Cot, AtomKind::Tan) | (FuncKind::Tan, AtomKind::Cot) => {
            guards.exclude_zero = true;
            Some(Expr::pow(t2, Expr::int(-1)))
        }
        _ => None,
    }
}
