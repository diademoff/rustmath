//! Independent TCB verification for parametric linear absolute-value
//! inequality branches (`c * |p*x + q| + R(a) op 0` and `L(a) * |p*x + q| + c op 0`).
#![forbid(unsafe_code)]

use crate::ast::{Domain, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{self, Sign};

struct AbsBranchForm {
    op: RelOp,
    p: Rat,
    q: Rat,
    abs_coeff: MultiPoly,
    rest: MultiPoly,
}

fn flip(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

fn linear_var(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mp = MultiPoly::from_expr(expr).ok()??;
    if !mp.to_expr().free_symbols().iter().all(|s| s == var) {
        return None;
    }
    let coeffs = mp.coeffs_in(var);
    if coeffs.keys().any(|&d| d > 1) {
        return None;
    }
    let p = coeffs.get(&1)?.as_constant()?.clone();
    if p.is_zero() {
        return None;
    }
    let q = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    if p.is_negative() {
        Some((p.neg_val(), q.neg_val()))
    } else {
        Some((p, q))
    }
}

fn parse_form(problem: &Expr, var: &SymbolId) -> Option<AbsBranchForm> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let mut args = super::abs_branch_verify::collect_distinct_abs(problem, Some(var), 1)?;
    if args.len() != 1 {
        return None;
    }
    let arg = args.remove(0);
    let (p, q) = linear_var(&arg, var)?;
    let marker = SymbolId::new("__abs_slot__");
    let res = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let rep = super::abs_branch_verify::replace_abs(&res, &arg, &Expr::Symbol(marker.clone()));
    if rep.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rep).ok()??;
    let coeffs = mp.coeffs_in(&marker);
    if coeffs.keys().any(|&d| d > 1) {
        return None;
    }
    let abs_coeff = coeffs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let rest = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    Some(AbsBranchForm {
        op: *op,
        p,
        q,
        abs_coeff,
        rest,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum AbsExpected {
    Empty,
    All,
    Point(Expr),
    TwoOpenAt(Expr),
    Segment { lo: Expr, hi: Expr, inclusive: bool },
    TwoRays { lo: Expr, hi: Expr, inclusive: bool },
}

fn rat_e(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer().clone())
    } else {
        Expr::Rat(r.clone())
    }
}

fn lin_endpoint(p: &Rat, q: &Rat, radius: &Expr, neg_r: bool) -> Option<Expr> {
    let rp = if neg_r {
        Expr::mul(vec![Expr::int(-1), radius.clone()])
    } else {
        radius.clone()
    };
    let num = if q.is_zero() {
        rp
    } else {
        Expr::add(vec![rp, rat_e(&q.neg_val())])
    };
    if p.is_one() {
        Some(num)
    } else {
        Some(Expr::mul(vec![
            rat_e(&Rat::one().checked_div(p).ok()?),
            num,
        ]))
    }
}

fn expected_from_radius(
    form: &AbsBranchForm,
    eff_op: RelOp,
    radius_sign: Sign,
    radius_expr: &Expr,
) -> Option<AbsExpected> {
    let center = lin_endpoint(&form.p, &form.q, &Expr::int(0), false)?;
    match radius_sign {
        Sign::Negative => Some(if matches!(eff_op, RelOp::Lt | RelOp::Le) {
            AbsExpected::Empty
        } else {
            AbsExpected::All
        }),
        Sign::NonPositive => match eff_op {
            RelOp::Lt => Some(AbsExpected::Empty),
            RelOp::Ge => Some(AbsExpected::All),
            _ => None,
        },
        Sign::Zero => Some(match eff_op {
            RelOp::Lt => AbsExpected::Empty,
            RelOp::Le => AbsExpected::Point(center),
            RelOp::Gt => AbsExpected::TwoOpenAt(center),
            RelOp::Ge => AbsExpected::All,
            _ => return None,
        }),
        Sign::Positive => {
            let lo = lin_endpoint(&form.p, &form.q, radius_expr, true)?;
            let hi = lin_endpoint(&form.p, &form.q, radius_expr, false)?;
            Some(match eff_op {
                RelOp::Lt => AbsExpected::Segment {
                    lo,
                    hi,
                    inclusive: false,
                },
                RelOp::Le => AbsExpected::Segment {
                    lo,
                    hi,
                    inclusive: true,
                },
                RelOp::Gt => AbsExpected::TwoRays {
                    lo,
                    hi,
                    inclusive: false,
                },
                RelOp::Ge => AbsExpected::TwoRays {
                    lo,
                    hi,
                    inclusive: true,
                },
                _ => return None,
            })
        }
        _ => None,
    }
}

fn expected_for_branch(problem: &Expr, domain: &Domain, var: &SymbolId) -> Option<AbsExpected> {
    let form = parse_form(problem, var)?;
    let c_sign = sym_surd::sign_of(domain, &form.abs_coeff)?;
    let (eff_op, radius_sign, radius_expr) = match c_sign {
        Sign::Zero => {
            let r_sign = sym_surd::sign_of(domain, &form.rest)?;
            let holds = match (form.op, r_sign) {
                (RelOp::Lt, Sign::Negative)
                | (RelOp::Le, Sign::Negative | Sign::Zero | Sign::NonPositive)
                | (RelOp::Gt, Sign::Positive)
                | (RelOp::Ge, Sign::Positive | Sign::Zero | Sign::NonNegative) => true,
                (RelOp::Lt, Sign::Zero | Sign::Positive | Sign::NonNegative)
                | (RelOp::Le, Sign::Positive)
                | (RelOp::Gt, Sign::Zero | Sign::Negative | Sign::NonPositive)
                | (RelOp::Ge, Sign::Negative) => false,
                _ => return None,
            };
            return Some(if holds {
                AbsExpected::All
            } else {
                AbsExpected::Empty
            });
        }
        Sign::Positive => {
            let neg_rest = form.rest.checked_neg().ok()?;
            let r_sign = sym_surd::sign_of(domain, &neg_rest)?;
            let r_expr = Expr::mul(vec![
                neg_rest.to_expr(),
                Expr::pow(form.abs_coeff.to_expr(), Expr::int(-1)),
            ]);
            (form.op, r_sign, r_expr)
        }
        Sign::Negative => {
            let r_sign = sym_surd::sign_of(domain, &form.rest)?;
            let r_expr = Expr::mul(vec![
                form.rest.checked_neg().ok()?.to_expr(),
                Expr::pow(form.abs_coeff.to_expr(), Expr::int(-1)),
            ]);
            (flip(form.op), r_sign, r_expr)
        }
        _ => return None,
    };
    expected_from_radius(&form, eff_op, radius_sign, &radius_expr)
}

fn eq_expr(a: &Expr, b: &Expr) -> bool {
    super::eval::equivalent(a, b) || super::chain_equiv::chain_equiv(a, b)
}

pub(super) fn check(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<VerifyFailure> {
    let Some(exp) = expected_for_branch(problem, domain, var) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    let ok = match exp {
        AbsExpected::Empty => false,
        AbsExpected::All => {
            matches!(
                intervals,
                [i] if *i.lower().endpoint() == Endpoint::NegInf
                    && *i.upper().endpoint() == Endpoint::PosInf
            )
        }
        AbsExpected::Point(c) => matches!(
            intervals,
            [i] if i.lower().is_inclusive()
                && i.upper().is_inclusive()
                && matches!(
                    (i.lower().endpoint(), i.upper().endpoint()),
                    (Endpoint::Finite(l), Endpoint::Finite(u)) if eq_expr(l, &c) && eq_expr(u, &c)
                )
        ),
        AbsExpected::TwoOpenAt(c) => matches!(
            intervals,
            [a, b] if *a.lower().endpoint() == Endpoint::NegInf
                && !a.upper().is_inclusive()
                && !b.lower().is_inclusive()
                && *b.upper().endpoint() == Endpoint::PosInf
                && matches!(
                    (a.upper().endpoint(), b.lower().endpoint()),
                    (Endpoint::Finite(u), Endpoint::Finite(l)) if eq_expr(u, &c) && eq_expr(l, &c)
                )
        ),
        AbsExpected::Segment { lo, hi, inclusive } => matches!(
            intervals,
            [i] if i.lower().is_inclusive() == inclusive
                && i.upper().is_inclusive() == inclusive
                && matches!(
                    (i.lower().endpoint(), i.upper().endpoint()),
                    (Endpoint::Finite(l), Endpoint::Finite(u)) if eq_expr(l, &lo) && eq_expr(u, &hi)
                )
        ),
        AbsExpected::TwoRays { lo, hi, inclusive } => matches!(
            intervals,
            [a, b] if *a.lower().endpoint() == Endpoint::NegInf
                && a.upper().is_inclusive() == inclusive
                && b.lower().is_inclusive() == inclusive
                && *b.upper().endpoint() == Endpoint::PosInf
                && matches!(
                    (a.upper().endpoint(), b.lower().endpoint()),
                    (Endpoint::Finite(l), Endpoint::Finite(u)) if eq_expr(l, &lo) && eq_expr(u, &hi)
                )
        ),
    };
    let _ = FuncKind::Abs;
    (!ok).then_some(VerifyFailure::IntervalSignMismatch)
}

pub(super) fn proves_empty(problem: &Expr, domain: &Domain, var: &SymbolId) -> Option<bool> {
    Some(expected_for_branch(problem, domain, var)? == AbsExpected::Empty)
}
