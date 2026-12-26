//! Exact 1D `x`-solution-set evaluator for atomic `RelAtom` relations at a fixed
//! parameter value `p_val: QuadSurd` (piecewise `Abs`, single/pair `Sqrt`, products/quotients).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::bipoly::eval_bipoly_param;
use super::eval_rad::{collect_abs_free_crit, to_rad_lin};
use super::ir::{RBound, RadAbsExpr, RadNum, RealIv, RealSet, RelAtom};
use super::num::{
    eval_poly_rad, rad_cell_samples, rel_holds, sign_one_sqrt, sign_pair_one_sqrt,
    sign_pair_two_sqrt, sort_dedup_rad,
};
use super::parse_set::flip_op;

/// Concrete 1D expression in `x` with coefficients in a single quadratic field `Q(sqrt(d))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum CxExpr {
    Poly(Vec<QuadSurd>),
    Abs(Box<CxExpr>),
    Sqrt(Box<CxExpr>),
    Add(Vec<CxExpr>),
    Mul(Vec<CxExpr>),
    Div(Box<CxExpr>, Box<CxExpr>),
}

/// Evaluates an atomic relation `RelAtom` at `p_val: QuadSurd` into an exact `RealSet`.
pub(super) fn eval_rel_atom(rel: &RelAtom, p_val: &QuadSurd) -> Option<RealSet> {
    let Some(lhs) = specialize_expr(&rel.lhs, p_val)? else {
        return Some(RealSet::empty());
    };
    let Some(rhs) = specialize_expr(&rel.rhs, p_val)? else {
        return Some(RealSet::empty());
    };
    eval_rel_cx(rel.op, &lhs, &rhs, 0)
}

/// Specializes `RadAbsExpr` at `p_val`. `Some(None)` signals a pure-param domain violation.
fn specialize_expr(expr: &RadAbsExpr, p_val: &QuadSurd) -> Option<Option<CxExpr>> {
    match expr {
        RadAbsExpr::Poly(bp) => Some(Some(CxExpr::Poly(eval_bipoly_param(bp, p_val)?))),
        RadAbsExpr::Abs(inner) => specialize_abs(inner, p_val),
        RadAbsExpr::Sqrt(inner) => specialize_sqrt(inner, p_val),
        RadAbsExpr::Add(xs) => specialize_list(xs, p_val).map(|o| o.map(CxExpr::Add)),
        RadAbsExpr::Mul(xs) => specialize_list(xs, p_val).map(|o| o.map(CxExpr::Mul)),
        RadAbsExpr::Div(n, d) => {
            let (Some(cn), Some(cd)) = (specialize_expr(n, p_val)?, specialize_expr(d, p_val)?)
            else {
                return Some(None);
            };
            if cx_const(&cd).is_some_and(|dv| dv.is_zero()) {
                return Some(None);
            }
            Some(Some(CxExpr::Div(Box::new(cn), Box::new(cd))))
        }
    }
}

fn specialize_abs(inner: &RadAbsExpr, p_val: &QuadSurd) -> Option<Option<CxExpr>> {
    let Some(c) = specialize_expr(inner, p_val)? else {
        return Some(None);
    };
    if let Some(val) = cx_const(&c) {
        let abs_v = if val.sign_real().ok()? == Ordering::Less {
            val.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                .ok()?
        } else {
            val
        };
        return Some(Some(cx_from_const(abs_v)));
    }
    Some(Some(CxExpr::Abs(Box::new(c))))
}

fn specialize_sqrt(inner: &RadAbsExpr, p_val: &QuadSurd) -> Option<Option<CxExpr>> {
    let Some(c) = specialize_expr(inner, p_val)? else {
        return Some(None);
    };
    if let Some(val) = cx_const(&c) {
        if val.sign_real().ok()? == Ordering::Less {
            return Some(None);
        }
        if val.b().is_zero() {
            return Some(Some(cx_from_const(QuadSurd::from_sqrt_rat(val.a()).ok()?)));
        }
    }
    Some(Some(CxExpr::Sqrt(Box::new(c))))
}

fn specialize_list(xs: &[RadAbsExpr], p_val: &QuadSurd) -> Option<Option<Vec<CxExpr>>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let Some(c) = specialize_expr(x, p_val)? else {
            return Some(None);
        };
        out.push(c);
    }
    Some(Some(out))
}

fn cx_const(expr: &CxExpr) -> Option<QuadSurd> {
    match expr {
        CxExpr::Poly(cs) if cs.is_empty() => Some(QuadSurd::from_rat(&Rat::zero())),
        CxExpr::Poly(cs) if cs.len() == 1 => Some(cs[0].clone()),
        _ => None,
    }
}

fn cx_from_const(v: QuadSurd) -> CxExpr {
    if v.is_zero() {
        CxExpr::Poly(Vec::new())
    } else {
        CxExpr::Poly(vec![v])
    }
}

fn eval_rel_cx(op: RelOp, lhs: &CxExpr, rhs: &CxExpr, depth: usize) -> Option<RealSet> {
    if depth > 8 {
        return None;
    }
    if let Some(inner) = find_innermost_abs(lhs).or_else(|| find_innermost_abs(rhs)) {
        return eval_rel_split_abs(op, lhs, rhs, &inner, depth);
    }
    eval_rel_abs_free(op, lhs, rhs)
}

fn find_innermost_abs(expr: &CxExpr) -> Option<CxExpr> {
    match expr {
        CxExpr::Abs(inner) => find_innermost_abs(inner).or_else(|| Some(inner.as_ref().clone())),
        CxExpr::Sqrt(inner) => find_innermost_abs(inner),
        CxExpr::Add(xs) | CxExpr::Mul(xs) => xs.iter().find_map(find_innermost_abs),
        CxExpr::Div(n, d) => find_innermost_abs(n).or_else(|| find_innermost_abs(d)),
        CxExpr::Poly(_) => None,
    }
}

fn replace_cx_abs(expr: &CxExpr, target: &CxExpr, repl: &CxExpr) -> CxExpr {
    match expr {
        CxExpr::Abs(inner) if inner.as_ref() == target => repl.clone(),
        CxExpr::Abs(inner) => CxExpr::Abs(Box::new(replace_cx_abs(inner, target, repl))),
        CxExpr::Sqrt(inner) => CxExpr::Sqrt(Box::new(replace_cx_abs(inner, target, repl))),
        CxExpr::Add(xs) => {
            CxExpr::Add(xs.iter().map(|x| replace_cx_abs(x, target, repl)).collect())
        }
        CxExpr::Mul(xs) => {
            CxExpr::Mul(xs.iter().map(|x| replace_cx_abs(x, target, repl)).collect())
        }
        CxExpr::Div(n, d) => CxExpr::Div(
            Box::new(replace_cx_abs(n, target, repl)),
            Box::new(replace_cx_abs(d, target, repl)),
        ),
        CxExpr::Poly(cs) => CxExpr::Poly(cs.clone()),
    }
}

fn eval_rel_split_abs(
    op: RelOp,
    lhs: &CxExpr,
    rhs: &CxExpr,
    inner: &CxExpr,
    depth: usize,
) -> Option<RealSet> {
    let mut bps = Vec::new();
    collect_abs_free_crit(inner, &mut bps)?;
    let bps = sort_dedup_rad(bps)?;
    let samples = rad_cell_samples(&bps)?;
    let mut acc = RealSet::empty();
    let neg_inner = CxExpr::Mul(vec![
        cx_from_const(QuadSurd::from_rat(&Rat::from_i64(-1))),
        inner.clone(),
    ]);
    for (i, sample) in samples.iter().enumerate() {
        let Some(s) = eval_cx_sign(inner, sample)? else {
            continue;
        };
        let repl = if s == Ordering::Less {
            &neg_inner
        } else {
            inner
        };
        let nl = replace_cx_abs(lhs, inner, repl);
        let nr = replace_cx_abs(rhs, inner, repl);
        let sub = eval_rel_cx(op, &nl, &nr, depth + 1)?;
        let cell = open_cell_iv(&bps, i)?;
        acc = acc.union(&sub.intersect(&cell)?)?;
    }
    for bp in &bps {
        if eval_cx_rel_at(op, lhs, rhs, bp)? {
            acc = acc.union(&RealSet::point(bp.clone()))?;
        }
    }
    Some(acc)
}

fn open_cell_iv(bps: &[RadNum], idx: usize) -> Option<RealSet> {
    let lo = if idx == 0 {
        RBound::NegInf
    } else {
        RBound::Finite {
            val: bps[idx - 1].clone(),
            incl: false,
        }
    };
    let hi = if idx == bps.len() {
        RBound::PosInf
    } else {
        RBound::Finite {
            val: bps[idx].clone(),
            incl: false,
        }
    };
    RealSet::from_raw(vec![RealIv { lo, hi }])
}

fn eval_rel_abs_free(op: RelOp, lhs: &CxExpr, rhs: &CxExpr) -> Option<RealSet> {
    let mut crit = Vec::new();
    if is_zero_cx(rhs) {
        collect_abs_free_crit(lhs, &mut crit)?;
    } else if is_zero_cx(lhs) {
        collect_abs_free_crit(rhs, &mut crit)?;
    } else {
        let diff = make_cx_diff(lhs, rhs);
        collect_abs_free_crit(&diff, &mut crit)?;
    }
    let pts = sort_dedup_rad(crit)?;
    let samples = rad_cell_samples(&pts)?;
    let mut pt_in = Vec::with_capacity(pts.len());
    for pt in &pts {
        pt_in.push(eval_cx_rel_at(op, lhs, rhs, pt)?);
    }
    let mut iv_in = Vec::with_capacity(samples.len());
    for s in &samples {
        iv_in.push(eval_cx_rel_at(op, lhs, rhs, s)?);
    }
    RealSet::from_cells(&pts, &pt_in, &iv_in)
}

fn make_cx_diff(lhs: &CxExpr, rhs: &CxExpr) -> CxExpr {
    CxExpr::Add(vec![
        lhs.clone(),
        CxExpr::Mul(vec![
            cx_from_const(QuadSurd::from_rat(&Rat::from_i64(-1))),
            rhs.clone(),
        ]),
    ])
}

fn is_zero_cx(expr: &CxExpr) -> bool {
    matches!(expr, CxExpr::Poly(cs) if cs.is_empty())
}

/// Evaluates `lhs <op> rhs` at `x: RadNum`. Returns `Some(false)` on domain violation.
pub(super) fn eval_cx_rel_at(op: RelOp, lhs: &CxExpr, rhs: &CxExpr, x: &RadNum) -> Option<bool> {
    let (expr_sign, eff_op) = if is_zero_cx(rhs) {
        (eval_cx_sign(lhs, x)?, op)
    } else if is_zero_cx(lhs) {
        (eval_cx_sign(rhs, x)?, flip_op(op))
    } else {
        (eval_cx_sign(&make_cx_diff(lhs, rhs), x)?, op)
    };
    let Some(s) = expr_sign else {
        return Some(false);
    };
    Some(rel_holds(eff_op, s))
}

/// Exact sign of `CxExpr` at `x: RadNum`. `Some(None)` signals a domain violation.
fn eval_cx_sign(expr: &CxExpr, x: &RadNum) -> Option<Option<Ordering>> {
    if let Some(inner) = find_innermost_abs(expr) {
        let Some(s) = eval_cx_sign(&inner, x)? else {
            return Some(None);
        };
        let repl = if s == Ordering::Less {
            CxExpr::Mul(vec![
                cx_from_const(QuadSurd::from_rat(&Rat::from_i64(-1))),
                inner.clone(),
            ])
        } else {
            inner.clone()
        };
        return eval_cx_sign(&replace_cx_abs(expr, &inner, &repl), x);
    }
    if let CxExpr::Mul(xs) = expr {
        let mut prod = Ordering::Greater;
        for f in xs {
            let Some(sf) = eval_cx_sign(f, x)? else {
                return Some(None);
            };
            prod = mul_ord(prod, sf);
        }
        return Some(Some(prod));
    }
    if let CxExpr::Div(n, d) = expr {
        let (Some(sn), Some(sd)) = (eval_cx_sign(n, x)?, eval_cx_sign(d, x)?) else {
            return Some(None);
        };
        return Some((sd != Ordering::Equal).then(|| mul_ord(sn, sd)));
    }
    eval_rad_lin_sign(expr, x)
}

fn eval_rad_lin_sign(expr: &CxExpr, x: &RadNum) -> Option<Option<Ordering>> {
    let form = to_rad_lin(expr)?;
    let den_v = eval_poly_rad(&form.den, x)?;
    let sd = sign_one_sqrt(&den_v.0, &den_v.1, &x.rad)?;
    if sd == Ordering::Equal {
        return Some(None);
    }
    for er in &form.extra_rads {
        let ev = eval_poly_rad(er, x)?;
        if sign_one_sqrt(&ev.0, &ev.1, &x.rad)? == Ordering::Less {
            return Some(None);
        }
    }
    let p0_v = eval_poly_rad(&form.p0, x)?;
    let sn = match (&form.r1, &form.r2) {
        (None, None) => sign_one_sqrt(&p0_v.0, &p0_v.1, &x.rad)?,
        (Some((c1, r1)), None) => {
            let (u, q) = (eval_poly_rad(c1, x)?, eval_poly_rad(r1, x)?);
            let Some(s) = sign_pair_one_sqrt(&u, &q, &p0_v, &x.rad) else {
                return Some(None);
            };
            s
        }
        (Some((c1, r1)), Some((c2, r2))) => {
            let (u, q1) = (eval_poly_rad(c1, x)?, eval_poly_rad(r1, x)?);
            let (v, q2) = (eval_poly_rad(c2, x)?, eval_poly_rad(r2, x)?);
            let Some(s) = sign_pair_two_sqrt(&u, &q1, &v, &q2, &p0_v, &x.rad) else {
                return Some(None);
            };
            s
        }
        (None, Some(_)) => return None,
    };
    Some(Some(mul_ord(sn, sd)))
}

fn mul_ord(a: Ordering, b: Ordering) -> Ordering {
    match (a, b) {
        (Ordering::Equal, _) | (_, Ordering::Equal) => Ordering::Equal,
        (Ordering::Greater, x) | (x, Ordering::Greater) => x,
        (Ordering::Less, Ordering::Less) => Ordering::Greater,
    }
}
