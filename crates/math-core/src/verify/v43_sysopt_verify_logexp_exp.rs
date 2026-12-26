//! Independent TCB verifier for LE2a (linear exp), LE2b (sym-prod exp),
//! LE3 (sym-const log 2x2), and LE6c (frac-pow symmetric).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::sturm;
use super::common::{VTuple, v_cmp, v_const_rat, v_diff, v_quad_roots_rat, v_rat_expr};

pub(super) fn check_linear_exp_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 2 || tuples.len() != 1 {
        return false;
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    let mut rows = Vec::new();
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return false;
        };
        let Some(row) = check_lin_exp_row_v(&v_diff(l, r), vx, vy) else {
            return false;
        };
        rows.push(row);
    }
    rows[0]
        .0
        .checked_mul(&rows[1].1)
        .ok()
        .zip(rows[0].1.checked_mul(&rows[1].0).ok())
        .is_some_and(|(a, b)| a != b)
}

fn check_lin_exp_row_v(diff: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, Rat)> {
    let mut terms = Vec::new();
    flatten_add_v(diff, &mut terms);
    let (mut ax, mut ay) = (Rat::zero(), Rat::zero());
    for t in terms {
        if v_const_rat(&t).is_some() {
            continue;
        }
        let (v, c) = match_exp_term_v(&t)?;
        if &v == vx {
            ax = ax.checked_add(&c).ok()?;
        } else if &v == vy {
            ay = ay.checked_add(&c).ok()?;
        } else {
            return None;
        }
    }
    Some((ax, ay))
}

fn flatten_add_v(e: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Add(xs) = e {
        for x in xs {
            flatten_add_v(x, out);
        }
    } else {
        out.push(e.clone());
    }
}

fn match_exp_term_v(t: &Expr) -> Option<(SymbolId, Rat)> {
    let fs = match t {
        Expr::Mul(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut c, mut v_hit) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = v_const_rat(f) {
            c = c.checked_mul(&r).ok()?;
            continue;
        }
        let (inv, pn) = match f {
            Expr::Pow(i, ex) if v_const_rat(ex) == Some(Rat::from_i64(-1)) => (true, i.as_ref()),
            o => (false, o),
        };
        let Expr::Pow(be, ee) = pn else { return None };
        let bv = v_const_rat(be).filter(|b| b.is_positive() && !b.is_one())?;
        let eff = if inv {
            Expr::mul(vec![Expr::int(-1), ee.as_ref().clone()])
        } else {
            ee.as_ref().clone()
        };
        let ss = eff.free_symbols();
        if ss.len() != 1 || v_hit.is_some() {
            return None;
        }
        let v = ss.into_iter().next()?;
        let lp = UniPoly::from_expr(&eff, &v).ok()??;
        if lp.degree() != Some(1) || lp.coeff(1) != Rat::one() || !lp.coeff(0).is_integer() {
            return None;
        }
        let k = i32::try_from(lp.coeff(0).numer().to_i64()?).ok()?;
        c = c.checked_mul(&bv.checked_pow(k).ok()?).ok()?;
        v_hit = Some(v);
    }
    Some((v_hit?, c))
}

/// Rigorous LE2b (`[83]`): `{b^((x-y)/2) + b^x * b^(-y) = c1, b^x + b^(-y) = c2}`.
pub(super) fn check_sym_prod_exp_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 2 || tuples.is_empty() || tuples.len() > 2 {
        return false;
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    for (si, pi) in [(0, 1), (1, 0)] {
        let Some((base, c_sum)) = parse_exp_sum_v(&items[si], vx, vy) else {
            continue;
        };
        let Some(c_prod) = parse_exp_w_sq_v(&items[pi], &base, vx, vy) else {
            continue;
        };
        // w^2 + w - c_prod = 0, w > 0; u + v = c_sum, u*v = w^2
        let Some(ws) = v_quad_roots_rat(&Rat::one(), &Rat::one(), &c_prod.neg_val()) else {
            continue;
        };
        let mut expected_count = 0usize;
        for w in ws {
            if v_cmp(&w, &Expr::int(0)) != Some(Ordering::Greater) {
                continue;
            }
            let Some(wr) = v_const_rat(&w) else {
                return false;
            };
            let Ok(w2) = wr.checked_mul(&wr) else {
                return false;
            };
            let Some(uvs) = v_quad_roots_rat(&Rat::one(), &c_sum.neg_val(), &w2) else {
                return false;
            };
            let pos: Vec<Expr> = uvs
                .into_iter()
                .filter(|u| v_cmp(u, &Expr::int(0)) == Some(Ordering::Greater))
                .collect();
            expected_count += pos.len();
        }
        return tuples.len() == expected_count;
    }
    false
}

fn parse_exp_sum_v(eq: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, c_sum) = if let Some(c) = v_const_rat(r) {
        (l.as_ref(), c)
    } else {
        (r.as_ref(), v_const_rat(l)?)
    };
    if !c_sum.is_positive() {
        return None;
    }
    let Expr::Add(ts) = lhs else { return None };
    if ts.len() != 2 {
        return None;
    }
    let b1 = match_pow_lin_v(&ts[0], vx, Rat::one())
        .or_else(|| match_pow_lin_v(&ts[0], vy, Rat::from_i64(-1)))?;
    let b2 = match_pow_lin_v(&ts[1], vy, Rat::from_i64(-1))
        .or_else(|| match_pow_lin_v(&ts[1], vx, Rat::one()))?;
    (b1 == b2 && b1 > Rat::one() && ts[0].free_symbols() != ts[1].free_symbols())
        .then_some((b1, c_sum))
}

fn match_pow_lin_v(e: &Expr, var: &SymbolId, slope: Rat) -> Option<Rat> {
    let Expr::Pow(b, ex) = e else { return None };
    let bv = v_const_rat(b)?;
    let up = UniPoly::from_expr(ex, var).ok()??;
    (up.degree() == Some(1) && up.coeff(0).is_zero() && up.coeff(1) == slope).then_some(bv)
}

fn parse_exp_w_sq_v(eq: &Expr, base: &Rat, vx: &SymbolId, vy: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, c_prod) = if let Some(c) = v_const_rat(r) {
        (l.as_ref(), c)
    } else {
        (r.as_ref(), v_const_rat(l)?)
    };
    let Expr::Add(ts) = lhs else { return None };
    if ts.len() != 2 {
        return None;
    }
    let is_w = |e: &Expr| -> bool {
        let Expr::Pow(b, ex) = e else { return false };
        if v_const_rat(b).as_ref() != Some(base) {
            return false;
        }
        let want = Expr::mul(vec![
            Expr::rat(1, 2),
            v_diff(&Expr::Symbol(vx.clone()), &Expr::Symbol(vy.clone())),
        ]);
        super::super::eval::equivalent(ex, &want)
    };
    let is_w2 = |e: &Expr| -> bool {
        let Expr::Mul(ms) = e else { return false };
        ms.len() == 2
            && ((match_pow_lin_v(&ms[0], vx, Rat::one()).as_ref() == Some(base)
                && match_pow_lin_v(&ms[1], vy, Rat::from_i64(-1)).as_ref() == Some(base))
                || (match_pow_lin_v(&ms[1], vx, Rat::one()).as_ref() == Some(base)
                    && match_pow_lin_v(&ms[0], vy, Rat::from_i64(-1)).as_ref() == Some(base)))
    };
    ((is_w(&ts[0]) && is_w2(&ts[1])) || (is_w(&ts[1]) && is_w2(&ts[0]))).then_some(c_prod)
}

/// Rigorous LE3 (`[77]`): symbolic-constant 2x2 linear system in `(log_B(x), log_B(y))` with `det != 0`.
pub(super) fn check_sym_const_log_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 2 || tuples.len() != 1 {
        return false;
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    let mut rows = Vec::with_capacity(2);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return false;
        };
        let Some((ax, ay)) = parse_const_log_lin_row(&v_diff(l, r), vx, vy) else {
            return false;
        };
        rows.push((ax, ay));
    }
    let det = v_diff(
        &Expr::mul(vec![rows[0].0.clone(), rows[1].1.clone()]),
        &Expr::mul(vec![rows[0].1.clone(), rows[1].0.clone()]),
    );
    v_cmp(&det, &Expr::int(0)).is_some_and(|o| o != Ordering::Equal)
        && tuples[0]
            .get(vx)
            .is_some_and(|e| v_cmp(e, &Expr::int(0)) == Some(Ordering::Greater))
        && tuples[0]
            .get(vy)
            .is_some_and(|e| v_cmp(e, &Expr::int(0)) == Some(Ordering::Greater))
}

fn parse_const_log_lin_row(diff: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_add_v(diff, &mut terms);
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for t in terms {
        if t.free_symbols().is_empty() {
            continue;
        }
        let (v, c) = parse_const_log_term(&t)?;
        if &v == vx {
            xs.push(c);
        } else if &v == vy {
            ys.push(c);
        } else {
            return None;
        }
    }
    let ax = if xs.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(xs)
    };
    let ay = if ys.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(ys)
    };
    Some((ax, ay))
}

fn parse_const_log_term(t: &Expr) -> Option<(SymbolId, Expr)> {
    let fs = match t {
        Expr::Mul(m) => m.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut coeffs, mut var_hit) = (Vec::new(), None);
    for f in fs {
        if f.free_symbols().is_empty() {
            coeffs.push(f.clone());
            continue;
        }
        let Expr::Func(FuncKind::Log, a) = f else {
            return None;
        };
        if a.len() != 2 || !a[1].free_symbols().is_empty() || var_hit.is_some() {
            return None;
        }
        let ss = a[0].free_symbols();
        let (1, Some(v)) = (ss.len(), ss.into_iter().next()) else {
            return None;
        };
        let up = UniPoly::from_expr(&a[0], &v).ok()??;
        if up.degree() != Some(1) || !up.coeff(0).is_zero() || !up.coeff(1).is_positive() {
            return None;
        }
        var_hit = Some(v);
    }
    let c = if coeffs.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(coeffs)
    };
    Some((var_hit?, c))
}

/// Rigorous LE6c (`[234]`): `{x > 0, y > 0, x^(3/2) + y = C3, x + y^(2/3) = C2}`.
pub(super) fn check_frac_pow_sym_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 4 || tuples.len() != 1 {
        return false;
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    let pos_ok = items
        .iter()
        .filter(|e| matches!(e, Expr::Rel(RelOp::Gt | RelOp::Lt, _, _)))
        .count()
        == 2;
    if !pos_ok {
        return false;
    }
    for (x, y) in [(vx, vy), (vy, vx)] {
        if let Some((c3, c2)) = parse_frac_32_23(items, x, y) {
            return verify_frac_cubic_unique(&c3, &c2, &tuples[0], x, y);
        }
    }
    false
}

fn parse_frac_32_23(items: &[Expr], x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut c3, mut c2) = (None, None);
    let r32 = Rat::new(crate::num::Int::from_i64(3), crate::num::Int::from_i64(2)).ok()?;
    let r23 = Rat::new(crate::num::Int::from_i64(2), crate::num::Int::from_i64(3)).ok()?;
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let (lhs, rhs) = if let Some(c) = v_const_rat(r) {
            (l.as_ref(), c)
        } else if let Some(c) = v_const_rat(l) {
            (r.as_ref(), c)
        } else {
            continue;
        };
        let Expr::Add(ts) = lhs else { continue };
        if ts.len() != 2 {
            continue;
        }
        let is_p = |e: &Expr, v: &SymbolId, p: &Rat| matches!(e, Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == v) && v_const_rat(ex).as_ref() == Some(p));
        let is_v = |e: &Expr, v: &SymbolId| matches!(e, Expr::Symbol(s) if s == v);
        if (is_p(&ts[0], x, &r32) && is_v(&ts[1], y)) || (is_p(&ts[1], x, &r32) && is_v(&ts[0], y))
        {
            c3 = Some(rhs);
        } else if (is_v(&ts[0], x) && is_p(&ts[1], y, &r23))
            || (is_v(&ts[1], x) && is_p(&ts[0], y, &r23))
        {
            c2 = Some(rhs);
        }
    }
    Some((c3?, c2?))
}

fn verify_frac_cubic_unique(c3: &Rat, c2: &Rat, tup: &VTuple, x: &SymbolId, y: &SymbolId) -> bool {
    let Some(s0) = tup
        .get(x)
        .zip(tup.get(y))
        .and_then(|(xv, yv)| v_extract_s0_frac(xv, yv))
    else {
        return false;
    };
    let Ok(p) = UniPoly::from_coeffs(vec![
        c3.checked_mul(&Rat::from_i64(2))
            .unwrap_or_else(|_| Rat::zero()),
        c2.checked_mul(&Rat::from_i64(-3))
            .unwrap_or_else(|_| Rat::zero()),
        Rat::zero(),
        Rat::one(),
    ]) else {
        return false;
    };
    let Ok(fac) = UniPoly::from_coeffs(vec![s0.neg_val(), Rat::one()]) else {
        return false;
    };
    let Ok((q, rem)) = p.checked_div_rem(&fac) else {
        return false;
    };
    let Ok(two_c2) = c2.checked_mul(&Rat::from_i64(2)) else {
        return false;
    };
    if !rem.is_zero() || q.degree() != Some(2) {
        return false;
    }
    let Some(qrts) = v_quad_roots_rat(&q.coeff(2), &q.coeff(1), &q.coeff(0)) else {
        return false;
    };
    for r in qrts {
        if v_cmp(&r, &Expr::int(0)) != Some(Ordering::Greater) {
            continue;
        }
        let r2 = Expr::pow(r, Expr::int(2));
        if v_cmp(&r2, &v_rat_expr(c2)) == Some(Ordering::Greater)
            && v_cmp(&r2, &v_rat_expr(&two_c2)).is_some_and(|o| o != Ordering::Greater)
        {
            return false;
        }
    }
    sturm::real_root_count_above(&p, &Rat::zero()).is_ok()
        && s0.checked_mul(&s0).ok().as_ref() == Some(&two_c2)
}

fn v_extract_s0_frac(xv: &Expr, yv: &Expr) -> Option<Rat> {
    let s_e = Expr::add(vec![
        Expr::func(FuncKind::Sqrt, vec![xv.clone()]),
        Expr::func(FuncKind::Root, vec![Expr::int(3), yv.clone()]),
    ]);
    v_const_rat(&s_e).or_else(|| {
        let uq = v_const_rat(xv)?.checked_exact_sqrt().ok()??;
        let yr = v_const_rat(yv)?;
        let vq = (-20i64..=20).find_map(|k| {
            let rk = Rat::from_i64(k);
            (rk.checked_pow(3).ok().as_ref() == Some(&yr)).then_some(rk)
        })?;
        uq.checked_add(&vq).ok()
    })
}
