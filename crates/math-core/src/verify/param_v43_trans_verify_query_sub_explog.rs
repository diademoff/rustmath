//! Independent TCB exponential and logarithmic substitution model builders for Part B queries.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::query_cert::{VDomRange, VQKind};
use super::query_eval::{VModel, VTIv};
use super::util::{
    as_i64_tcb, as_rat_tcb, diff_expr_tcb, exact_rat_log_tcb, flip_op, mp_to_uni_tcb, rat_expr_tcb,
};

pub(super) fn try_exp_poly_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
) -> Option<VModel> {
    if dom.pi_scaled {
        return None;
    }
    let (eff, b, e, cr) = match (l, as_rat_tcb(r)) {
        (Expr::Pow(b, e), Some(c)) if e.free_symbols().contains(x) => {
            (op, b.as_ref(), e.as_ref(), c)
        }
        _ => match (as_rat_tcb(l), r) {
            (Some(c), Expr::Pow(b, e)) if e.free_symbols().contains(x) => {
                (flip_op(op), b.as_ref(), e.as_ref(), c)
            }
            _ => return None,
        },
    };
    let br = as_rat_tcb(b)?;
    if !br.is_positive() || br.is_one() || !cr.is_positive() {
        return None;
    }
    let k = exact_rat_log_tcb(&cr, &br)?;
    let lo = if br > Rat::one() { eff } else { flip_op(eff) };
    Some(VModel::PolySub {
        op: lo,
        coeffs: poly_coeffs_tcb(&diff_expr_tcb(e, &rat_expr_tcb(&k)), x, p, 2)?,
        pieces: vec![vdom_to_tiv(dom)?],
        inf_mult: false,
    })
}

pub(super) fn try_log_arg_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
    kind: VQKind,
) -> Option<VModel> {
    if dom.pi_scaled || matches!(kind, VQKind::Card(..) | VQKind::ExistsUnique) {
        return None;
    }
    if let Some(m) = single_log_arg_tcb(op, l, r, x, dom, p)
        .or_else(|| single_log_arg_tcb(flip_op(op), r, l, x, dom, p))
    {
        return Some(m);
    }
    let (c1, pa, b1) = peel_log_tcb(l)?;
    let (c2, qa, b2) = peel_log_tcb(r)?;
    if b1 != b2 {
        return None;
    }
    let ek = i32::try_from(c2 - c1).ok()?;
    if ek.unsigned_abs() > 4 {
        return None;
    }
    Some(VModel::LogArgRel {
        op,
        base_num: UniPoly::constant(b1),
        base_den: UniPoly::one(),
        exp_k: ek,
        p_coeffs: poly_coeffs_tcb(pa, x, p, 2)?,
        q_coeffs: Some(poly_coeffs_tcb(qa, x, p, 2)?),
        x_dom: dom.clone(),
    })
}

fn single_log_arg_tcb(
    sop: RelOp,
    le: &Expr,
    re: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
) -> Option<VModel> {
    let k = i32::try_from(as_i64_tcb(re)?).ok()?;
    if k.unsigned_abs() > 4 {
        return None;
    }
    let (arg, bn, bd) = match le {
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            (&a[0], UniPoly::constant(Rat::from_i64(10)), UniPoly::one())
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            let (n, d) = extract_multivar_rational(&a[1]).ok()??;
            (&a[0], mp_to_uni_tcb(&n, p)?, mp_to_uni_tcb(&d, p)?)
        }
        _ => return None,
    };
    Some(VModel::LogArgRel {
        op: sop,
        base_num: bn,
        base_den: bd,
        exp_k: k,
        p_coeffs: poly_coeffs_tcb(arg, x, p, 2)?,
        q_coeffs: None,
        x_dom: dom.clone(),
    })
}

fn peel_log_tcb(e: &Expr) -> Option<(i64, &Expr, Rat)> {
    if let Expr::Func(FuncKind::Log, a) = e
        && a.len() == 2
        && let Some(b) = as_rat_tcb(&a[1])
        && b.is_positive()
        && !b.is_one()
    {
        return Some((0, &a[0], b));
    }
    let Expr::Add(xs) = e else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    let (c, lg) = match (as_i64_tcb(&xs[0]), as_i64_tcb(&xs[1])) {
        (Some(c), _) => (c, &xs[1]),
        (_, Some(c)) => (c, &xs[0]),
        _ => return None,
    };
    let (_, a, b) = peel_log_tcb(lg)?;
    Some((c, a, b))
}

pub(super) fn try_exp_sub_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
) -> Option<VModel> {
    if dom.pi_scaled || !dom.excl.is_empty() {
        return None;
    }
    let diff = diff_expr_tcb(l, r);
    let (base_e, slope, shift) = find_exp_q_atom(&diff, x)?;
    let t = SymbolId::new("__vqe");
    let rw = rw_exp_q(&diff, x, &base_e, &slope, &shift, &t)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let coeffs = poly_coeffs_tcb(&rw, &t, p, 4)?;
    let piece = map_vexp_dom(&base_e, &slope, &shift, dom)?;
    Some(VModel::PolySub {
        op,
        coeffs,
        pieces: vec![piece],
        inf_mult: false,
    })
}

fn find_exp_q_atom(diff: &Expr, x: &SymbolId) -> Option<(Expr, Rat, Rat)> {
    let mut found = Vec::new();
    collect_exp_q(diff, x, &mut found);
    let first = found.first()?;
    if matches!(first.0, Expr::Const(MathConst::E)) {
        return Some((
            Expr::constant(MathConst::E),
            first.1.clone(),
            first.2.clone(),
        ));
    }
    let mut mb = as_rat_tcb(&first.0)?;
    for (be, _, _) in &found {
        let br = as_rat_tcb(be)?;
        let rt = br.checked_exact_sqrt().ok().flatten().unwrap_or(br);
        if rt < mb && rt > Rat::one() {
            mb = rt;
        } else if mb > Rat::one() {
            mb = mb.checked_exact_sqrt().ok().flatten().unwrap_or(mb);
        }
    }
    Some((rat_expr_tcb(&mb), Rat::one(), Rat::zero()))
}

fn map_vexp_dom(base_e: &Expr, slope: &Rat, shift: &Rat, dom: &VDomRange) -> Option<VTIv> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    if dom.is_all_reals() {
        return Some(VTIv {
            lo: Some((zero, false)),
            hi: None,
        });
    }
    let br = as_rat_tcb(base_e)?;
    let map_e = |ep: &Option<(Rat, bool)>| -> Option<Option<(QuadSurd, bool)>> {
        match ep {
            None => Some(None),
            Some((rv, inc)) => {
                let k = rv.checked_mul(slope).ok()?.checked_add(shift).ok()?;
                let ki = i32::try_from(k.is_integer().then(|| k.numer().to_i64())??).ok()?;
                if ki.unsigned_abs() > 16 {
                    return None;
                }
                Some(Some((QuadSurd::from_rat(&br.checked_pow(ki).ok()?), *inc)))
            }
        }
    };
    let (a, b) = (map_e(&dom.lo)?, map_e(&dom.hi)?);
    if (br > Rat::one()) ^ slope.is_negative() {
        Some(VTIv {
            lo: a.or(Some((zero, false))),
            hi: b,
        })
    } else {
        Some(VTIv {
            lo: b.or(Some((zero, false))),
            hi: a,
        })
    }
}

pub(super) fn try_log_sub_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
) -> Option<VModel> {
    if !dom.is_all_reals() {
        return None;
    }
    let diff = diff_expr_tcb(l, r);
    let base_e = find_lg_q(&diff, x)?;
    let t = SymbolId::new("__vql");
    let rw = rw_lg_q(&diff, x, &base_e, &t)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    Some(VModel::PolySub {
        op,
        coeffs: poly_coeffs_tcb(&rw, &t, p, 4)?,
        pieces: vec![VTIv { lo: None, hi: None }],
        inf_mult: false,
    })
}

fn collect_exp_q(e: &Expr, x: &SymbolId, out: &mut Vec<(Expr, Rat, Rat)>) {
    if let Expr::Pow(b, ex) = e
        && ex.free_symbols().contains(x)
        && let Ok(Some(u)) = UniPoly::from_expr(ex, x)
        && u.degree() == Some(1)
        && (matches!(b.as_ref(), Expr::Const(MathConst::E))
            || as_rat_tcb(b).is_some_and(|r| r.is_positive() && !r.is_one()))
    {
        out.push((b.as_ref().clone(), u.coeff(1), u.coeff(0)));
        return;
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|c| collect_exp_q(c, x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_exp_q(a, x, out);
            collect_exp_q(b, x, out);
        }
        _ => {}
    }
}

fn rw_exp_q(e: &Expr, x: &SymbolId, be: &Expr, sl: &Rat, sh: &Rat, t: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(b, ex) = e
        && ex.free_symbols().contains(x)
    {
        let u = UniPoly::from_expr(ex, x).ok()??;
        if u.degree() != Some(1) {
            return None;
        }
        let mb = if b.as_ref() == be {
            Rat::one()
        } else {
            exact_rat_log_tcb(&as_rat_tcb(b)?, &as_rat_tcb(be)?)?
        };
        let ratio = u.coeff(1).checked_div(sl).ok()?.checked_mul(&mb).ok()?;
        let k = ratio.is_integer().then(|| ratio.numer().to_i64())??;
        if k.unsigned_abs() > 4 {
            return None;
        }
        let rem = u
            .coeff(0)
            .checked_sub(&sh.checked_mul(&ratio.checked_div(&mb).ok()?).ok()?)
            .ok()?;
        let tp = if k == 1 {
            Expr::Symbol(t.clone())
        } else {
            Expr::pow(Expr::Symbol(t.clone()), Expr::int(k))
        };
        if rem.is_zero() {
            return Some(tp);
        }
        let sc = as_rat_tcb(b)?
            .checked_pow(i32::try_from(rem.is_integer().then(|| rem.numer().to_i64())??).ok()?)
            .ok()?;
        return Some(Expr::mul(vec![rat_expr_tcb(&sc), tp]));
    }
    map_q(e, |c| rw_exp_q(c, x, be, sl, sh, t))
}

fn find_lg_q(e: &Expr, x: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 && a[0] == Expr::Symbol(x.clone()) => {
            Some(Expr::constant(MathConst::E))
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 && a[0] == Expr::Symbol(x.clone()) => {
            Some(Expr::int(10))
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(x.clone()) => {
            as_rat_tcb(&a[1])
                .filter(|b| b.is_positive() && !b.is_one())
                .map(|_| a[1].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|c| find_lg_q(c, x))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => find_lg_q(a, x).or_else(|| find_lg_q(b, x)),
        _ => None,
    }
}

fn rw_lg_q(e: &Expr, x: &SymbolId, be: &Expr, t: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Ln, a)
            if a.len() == 1
                && a[0] == Expr::Symbol(x.clone())
                && matches!(be, Expr::Const(MathConst::E)) =>
        {
            Some(Expr::Symbol(t.clone()))
        }
        Expr::Func(FuncKind::Log10, a)
            if a.len() == 1 && a[0] == Expr::Symbol(x.clone()) && as_i64_tcb(be) == Some(10) =>
        {
            Some(Expr::Symbol(t.clone()))
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(x.clone()) => {
            let inv = exact_rat_log_tcb(&as_rat_tcb(&a[1])?, &as_rat_tcb(be)?)?
                .checked_recip()
                .ok()?;
            Some(if inv.is_one() {
                Expr::Symbol(t.clone())
            } else {
                Expr::mul(vec![rat_expr_tcb(&inv), Expr::Symbol(t.clone())])
            })
        }
        _ => map_q(e, |c| rw_lg_q(c, x, be, t)),
    }
}

pub(super) fn poly_coeffs_tcb(
    e: &Expr,
    x: &SymbolId,
    p: &SymbolId,
    max_d: u32,
) -> Option<Vec<UniPoly>> {
    let mp = MultiPoly::from_expr(e).ok()??;
    let d = mp.degree_in(x);
    if d == 0 || d > max_d {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let mut out = Vec::with_capacity(usize::try_from(d + 1).ok()?);
    for i in 0..=d {
        out.push(mp_to_uni_tcb(cs.get(&i).unwrap_or(&MultiPoly::zero()), p)?);
    }
    Some(out)
}

pub(super) fn vdom_to_tiv(d: &VDomRange) -> Option<VTIv> {
    if d.pi_scaled || !d.excl.is_empty() {
        return None;
    }
    Some(VTIv {
        lo: d.lo.as_ref().map(|(r, i)| (QuadSurd::from_rat(r), *i)),
        hi: d.hi.as_ref().map(|(r, i)| (QuadSurd::from_rat(r), *i)),
    })
}

pub(super) fn map_q(e: &Expr, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
    match e {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(f(a)?, f(b)?)),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(e.clone()),
    }
}
