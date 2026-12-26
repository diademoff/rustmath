//! Symbolic bivariate radical normal form `SymRadForm` for squaring-projection
//! of single and paired square roots in `(x, param)`.
#![forbid(unsafe_code)]

use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::bipoly::{bipoly_add, bipoly_mul, bipoly_sub};
use super::ir::{BiPoly, RadAbsExpr};

#[derive(Clone)]
struct SymRadForm {
    p0: BiPoly,
    r1: Option<(BiPoly, BiPoly)>,
    r2: Option<(BiPoly, BiPoly)>,
    den: BiPoly,
    extra: Vec<BiPoly>,
}

/// Pushes a bivariate polynomial into `x_polys` or `p_polys` according to its `x`-degree.
pub(super) fn push_bipoly(bp: &BiPoly, x_polys: &mut Vec<BiPoly>, p_polys: &mut Vec<UniPoly>) {
    match bp.deg_x() {
        None => {}
        Some(0) => {
            if let Some(c) = bp.coeffs.first() {
                p_polys.push(c.clone());
            }
        }
        Some(_) if !x_polys.contains(bp) => {
            x_polys.push(bp.clone());
        }
        Some(_) => {}
    }
}

/// Collects squaring-projected `BiPoly`s from an `Abs`-free sum/radical expression.
pub(super) fn collect_sum_bipolys(
    expr: &RadAbsExpr,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let f = to_sym_rad(expr, p_polys)?;
    push_bipoly(&f.den, x_polys, p_polys);
    for e in &f.extra {
        push_bipoly(e, x_polys, p_polys);
    }
    match (&f.r1, &f.r2) {
        (None, None) => {
            push_bipoly(&f.p0, x_polys, p_polys);
            Some(())
        }
        (Some((c1, r1)), None) => {
            push_bipoly(r1, x_polys, p_polys);
            push_bipoly(c1, x_polys, p_polys);
            push_bipoly(&f.p0, x_polys, p_polys);
            let sq = bipoly_sub(
                &bipoly_mul(&bipoly_mul(c1, c1)?, r1)?,
                &bipoly_mul(&f.p0, &f.p0)?,
            )?;
            push_bipoly(&sq, x_polys, p_polys);
            Some(())
        }
        (Some((c1, r1)), Some((c2, r2))) => {
            collect_two_sym_rad(&f.p0, c1, r1, c2, r2, x_polys, p_polys)
        }
        (None, Some(_)) => None,
    }
}

fn collect_two_sym_rad(
    p0: &BiPoly,
    c1: &BiPoly,
    r1: &BiPoly,
    c2: &BiPoly,
    r2: &BiPoly,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    push_bipoly(r1, x_polys, p_polys);
    push_bipoly(r2, x_polys, p_polys);
    push_bipoly(p0, x_polys, p_polys);
    let a = bipoly_mul(&bipoly_mul(c1, c1)?, r1)?;
    let b = bipoly_mul(&bipoly_mul(c2, c2)?, r2)?;
    let p0_2 = bipoly_mul(p0, p0)?;
    let diff_ab = bipoly_sub(&a, &b)?;
    let sum_ab = bipoly_add(&a, &b)?;
    let two = BiPoly::from_param(UniPoly::constant(Rat::from_i64(2)));
    let mid = bipoly_mul(&two, &bipoly_mul(&p0_2, &sum_ab)?)?;
    let p0_4 = bipoly_mul(&p0_2, &p0_2)?;
    let t = bipoly_add(&bipoly_sub(&bipoly_mul(&diff_ab, &diff_ab)?, &mid)?, &p0_4)?;
    push_bipoly(&t, x_polys, p_polys);
    Some(())
}

fn to_sym_rad(expr: &RadAbsExpr, p_polys: &mut Vec<UniPoly>) -> Option<SymRadForm> {
    match expr {
        RadAbsExpr::Poly(bp) => Some(sym_rad_poly(bp.clone())),
        RadAbsExpr::Sqrt(inner) => to_sym_rad_sqrt(inner, p_polys),
        RadAbsExpr::Add(xs) => {
            let mut acc = sym_rad_poly(BiPoly::zero());
            for x in xs {
                acc = add_sym_rad(&acc, &to_sym_rad(x, p_polys)?)?;
            }
            Some(acc)
        }
        RadAbsExpr::Mul(xs) => {
            let mut acc = sym_rad_poly(BiPoly::one());
            for x in xs {
                acc = mul_sym_rad(&acc, &to_sym_rad(x, p_polys)?)?;
            }
            Some(acc)
        }
        RadAbsExpr::Div(n, d) => div_sym_rad(&to_sym_rad(n, p_polys)?, &to_sym_rad(d, p_polys)?),
        RadAbsExpr::Abs(_) => None,
    }
}

fn sym_rad_poly(p0: BiPoly) -> SymRadForm {
    SymRadForm {
        p0,
        r1: None,
        r2: None,
        den: BiPoly::one(),
        extra: Vec::new(),
    }
}

fn to_sym_rad_sqrt(inner: &RadAbsExpr, p_polys: &mut Vec<UniPoly>) -> Option<SymRadForm> {
    let f = to_sym_rad(inner, p_polys)?;
    if f.r1.is_some() || f.den != BiPoly::one() {
        return None;
    }
    if f.p0.deg_x().unwrap_or(0) == 0
        && let Some(c) = f.p0.coeffs.first()
    {
        p_polys.push(c.clone());
    }
    Some(SymRadForm {
        p0: BiPoly::zero(),
        r1: Some((BiPoly::one(), f.p0)),
        r2: None,
        den: BiPoly::one(),
        extra: f.extra,
    })
}

fn div_sym_rad(fn_: &SymRadForm, fd: &SymRadForm) -> Option<SymRadForm> {
    if fd.r1.is_none() {
        return scale_sym_rad(fn_, &fd.den, &fd.p0, &fd.extra);
    }
    if fd.r2.is_none()
        && fd.p0.is_zero()
        && let Some((cd, rd)) = &fd.r1
    {
        let mut extra = fn_.extra.clone();
        extra.extend(fd.extra.iter().cloned());
        extra.push(rd.clone());
        return mul_sym_rad(
            fn_,
            &SymRadForm {
                p0: BiPoly::zero(),
                r1: Some((fd.den.clone(), rd.clone())),
                r2: None,
                den: bipoly_mul(cd, rd)?,
                extra,
            },
        );
    }
    None
}

fn add_sym_rad(a: &SymRadForm, b: &SymRadForm) -> Option<SymRadForm> {
    let mut out = SymRadForm {
        p0: bipoly_add(&bipoly_mul(&a.p0, &b.den)?, &bipoly_mul(&b.p0, &a.den)?)?,
        r1: None,
        r2: None,
        den: bipoly_mul(&a.den, &b.den)?,
        extra: a.extra.clone(),
    };
    out.extra.extend(b.extra.iter().cloned());
    for (term, sc) in [
        (&a.r1, &b.den),
        (&a.r2, &b.den),
        (&b.r1, &a.den),
        (&b.r2, &a.den),
    ] {
        if let Some((c, r)) = term {
            insert_sym_rad(&mut out, bipoly_mul(c, sc)?, r.clone())?;
        }
    }
    Some(out)
}

fn insert_sym_rad(out: &mut SymRadForm, c: BiPoly, r: BiPoly) -> Option<()> {
    if c.is_zero() {
        return Some(());
    }
    if let Some((c1, r1)) = &mut out.r1
        && *r1 == r
    {
        *c1 = bipoly_add(c1, &c)?;
        if c1.is_zero() {
            out.r1 = out.r2.take();
        }
        return Some(());
    }
    if let Some((c2, r2)) = &mut out.r2
        && *r2 == r
    {
        *c2 = bipoly_add(c2, &c)?;
        if c2.is_zero() {
            out.r2 = None;
        }
        return Some(());
    }
    if out.r1.is_none() {
        out.r1 = Some((c, r));
        return Some(());
    }
    if out.r2.is_none() {
        out.r2 = Some((c, r));
        return Some(());
    }
    None
}

fn mul_sym_rad(a: &SymRadForm, b: &SymRadForm) -> Option<SymRadForm> {
    if a.r1.is_none() && b.r1.is_none() {
        let mut extra = a.extra.clone();
        extra.extend(b.extra.iter().cloned());
        return Some(SymRadForm {
            p0: bipoly_mul(&a.p0, &b.p0)?,
            r1: None,
            r2: None,
            den: bipoly_mul(&a.den, &b.den)?,
            extra,
        });
    }
    if a.r1.is_none() {
        return scale_sym_rad(b, &a.p0, &a.den, &a.extra);
    }
    if b.r1.is_none() {
        return scale_sym_rad(a, &b.p0, &b.den, &b.extra);
    }
    mul_two_sym_rad(a, b)
}

fn mul_two_sym_rad(a: &SymRadForm, b: &SymRadForm) -> Option<SymRadForm> {
    if a.r2.is_some() || b.r2.is_some() {
        return None;
    }
    let (Some((ca, ra)), Some((cb, rb))) = (&a.r1, &b.r1) else {
        return None;
    };
    let mut extra = a.extra.clone();
    extra.extend(b.extra.iter().cloned());
    extra.push(ra.clone());
    extra.push(rb.clone());
    let den = bipoly_mul(&a.den, &b.den)?;
    if ra == rb {
        let p0 = bipoly_add(
            &bipoly_mul(&a.p0, &b.p0)?,
            &bipoly_mul(&bipoly_mul(ca, cb)?, ra)?,
        )?;
        let c1 = bipoly_add(&bipoly_mul(&a.p0, cb)?, &bipoly_mul(ca, &b.p0)?)?;
        return Some(SymRadForm {
            p0,
            r1: (!c1.is_zero()).then_some((c1, ra.clone())),
            r2: None,
            den,
            extra,
        });
    }
    if a.p0.is_zero() && b.p0.is_zero() {
        return Some(SymRadForm {
            p0: BiPoly::zero(),
            r1: Some((bipoly_mul(ca, cb)?, bipoly_mul(ra, rb)?)),
            r2: None,
            den,
            extra,
        });
    }
    None
}

fn scale_sym_rad(f: &SymRadForm, n: &BiPoly, d: &BiPoly, extra: &[BiPoly]) -> Option<SymRadForm> {
    let mut out = SymRadForm {
        p0: bipoly_mul(&f.p0, n)?,
        r1: None,
        r2: None,
        den: bipoly_mul(&f.den, d)?,
        extra: f.extra.clone(),
    };
    out.extra.extend(extra.iter().cloned());
    if let Some((c, r)) = &f.r1 {
        insert_sym_rad(&mut out, bipoly_mul(c, n)?, r.clone())?;
    }
    if let Some((c, r)) = &f.r2 {
        insert_sym_rad(&mut out, bipoly_mul(c, n)?, r.clone())?;
    }
    Some(out)
}
