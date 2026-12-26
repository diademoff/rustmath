//! Concrete 1D radical-linear normal form `RadLinForm` and critical-point collection.
#![forbid(unsafe_code)]

use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::eval_poly::{is_poly_one, poly_add, poly_mul, poly_rad_roots, poly_scale, poly_sub};
use super::eval_x::CxExpr;
use super::ir::RadNum;

/// Represents `(p0 + c1*sqrt(r1) + c2*sqrt(r2)) / den` for `Abs`-free 1D forms.
#[derive(Clone)]
pub(super) struct RadLinForm {
    pub(super) p0: Vec<QuadSurd>,
    pub(super) r1: Option<(Vec<QuadSurd>, Vec<QuadSurd>)>,
    pub(super) r2: Option<(Vec<QuadSurd>, Vec<QuadSurd>)>,
    pub(super) den: Vec<QuadSurd>,
    pub(super) extra_rads: Vec<Vec<QuadSurd>>,
}

impl RadLinForm {
    fn from_poly(p: Vec<QuadSurd>) -> Self {
        Self {
            p0: p,
            r1: None,
            r2: None,
            den: vec![QuadSurd::from_rat(&Rat::one())],
            extra_rads: Vec::new(),
        }
    }
}

/// Collects all exact critical `x`-points (zeros, poles, radicand zeros) of an `Abs`-free `CxExpr`.
pub(super) fn collect_abs_free_crit(expr: &CxExpr, out: &mut Vec<RadNum>) -> Option<()> {
    match expr {
        CxExpr::Poly(cs) => {
            out.extend(poly_rad_roots(cs)?);
            Some(())
        }
        CxExpr::Sqrt(inner) => collect_abs_free_crit(inner, out),
        CxExpr::Mul(xs) => xs.iter().try_for_each(|x| collect_abs_free_crit(x, out)),
        CxExpr::Div(n, d) => {
            collect_abs_free_crit(n, out)?;
            collect_abs_free_crit(d, out)
        }
        CxExpr::Add(_) => collect_sum_crit(expr, out),
        CxExpr::Abs(_) => None,
    }
}

fn collect_sum_crit(expr: &CxExpr, out: &mut Vec<RadNum>) -> Option<()> {
    let form = to_rad_lin(expr)?;
    out.extend(poly_rad_roots(&form.den)?);
    for rad in &form.extra_rads {
        out.extend(poly_rad_roots(rad)?);
    }
    match (&form.r1, &form.r2) {
        (None, None) => {
            out.extend(poly_rad_roots(&form.p0)?);
            Some(())
        }
        (Some((c1, r1)), None) => {
            out.extend(poly_rad_roots(r1)?);
            out.extend(poly_rad_roots(c1)?);
            out.extend(poly_rad_roots(&form.p0)?);
            let sq = poly_sub(
                &poly_mul(&poly_mul(c1, c1)?, r1)?,
                &poly_mul(&form.p0, &form.p0)?,
            )?;
            out.extend(poly_rad_roots(&sq)?);
            Some(())
        }
        (Some((c1, r1)), Some((c2, r2))) => collect_two_rad_crit(&form.p0, c1, r1, c2, r2, out),
        (None, Some(_)) => None,
    }
}

fn collect_two_rad_crit(
    p0: &[QuadSurd],
    c1: &[QuadSurd],
    r1: &[QuadSurd],
    c2: &[QuadSurd],
    r2: &[QuadSurd],
    out: &mut Vec<RadNum>,
) -> Option<()> {
    out.extend(poly_rad_roots(r1)?);
    out.extend(poly_rad_roots(r2)?);
    let a = poly_mul(&poly_mul(c1, c1)?, r1)?;
    let b = poly_mul(&poly_mul(c2, c2)?, r2)?;
    let p0_sq = poly_mul(p0, p0)?;
    let diff_ab = poly_sub(&a, &b)?;
    let sum_ab = poly_add(&a, &b)?;
    let two_p0_sum = poly_scale(&poly_mul(&p0_sq, &sum_ab)?, &Rat::from_i64(2))?;
    let p0_4 = poly_mul(&p0_sq, &p0_sq)?;
    let t = poly_add(
        &poly_sub(&poly_mul(&diff_ab, &diff_ab)?, &two_p0_sum)?,
        &p0_4,
    )?;
    out.extend(poly_rad_roots(&t)?);
    Some(())
}

/// Normalizes an `Abs`-free `CxExpr` into `RadLinForm` with at most 2 distinct radicals.
pub(super) fn to_rad_lin(expr: &CxExpr) -> Option<RadLinForm> {
    match expr {
        CxExpr::Poly(cs) => Some(RadLinForm::from_poly(cs.clone())),
        CxExpr::Sqrt(inner) => {
            let f = to_rad_lin(inner)?;
            if f.r1.is_some() || !is_poly_one(&f.den) {
                return None;
            }
            Some(RadLinForm {
                p0: Vec::new(),
                r1: Some((vec![QuadSurd::from_rat(&Rat::one())], f.p0)),
                r2: None,
                den: vec![QuadSurd::from_rat(&Rat::one())],
                extra_rads: f.extra_rads,
            })
        }
        CxExpr::Add(xs) => {
            let mut acc = RadLinForm::from_poly(Vec::new());
            for x in xs {
                acc = add_rad_lin(&acc, &to_rad_lin(x)?)?;
            }
            Some(acc)
        }
        CxExpr::Mul(xs) => {
            let mut acc = RadLinForm::from_poly(vec![QuadSurd::from_rat(&Rat::one())]);
            for x in xs {
                acc = mul_rad_lin(&acc, &to_rad_lin(x)?)?;
            }
            Some(acc)
        }
        CxExpr::Div(n, d) => div_rad_lin(&to_rad_lin(n)?, &to_rad_lin(d)?),
        CxExpr::Abs(_) => None,
    }
}

fn add_rad_lin(a: &RadLinForm, b: &RadLinForm) -> Option<RadLinForm> {
    let den = poly_mul(&a.den, &b.den)?;
    let p0 = poly_add(&poly_mul(&a.p0, &b.den)?, &poly_mul(&b.p0, &a.den)?)?;
    let mut out = RadLinForm {
        p0,
        r1: None,
        r2: None,
        den,
        extra_rads: merge_rads(&a.extra_rads, &b.extra_rads),
    };
    for (term, scale) in [
        (&a.r1, &b.den),
        (&a.r2, &b.den),
        (&b.r1, &a.den),
        (&b.r2, &a.den),
    ] {
        if let Some((c, r)) = term {
            insert_rad_term(&mut out, poly_mul(c, scale)?, r.clone())?;
        }
    }
    Some(out)
}

fn insert_rad_term(out: &mut RadLinForm, c: Vec<QuadSurd>, r: Vec<QuadSurd>) -> Option<()> {
    if c.is_empty() {
        if !out.extra_rads.contains(&r) {
            out.extra_rads.push(r);
        }
        return Some(());
    }
    if let Some((c1, r1)) = &mut out.r1
        && *r1 == r
    {
        *c1 = poly_add(c1, &c)?;
        if c1.is_empty() {
            if !out.extra_rads.contains(&r) {
                out.extra_rads.push(r);
            }
            out.r1 = out.r2.take();
        }
        return Some(());
    }
    if let Some((c2, r2)) = &mut out.r2
        && *r2 == r
    {
        *c2 = poly_add(c2, &c)?;
        if c2.is_empty() {
            if !out.extra_rads.contains(&r) {
                out.extra_rads.push(r);
            }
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

fn mul_rad_lin(a: &RadLinForm, b: &RadLinForm) -> Option<RadLinForm> {
    if a.r1.is_none() && b.r1.is_none() {
        return Some(RadLinForm {
            p0: poly_mul(&a.p0, &b.p0)?,
            r1: None,
            r2: None,
            den: poly_mul(&a.den, &b.den)?,
            extra_rads: merge_rads(&a.extra_rads, &b.extra_rads),
        });
    }
    if a.r1.is_none() {
        return scale_rad_lin(b, &a.p0, &a.den, &a.extra_rads);
    }
    if b.r1.is_none() {
        return scale_rad_lin(a, &b.p0, &b.den, &b.extra_rads);
    }
    mul_two_rad_lin(a, b)
}

fn mul_two_rad_lin(a: &RadLinForm, b: &RadLinForm) -> Option<RadLinForm> {
    if a.r2.is_some() || b.r2.is_some() {
        return None;
    }
    let (Some((ca, ra)), Some((cb, rb))) = (&a.r1, &b.r1) else {
        return None;
    };
    let den = poly_mul(&a.den, &b.den)?;
    let mut extra = merge_rads(&a.extra_rads, &b.extra_rads);
    extra.push(ra.clone());
    extra.push(rb.clone());
    if ra == rb {
        let p0 = poly_add(&poly_mul(&a.p0, &b.p0)?, &poly_mul(&poly_mul(ca, cb)?, ra)?)?;
        let c1 = poly_add(&poly_mul(&a.p0, cb)?, &poly_mul(ca, &b.p0)?)?;
        return Some(RadLinForm {
            p0,
            r1: (!c1.is_empty()).then_some((c1, ra.clone())),
            r2: None,
            den,
            extra_rads: extra,
        });
    }
    if a.p0.is_empty() && b.p0.is_empty() {
        return Some(RadLinForm {
            p0: Vec::new(),
            r1: Some((poly_mul(ca, cb)?, poly_mul(ra, rb)?)),
            r2: None,
            den,
            extra_rads: extra,
        });
    }
    None
}

fn scale_rad_lin(
    f: &RadLinForm,
    num: &[QuadSurd],
    den: &[QuadSurd],
    extra: &[Vec<QuadSurd>],
) -> Option<RadLinForm> {
    let mut out = RadLinForm {
        p0: poly_mul(&f.p0, num)?,
        r1: None,
        r2: None,
        den: poly_mul(&f.den, den)?,
        extra_rads: merge_rads(&f.extra_rads, extra),
    };
    if let Some((c, r)) = &f.r1 {
        insert_rad_term(&mut out, poly_mul(c, num)?, r.clone())?;
    }
    if let Some((c, r)) = &f.r2 {
        insert_rad_term(&mut out, poly_mul(c, num)?, r.clone())?;
    }
    Some(out)
}

fn div_rad_lin(num: &RadLinForm, den: &RadLinForm) -> Option<RadLinForm> {
    if den.r1.is_none() {
        return scale_rad_lin(num, &den.den, &den.p0, &den.extra_rads);
    }
    if den.r2.is_none()
        && den.p0.is_empty()
        && let Some((cd, rd)) = &den.r1
    {
        let mut extra = merge_rads(&num.extra_rads, &den.extra_rads);
        extra.push(rd.clone());
        return mul_rad_lin(
            num,
            &RadLinForm {
                p0: Vec::new(),
                r1: Some((den.den.clone(), rd.clone())),
                r2: None,
                den: poly_mul(cd, rd)?,
                extra_rads: extra,
            },
        );
    }
    None
}

fn merge_rads(a: &[Vec<QuadSurd>], b: &[Vec<QuadSurd>]) -> Vec<Vec<QuadSurd>> {
    let mut out = a.to_vec();
    for r in b {
        if !out.contains(r) {
            out.push(r.clone());
        }
    }
    out
}
