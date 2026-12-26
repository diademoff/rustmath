//! Trigonometric polynomial extraction, interpolation, and root helpers for
//! `opt_v43_verify_trig`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{
    domain_check, exact_eval, interval_roots, rational_eval, sturm, trig_equiv,
    trig_v43_interval_verify,
};
use super::parse_mv::rat_to_expr;
use super::roots_cert::special_inv_pi;
use super::sturm_cert::rational_bound_surd_on;

/// Collects candidate `(sin/cos, freq)` base atoms appearing in `expr`.
pub(super) fn candidate_trig_atoms(expr: &Expr, var: &SymbolId) -> Vec<(FuncKind, Rat)> {
    let mut freqs = Vec::new();
    collect_trig_freqs(expr, var, &mut freqs);
    if freqs.is_empty() {
        return Vec::new();
    }
    let mut gcd_f = freqs[0].clone();
    for f in &freqs[1..] {
        if let Some(g) = rat_gcd(&gcd_f, f) {
            gcd_f = g;
        }
    }
    let mut out = Vec::new();
    let mut push = |f: Rat| {
        if !f.is_positive() {
            return;
        }
        for k in [FuncKind::Sin, FuncKind::Cos] {
            if !out.contains(&(k, f.clone())) {
                out.push((k, f.clone()));
            }
        }
    };
    push(gcd_f.clone());
    if let Ok(doubled) = gcd_f.checked_mul(&Rat::from_i64(2)) {
        push(doubled);
    }
    for f in freqs {
        push(f);
    }
    out
}

fn collect_trig_freqs(expr: &Expr, var: &SymbolId, out: &mut Vec<Rat>) {
    if let Expr::Func(FuncKind::Sin | FuncKind::Cos, args) = expr
        && let [arg] = args.as_slice()
        && let Ok(Some(p)) = UniPoly::from_expr(arg, var)
        && p.degree() == Some(1)
        && p.coeff(0).is_zero()
    {
        out.push(p.coeff(1).abs());
    }
    let _ = expr.any_child(|c| {
        collect_trig_freqs(c, var, out);
        false
    });
}

fn rat_gcd(a: &Rat, b: &Rat) -> Option<Rat> {
    let g_num = a.numer().abs().gcd(&b.numer().abs());
    let d_gcd = a.denom().gcd(&b.denom());
    let lcm_den = a
        .denom()
        .checked_div_euclid(&d_gcd)
        .ok()?
        .checked_mul(&b.denom())
        .ok()?;
    Rat::new(g_num, lcm_den).ok()
}

/// Extracts and symbolically certifies `expr == sum_{j<=3} c_j * kind(freq * var)^j`.
///
/// Uses strictly rational-`u` angles so `QuadSurd` radicands never mix across samples,
/// and supports frequency rescaling `t = freq * var` for high-frequency multiple angles.
pub(super) fn extract_trig_poly(
    expr: &Expr,
    var: &SymbolId,
    kind: FuncKind,
    freq: &Rat,
) -> Option<Vec<QuadSurd>> {
    let pts = rational_u_angles(kind)?;
    let mut samples: Vec<(QuadSurd, QuadSurd)> = Vec::new();
    for p in pts {
        let x_val = trig_v43_interval_verify::pi_mul(p.checked_div(freq).ok()?);
        let u_expr = Expr::func(kind, vec![trig_v43_interval_verify::pi_mul(p)]);
        let u_val =
            exact_eval::constant_expr_value(&trig_v43_interval_verify::simplify_const(&u_expr, 0))?;
        let fx = trig_v43_interval_verify::simplify_const(
            &domain_check::substitute_expr(expr, var, &x_val),
            0,
        );
        let y_val = exact_eval::constant_expr_value(&fx)?;
        samples.push((u_val, y_val));
        if samples.len() == 4 {
            break;
        }
    }
    if samples.len() < 4 {
        return None;
    }
    let coeffs = interpolate_cubic(&samples)?;
    let atom = Expr::func(
        kind,
        vec![Expr::mul(vec![
            rat_to_expr(freq),
            Expr::Symbol(var.clone()),
        ])],
    );
    if trig_equiv::equivalent(expr, &eval_poly_expr(&coeffs, &atom)) {
        return Some(coeffs);
    }
    let t_sym = SymbolId::new("__t_freq");
    let rescaled = rescale_trig_var_int(expr, var, freq, &t_sym)?;
    let atom_t = Expr::func(kind, vec![Expr::Symbol(t_sym)]);
    trig_equiv::equivalent(&rescaled, &eval_poly_expr(&coeffs, &atom_t)).then_some(coeffs)
}

fn rational_u_angles(kind: FuncKind) -> Option<[Rat; 5]> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    match kind {
        FuncKind::Sin => {
            let sixth = Rat::new(Int::one(), Int::from_i64(6)).ok()?;
            Some([
                Rat::zero(),
                sixth.clone(),
                sixth.neg_val(),
                half.clone(),
                half.neg_val(),
            ])
        }
        FuncKind::Cos => {
            let third = Rat::new(Int::one(), Int::from_i64(3)).ok()?;
            let two_thirds = Rat::new(Int::from_i64(2), Int::from_i64(3)).ok()?;
            Some([Rat::zero(), third, two_thirds, half, Rat::one()])
        }
        _ => None,
    }
}

fn rescale_trig_var_int(expr: &Expr, var: &SymbolId, freq: &Rat, t_sym: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
            let p = UniPoly::from_expr(&args[0], var).ok()??;
            if p.degree() != Some(1) || !p.coeff(0).is_zero() {
                return None;
            }
            let ratio = p.coeff(1).checked_div(freq).ok()?;
            if !ratio.is_integer() {
                return None;
            }
            let arg = Expr::mul(vec![rat_to_expr(&ratio), Expr::Symbol(t_sym.clone())]);
            Some(Expr::func(*k, vec![arg]))
        }
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rescale_trig_var_int(x, var, freq, t_sym))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rescale_trig_var_int(x, var, freq, t_sym))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) if e.free_symbols().is_empty() => Some(Expr::pow(
            rescale_trig_var_int(b, var, freq, t_sym)?,
            e.as_ref().clone(),
        )),
        other if !other.free_symbols().contains(var) => Some(other.clone()),
        _ => None,
    }
}

fn interpolate_cubic(pts: &[(QuadSurd, QuadSurd)]) -> Option<Vec<QuadSurd>> {
    let n = pts.len();
    let mut total = vec![QuadSurd::from_rat(&Rat::zero()); n];
    for i in 0..n {
        let mut basis = vec![QuadSurd::from_rat(&Rat::one())];
        let mut denom = QuadSurd::from_rat(&Rat::one());
        for j in 0..n {
            if i == j {
                continue;
            }
            denom = denom
                .checked_mul(&pts[i].0.checked_sub(&pts[j].0).ok()?)
                .ok()?;
            let neg_xj = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&pts[j].0)
                .ok()?;
            let mut next = vec![QuadSurd::from_rat(&Rat::zero()); basis.len() + 1];
            for (k, c) in basis.iter().enumerate() {
                next[k] = next[k].checked_add(&c.checked_mul(&neg_xj).ok()?).ok()?;
                next[k + 1] = next[k + 1].checked_add(c).ok()?;
            }
            basis = next;
        }
        let scale = pts[i].1.checked_div(&denom).ok()?;
        for (k, c) in basis.into_iter().enumerate() {
            total[k] = total[k].checked_add(&c.checked_mul(&scale).ok()?).ok()?;
        }
    }
    while total.len() > 1 && total.last().is_some_and(QuadSurd::is_zero) {
        total.pop();
    }
    Some(total)
}

fn eval_poly_expr(coeffs: &[QuadSurd], atom: &Expr) -> Expr {
    let mut terms = Vec::new();
    for (deg, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let ce = c.to_expr();
        terms.push(match deg {
            0 => ce,
            1 => Expr::mul(vec![ce, atom.clone()]),
            k => Expr::mul(vec![ce, Expr::pow(atom.clone(), Expr::int(k as i64))]),
        });
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

/// Checks `P(u) >= val` (min) or `P(u) <= val` (max) for all `u in [-1, 1]`.
pub(super) fn check_surd_poly_on_unit(coeffs: &[QuadSurd], val: &QuadSurd, is_min: bool) -> bool {
    if coeffs.iter().all(|c| c.b().is_zero()) {
        let Ok(poly) = UniPoly::from_coeffs(coeffs.iter().map(|c| c.a().clone()).collect()) else {
            return false;
        };
        let (lo, hi) = (Rat::from_i64(-1), Rat::one());
        return rational_bound_surd_on(&poly, &UniPoly::one(), val, is_min, Some(&lo), Some(&hi));
    }
    if coeffs.len() > 3 {
        return false;
    }
    let zero = QuadSurd::from_rat(&Rat::zero());
    let b = coeffs.get(1).unwrap_or(&zero);
    let a = coeffs.get(2).unwrap_or(&zero);
    let mut pts = vec![
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    ];
    if !a.is_zero()
        && let Ok(two_a) = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        && let Ok(v) = zero.checked_sub(b).and_then(|nb| nb.checked_div(&two_a))
        && v.cmp_real(&pts[0]).ok() != Some(Ordering::Less)
        && v.cmp_real(&pts[1]).ok() != Some(Ordering::Greater)
    {
        pts.push(v);
    }
    pts.iter().all(|u| {
        eval_surd_poly(coeffs, u)
            .and_then(|fv| fv.cmp_real(val))
            .is_ok_and(|ord| {
                if is_min {
                    ord != Ordering::Less
                } else {
                    ord != Ordering::Greater
                }
            })
    })
}

fn eval_surd_poly(coeffs: &[QuadSurd], u: &QuadSurd) -> Result<QuadSurd, crate::ast::Unsupported> {
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for c in coeffs.iter().rev() {
        total = total.checked_mul(u)?.checked_add(c)?;
    }
    Ok(total)
}

/// Finds all real roots of `P(u) = 0` inside `[-1, 1]`.
pub(super) fn roots_of_surd_poly_in_unit(coeffs: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let (lo, hi) = (
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    );
    let in_unit = |r: &QuadSurd| {
        r.cmp_real(&lo).ok() != Some(Ordering::Less)
            && r.cmp_real(&hi).ok() != Some(Ordering::Greater)
    };
    if coeffs.iter().all(|c| c.b().is_zero()) {
        let poly = UniPoly::from_coeffs(coeffs.iter().map(|c| c.a().clone()).collect()).ok()?;
        let roots = interval_roots::roots_of(&poly)?;
        if sturm::real_root_count(&poly).ok() != Some(roots.len()) {
            return None;
        }
        return Some(roots.into_iter().filter(in_unit).collect());
    }
    match coeffs.len() {
        1 => coeffs[0].is_zero().then_some(Vec::new()),
        2 => {
            let r = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&coeffs[0])
                .ok()?
                .checked_div(&coeffs[1])
                .ok()?;
            Some(if in_unit(&r) { vec![r] } else { Vec::new() })
        }
        3 => quad_surd_roots(&coeffs[2], &coeffs[1], &coeffs[0], in_unit),
        _ => None,
    }
}

fn quad_surd_roots(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    in_unit: impl Fn(&QuadSurd) -> bool,
) -> Option<Vec<QuadSurd>> {
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let sign = disc.sign_real().ok()?;
    if sign == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let nb = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    if sign == Ordering::Equal {
        let r = nb.checked_div(&two_a).ok()?;
        return Some(if in_unit(&r) { vec![r] } else { Vec::new() });
    }
    let sqrt_d = rational_eval::sqrt_value(&disc)?;
    let r1 = nb.checked_add(&sqrt_d).ok()?.checked_div(&two_a).ok()?;
    let r2 = nb.checked_sub(&sqrt_d).ok()?.checked_div(&two_a).ok()?;
    Some([r1, r2].into_iter().filter(in_unit).collect())
}

/// Converts `kind(freq * x) = u` into `(base, period_pi_mult)` periodic families.
pub(super) fn trig_eq_families(
    kind: FuncKind,
    freq: &Rat,
    u: &QuadSurd,
) -> Option<Vec<(Expr, Rat)>> {
    let base_angle = special_inv_pi(kind, u)?;
    let per_2 = Rat::from_i64(2).checked_div(freq).ok()?;
    let one_over_f = Rat::one().checked_div(freq).ok()?;
    let angles = match kind {
        FuncKind::Sin => {
            let second = Rat::one().checked_sub(&base_angle).ok()?;
            dedup_mod_two(vec![base_angle, second])?
        }
        FuncKind::Cos => dedup_mod_two(vec![base_angle.clone(), base_angle.neg_val()])?,
        _ => return None,
    };
    let mut out = Vec::with_capacity(angles.len());
    for a in angles {
        out.push((
            trig_v43_interval_verify::pi_mul(a.checked_mul(&one_over_f).ok()?),
            per_2.clone(),
        ));
    }
    Some(out)
}

fn dedup_mod_two(angles: Vec<Rat>) -> Option<Vec<Rat>> {
    let mut out: Vec<Rat> = Vec::new();
    for a in angles {
        let per = a.denom().checked_mul(&Int::from_i64(2)).ok()?;
        let rem = Rat::new(a.numer().checked_rem_euclid(&per).ok()?, a.denom()).ok()?;
        if !out.contains(&rem) {
            out.push(rem);
        }
    }
    Some(out)
}
