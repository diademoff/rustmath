//! Independent TCB verifier for quadratic-in-`b^(m*x)` exponential inequalities.
#![forbid(unsafe_code)]

use crate::ast::{Bound, Endpoint, Expr, Interval, MathConst, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{exact_eval, sturm, trig_equiv};

/// Independently verifies quadratic-in-`b^(m*x)` inequalities (exact rational or log bounds).
pub(super) fn check_quad_exp(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    let (base, slope, poly) = extract_quad_exp(left, right, var)?;
    let increasing = base_increasing(&base)?;
    let monotone_inc = increasing == slope.is_positive();
    let all_roots = roots_of(&poly)?;
    if sturm::real_root_count(&poly) != Ok(all_roots.len()) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let mut pos_roots: Vec<_> = all_roots
        .into_iter()
        .filter(|r| r.sign_real().ok() == Some(core::cmp::Ordering::Greater))
        .collect();
    pos_roots = sorted_critical(pos_roots)?;
    let expected = build_expected(&poly, op, &pos_roots, monotone_inc)?;
    let matched = expected.len() == claimed.len()
        && expected.iter().zip(claimed).all(|(exp, got)| {
            bound_matches(
                exp.0.as_ref(),
                exp.1,
                true,
                &base,
                &slope,
                got.lower(),
                ctx.active_domain,
            ) && bound_matches(
                exp.2.as_ref(),
                exp.3,
                false,
                &base,
                &slope,
                got.upper(),
                ctx.active_domain,
            )
        });
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

fn base_increasing(base: &Expr) -> Option<bool> {
    if matches!(base, Expr::Const(MathConst::E)) {
        return Some(true);
    }
    let value = exact_eval::constant_rational(base)?;
    (value.is_positive() && !value.is_one()).then(|| value > Rat::one())
}

fn bound_matches(
    expected_t: Option<&QuadSurd>,
    inclusive: bool,
    is_lower: bool,
    base: &Expr,
    slope: &Rat,
    got: &Bound,
    domain: &crate::ast::Domain,
) -> bool {
    if inclusive != got.is_inclusive() {
        return false;
    }
    match (expected_t, got.endpoint()) {
        (None, Endpoint::NegInf) if is_lower => true,
        (None, Endpoint::PosInf) if !is_lower => true,
        (Some(t), Endpoint::Finite(got_expr)) => {
            finite_bound_matches(t, base, slope, got_expr, domain)
        }
        _ => false,
    }
}

fn finite_bound_matches(
    t: &QuadSurd,
    base: &Expr,
    slope: &Rat,
    got_expr: &Expr,
    domain: &crate::ast::Domain,
) -> bool {
    if let Ok(inv_m) = Rat::one().checked_div(slope) {
        let log_e = match base {
            Expr::Const(MathConst::E) => Expr::ln(t.to_expr()),
            Expr::Int(v) if v.to_i64() == Some(10) => Expr::log10(t.to_expr()),
            _ => Expr::log(t.to_expr(), base.clone()),
        };
        let mapped = Expr::mul(vec![rat_expr(&inv_m), log_e]);
        if trig_equiv::equivalent(&mapped, got_expr)
            || super::log_normal::identity_under(&mapped, got_expr, domain)
            || super::log_normal::log_base_equiv(t, base, slope, got_expr, domain)
        {
            return true;
        }
    }
    let Some(x_rat) = exact_eval::constant_rational(got_expr) else {
        return false;
    };
    let Ok(exp) = slope.checked_mul(&x_rat) else {
        return false;
    };
    if matches!(base, Expr::Const(MathConst::E)) {
        return exp.is_zero() && *t == QuadSurd::from_rat(&Rat::one());
    }
    let Some(base_rat) = exact_eval::constant_rational(base) else {
        return false;
    };
    let Some(p) = exp.numer().to_i64().and_then(|v| i32::try_from(v).ok()) else {
        return false;
    };
    let Some(q) = exp.denom().to_i64() else {
        return false;
    };
    if p.unsigned_abs() > 64 || !(1..=2).contains(&q) {
        return false;
    }
    let Ok(lhs) = base_rat.checked_pow(p) else {
        return false;
    };
    let rhs = if q == 1 {
        t.clone()
    } else if let Ok(sq) = t.checked_mul(t) {
        sq
    } else {
        return false;
    };
    rhs == QuadSurd::from_rat(&lhs)
}

type ExpectedSpan = (Option<QuadSurd>, bool, Option<QuadSurd>, bool);

fn build_expected(
    poly: &UniPoly,
    op: RelOp,
    pos_roots: &[QuadSurd],
    monotone_inc: bool,
) -> Option<Vec<ExpectedSpan>> {
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let mut cells: Vec<(Option<QuadSurd>, Option<QuadSurd>, QuadSurd)> = Vec::new();
    if let Some(first) = pos_roots.first() {
        cells.push((None, Some(first.clone()), first.checked_div(&two).ok()?));
        for pair in pos_roots.windows(2) {
            let mid = pair[0].checked_add(&pair[1]).ok()?.checked_div(&two).ok()?;
            cells.push((Some(pair[0].clone()), Some(pair[1].clone()), mid));
        }
        if let Some(last) = pos_roots.last() {
            cells.push((Some(last.clone()), None, last.checked_add(&one).ok()?));
        }
    } else {
        cells.push((None, None, one));
    }
    let eq_holds = matches!(op, RelOp::Le | RelOp::Ge);
    let mut t_spans: Vec<ExpectedSpan> = Vec::new();
    for (lo, hi, sample) in cells {
        let sign = poly.eval_surd(&sample).ok()?.sign_real().ok()?;
        if super::ineq_verify::holds(op, sign) {
            let (lo_c, hi_c) = (lo.is_some() && eq_holds, hi.is_some() && eq_holds);
            if let Some(prev) = t_spans.last_mut()
                && prev.2 == lo
                && prev.3
                && lo_c
            {
                (prev.2, prev.3) = (hi, hi_c);
            } else {
                t_spans.push((lo, lo_c, hi, hi_c));
            }
        }
    }
    if monotone_inc {
        Some(t_spans)
    } else {
        Some(
            t_spans
                .into_iter()
                .rev()
                .map(|(lo, lo_c, hi, hi_c)| (hi, hi_c, lo, lo_c))
                .collect(),
        )
    }
}

fn extract_quad_exp(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, Rat, UniPoly)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut bases = Vec::new();
    for (_, t) in &terms {
        collect_bases(t, var, &mut bases);
    }
    for cand in &bases {
        if let Some(found) = try_quad_base(&terms, cand, var) {
            return Some(found);
        }
    }
    try_two_base_homogeneous(&terms, var)
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}

fn collect_bases(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(b, e) if exact_eval::valid_exp_base(b) && e.free_symbols().contains(var) => {
            if !out.contains(b.as_ref()) {
                out.push(b.as_ref().clone());
            }
            if let Some(root) = base_prime_root(b)
                && !out.contains(&root)
            {
                out.push(root);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().for_each(|i| collect_bases(i, var, out))
        }
        _ => {}
    }
}

fn base_prime_root(base: &Expr) -> Option<Expr> {
    let r = exact_eval::constant_rational(base)?;
    if !r.is_positive() || r.is_one() {
        return None;
    }
    let gt_one = if r > Rat::one() {
        r
    } else {
        Rat::one().checked_div(&r).ok()?
    };
    let n = gt_one
        .is_integer()
        .then(|| gt_one.numer().to_i64())
        .flatten()?;
    for g in 2..=32_i64 {
        let mut acc = g;
        for _ in 2..=12 {
            acc = acc.checked_mul(g)?;
            if acc == n {
                return Some(Expr::int(g));
            }
            if acc > n {
                break;
            }
        }
    }
    None
}

fn try_quad_base(
    terms: &[(i8, &Expr)],
    cand: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Rat, UniPoly)> {
    let mut parsed = Vec::new();
    let mut c0 = Rat::zero();
    for &(sign, term) in terms {
        if let Some(r) = exact_eval::constant_rational(term) {
            let s = if sign < 0 { r.neg_val() } else { r };
            c0 = c0.checked_add(&s).ok()?;
            continue;
        }
        let (c, slope) = parse_exp_factor(term, cand, var)?;
        parsed.push((if sign < 0 { c.neg_val() } else { c }, slope));
    }
    let unit = parsed
        .iter()
        .map(|(_, s)| {
            if s.is_negative() {
                s.neg_val()
            } else {
                s.clone()
            }
        })
        .filter(|s| !s.is_zero())
        .min()?;
    let (mut cn, mut cz, mut c1, mut c2) = (Rat::zero(), c0, Rat::zero(), Rat::zero());
    for (c, s) in parsed {
        let ratio = s.checked_div(&unit).ok()?;
        let deg = ratio
            .is_integer()
            .then(|| ratio.numer().to_i64())
            .flatten()?;
        match deg {
            -1 => cn = cn.checked_add(&c).ok()?,
            0 => cz = cz.checked_add(&c).ok()?,
            1 => c1 = c1.checked_add(&c).ok()?,
            2 => c2 = c2.checked_add(&c).ok()?,
            _ => return None,
        }
    }
    let coeffs = if !cn.is_zero() {
        if !c2.is_zero() {
            return None;
        }
        vec![cn, cz, c1]
    } else if !c2.is_zero() {
        vec![cz, c1, c2]
    } else if !c1.is_zero() {
        vec![cz, c1]
    } else {
        return None;
    };
    let poly = UniPoly::from_coeffs(coeffs).ok()?;
    matches!(poly.degree(), Some(1 | 2)).then_some((cand.clone(), unit, poly))
}

fn try_two_base_homogeneous(terms: &[(i8, &Expr)], var: &SymbolId) -> Option<(Expr, Rat, UniPoly)> {
    let mut groups: Vec<(Rat, Rat)> = Vec::new();
    let mut common_slope: Option<Rat> = None;
    for &(sign, term) in terms {
        if matches!(term, Expr::Int(v) if v.is_zero()) {
            continue;
        }
        let (base_r, coeff, slope) = parse_own_base_factor(term, var)?;
        if let Some(ref s) = common_slope {
            if *s != slope {
                return None;
            }
        } else {
            common_slope = Some(slope);
        }
        let sc = if sign < 0 { coeff.neg_val() } else { coeff };
        if let Some(entry) = groups.iter_mut().find(|(b, _)| *b == base_r) {
            entry.1 = entry.1.checked_add(&sc).ok()?;
        } else {
            groups.push((base_r, sc));
        }
    }
    groups.retain(|(_, c)| !c.is_zero());
    let (Some(slope), [(b1, c1), (b2, c2)]) = (common_slope, groups.as_slice()) else {
        return None;
    };
    let ratio = b1.checked_div(b2).ok()?;
    if !ratio.is_positive() || ratio.is_one() {
        return None;
    }
    let poly = UniPoly::from_coeffs(vec![c2.clone(), c1.clone()]).ok()?;
    Some((rat_expr(&ratio), slope, poly))
}

fn flatten_mul_factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul_factors(i, out)),
        other => out.push(other),
    }
}

fn parse_own_base_factor(term: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let mut items = Vec::new();
    flatten_mul_factors(term, &mut items);
    let (mut coeff, mut pow) = (Rat::one(), None);
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = item
            && exact_eval::valid_exp_base(b)
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return None;
        }
    }
    let (base, exp) = pow?;
    let base_r = exact_eval::constant_rational(base)?;
    let poly = UniPoly::from_expr(exp, var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    let (slope, shift) = (poly.coeff(1), poly.coeff(0));
    if !shift.is_zero() {
        let si = shift
            .is_integer()
            .then(|| shift.numer().to_i64())
            .flatten()?;
        let si32 = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16)?;
        coeff = coeff.checked_mul(&base_r.checked_pow(si32).ok()?).ok()?;
    }
    Some((base_r, coeff, slope))
}

fn parse_exp_factor(term: &Expr, cand: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mut items = Vec::new();
    flatten_mul_factors(term, &mut items);
    let (mut coeff, mut pow) = (Rat::one(), None);
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = item
            && exact_eval::valid_exp_base(b)
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return None;
        }
    }
    let (base, exp) = pow?;
    let log_ratio = if base == cand {
        Rat::one()
    } else {
        let val = exact_eval::constant_expr_value(&Expr::log(base.clone(), cand.clone()))?;
        val.b().is_zero().then(|| val.a().clone())?
    };
    let poly = UniPoly::from_expr(exp, var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    let slope = poly.coeff(1).checked_mul(&log_ratio).ok()?;
    let shift = poly.coeff(0).checked_mul(&log_ratio).ok()?;
    if !shift.is_zero() {
        let si = shift
            .is_integer()
            .then(|| shift.numer().to_i64())
            .flatten()?;
        let si32 = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16)?;
        let br = exact_eval::constant_rational(cand)?;
        coeff = coeff.checked_mul(&br.checked_pow(si32).ok()?).ok()?;
    }
    Some((coeff, slope))
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
