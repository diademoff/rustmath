//! Independent TCB verifier for exact real number comparisons `compare(a, b)`.
//!
//! Never calls the solver or canonicalizer; proves ordering strictly via exact
//! rational/surd arithmetic, positive power lifting, and sign-preserving squaring.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{BaseSet, Expr, FuncKind, RelOp, Step, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval::constant_expr_value;
use super::obligations::VerificationContext;

const MAX_COMPARE_DEPTH: usize = 6;

/// Verifies a step inside a `compare(lhs, rhs)` proof.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<(), VerifyFailure>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = ctx.original_problem
    else {
        return None;
    };
    if !matches!(name.as_str(), "compare" | "compare_real") || args.len() != 2 {
        return None;
    }
    if ctx.active_domain.base_set != BaseSet::Real {
        return Some(Err(VerifyFailure::NonZeroResidual));
    }
    let lhs = &args[0];
    let rhs = &args[1];
    if !lhs.free_symbols().is_empty() || !rhs.free_symbols().is_empty() {
        return Some(Err(VerifyFailure::NonZeroResidual));
    }
    let Some(expected_ord) = prove_real_ordering(lhs, rhs, 0) else {
        return Some(Err(VerifyFailure::NonZeroResidual));
    };
    if let Expr::FuncCall {
        name: n2,
        order: 0,
        args: a2,
    } = &step.after
        && matches!(n2.as_str(), "compare" | "compare_real")
        && a2.len() == 2
    {
        let ok = prove_real_ordering(&a2[0], &a2[1], 0) == Some(expected_ord);
        return Some(if ok {
            Ok(())
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    if let Expr::Rel(op, l2, r2) = &step.after {
        let want_op = match expected_ord {
            Ordering::Less => RelOp::Lt,
            Ordering::Equal => RelOp::Eq,
            Ordering::Greater => RelOp::Gt,
        };
        let same_sides = l2.as_ref() == lhs && r2.as_ref() == rhs;
        let ok = *op == want_op && same_sides;
        return Some(if ok {
            Ok(())
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    Some(Err(VerifyFailure::NonZeroResidual))
}

/// Independently proves `lhs < rhs`, `lhs = rhs`, or `lhs > rhs` for closed real expressions.
pub(crate) fn prove_real_ordering(lhs: &Expr, rhs: &Expr, depth: usize) -> Option<Ordering> {
    if depth > MAX_COMPARE_DEPTH {
        return None;
    }
    if let (Some(a), Some(b)) = (constant_expr_value(lhs), constant_expr_value(rhs)) {
        return a.cmp_real(&b).ok();
    }
    if let Some(ord) = compare_root_powers(lhs, rhs) {
        return Some(ord);
    }
    if let Some(ord) = compare_by_squaring_sums(lhs, rhs, depth) {
        return Some(ord);
    }
    compare_via_diff_surd(lhs, rhs)
}

fn compare_via_diff_surd(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let val = constant_expr_value(&diff)?;
    val.sign_real().ok()
}

fn neg_surd(s: &QuadSurd) -> Option<QuadSurd> {
    QuadSurd::from_rat(&Rat::zero()).checked_sub(s).ok()
}

/// Extracts `(sign_is_neg, degree, positive_radicand)` representing `±rad^(1/deg)` for exact `Rat` `rad > 0`.
fn as_pure_nth_root(expr: &Expr) -> Option<(bool, u64, Rat)> {
    if let Some(s) = constant_expr_value(expr) {
        let sign = s.sign_real().ok()?;
        if sign == Ordering::Equal {
            return Some((false, 1, Rat::zero()));
        }
        let neg = sign == Ordering::Less;
        let abs_s = if neg { neg_surd(&s)? } else { s };
        if abs_s.b().is_zero() {
            return Some((neg, 1, abs_s.a().clone()));
        }
        let sq = abs_s.checked_mul(&abs_s).ok()?;
        if sq.b().is_zero() {
            return Some((neg, 2, sq.a().clone()));
        }
        return None;
    }
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = as_small_root_deg(&args[0])?;
            let (in_neg, in_deg, r) = as_pure_nth_root(&args[1])?;
            let total_deg = deg.checked_mul(in_deg)?;
            if total_deg > 60 {
                return None;
            }
            if in_neg {
                if deg % 2 == 0 {
                    return None;
                }
                return Some((true, total_deg, r));
            }
            Some((false, total_deg, r))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (in_neg, in_deg, r) = as_pure_nth_root(&args[0])?;
            if in_neg {
                return None;
            }
            let total_deg = in_deg.checked_mul(2)?;
            if total_deg > 60 {
                return None;
            }
            Some((false, total_deg, r))
        }
        Expr::Mul(items) => combine_root_product(items),
        _ => None,
    }
}

fn combine_root_product(items: &[Expr]) -> Option<(bool, u64, Rat)> {
    let mut neg = false;
    let mut deg = 1u64;
    let mut rad = Rat::one();
    for item in items {
        let (in_neg, in_deg, in_rad) = as_pure_nth_root(item)?;
        if in_rad.is_zero() {
            return Some((false, 1, Rat::zero()));
        }
        neg ^= in_neg;
        let l = lcm_u64(deg, in_deg)?;
        if l > 60 {
            return None;
        }
        let p1 = u32::try_from(l / deg).ok()?;
        let p2 = u32::try_from(l / in_deg).ok()?;
        rad = pow_rat(&rad, p1)?
            .checked_mul(&pow_rat(&in_rad, p2)?)
            .ok()?;
        deg = l;
    }
    Some((neg, deg, rad))
}

fn compare_root_powers(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    let (nl, dl, rl) = as_pure_nth_root(lhs)?;
    let (nr, dr, rr) = as_pure_nth_root(rhs)?;
    if rl.is_zero() && rr.is_zero() {
        return Some(Ordering::Equal);
    }
    if nl != nr {
        return Some(if nl {
            Ordering::Less
        } else {
            Ordering::Greater
        });
    }
    let l = lcm_u64(dl, dr)?;
    if l > 60 {
        return None;
    }
    let pl = u32::try_from(l / dl).ok()?;
    let pr = u32::try_from(l / dr).ok()?;
    let vl = pow_rat(&rl, pl)?;
    let vr = pow_rat(&rr, pr)?;
    let mag_ord = vl.cmp(&vr);
    Some(if nl { mag_ord.reverse() } else { mag_ord })
}

/// Proves ordering of sums/differences of positive quadratic surds by isolating positive sides and squaring.
fn compare_by_squaring_sums(lhs: &Expr, rhs: &Expr, depth: usize) -> Option<Ordering> {
    let (pos_l, pos_r) = separate_positive_terms(lhs, rhs)?;
    let (sl, sr) = (sum_nonneg_terms(&pos_l), sum_nonneg_terms(&pos_r));
    if sl.is_empty() && sr.is_empty() {
        return Some(Ordering::Equal);
    }
    if sl.is_empty() {
        return Some(Ordering::Less);
    }
    if sr.is_empty() {
        return Some(Ordering::Greater);
    }
    if sl.len() > 3 || sr.len() > 3 {
        return None;
    }
    let sq_l = expand_square_terms(&sl)?;
    let sq_r = expand_square_terms(&sr)?;
    let (rem_l, rem_r) = cancel_rational_parts(&sq_l, &sq_r)?;
    if rem_l.is_empty() && rem_r.is_empty() {
        return Some(Ordering::Equal);
    }
    if rem_l.is_empty() {
        return Some(Ordering::Less);
    }
    if rem_r.is_empty() {
        return Some(Ordering::Greater);
    }
    let next_l = sum_expr(&rem_l);
    let next_r = sum_expr(&rem_r);
    prove_real_ordering(&next_l, &next_r, depth + 1)
}

fn separate_positive_terms(lhs: &Expr, rhs: &Expr) -> Option<(Vec<QuadSurd>, Vec<QuadSurd>)> {
    let mut pos_l = Vec::new();
    let mut pos_r = Vec::new();
    collect_signed_surds(lhs, false, &mut pos_l, &mut pos_r)?;
    collect_signed_surds(rhs, true, &mut pos_l, &mut pos_r)?;
    Some((pos_l, pos_r))
}

fn collect_signed_surds(
    expr: &Expr,
    on_rhs: bool,
    pos_l: &mut Vec<QuadSurd>,
    pos_r: &mut Vec<QuadSurd>,
) -> Option<()> {
    match expr {
        Expr::Add(items) => {
            for item in items {
                collect_signed_surds(item, on_rhs, pos_l, pos_r)?;
            }
            Some(())
        }
        other => {
            let val = constant_expr_value(other)?;
            match val.sign_real().ok()? {
                Ordering::Equal => Some(()),
                Ordering::Greater => {
                    if on_rhs {
                        pos_r.push(val);
                    } else {
                        pos_l.push(val);
                    }
                    Some(())
                }
                Ordering::Less => {
                    let mag = neg_surd(&val)?;
                    if on_rhs {
                        pos_l.push(mag);
                    } else {
                        pos_r.push(mag);
                    }
                    Some(())
                }
            }
        }
    }
}

fn sum_nonneg_terms(terms: &[QuadSurd]) -> Vec<QuadSurd> {
    let mut rat_acc = Rat::zero();
    let mut out = Vec::new();
    for t in terms {
        if t.b().is_zero() {
            if let Ok(sum) = rat_acc.checked_add(t.a()) {
                rat_acc = sum;
            }
        } else {
            out.push(t.clone());
        }
    }
    if !rat_acc.is_zero() {
        out.insert(0, QuadSurd::from_rat(&rat_acc));
    }
    out
}

fn expand_square_terms(terms: &[QuadSurd]) -> Option<(Rat, Vec<QuadSurd>)> {
    let mut rat_part = Rat::zero();
    let mut rads = Vec::new();
    let two = QuadSurd::from_rat(&Rat::from_int(Int::from_i64(2)));
    for (i, a) in terms.iter().enumerate() {
        let sq = a.checked_mul(a).ok()?;
        push_surd_piece(&sq, &mut rat_part, &mut rads)?;
        for b in terms.iter().skip(i + 1) {
            let cross = two.checked_mul(a).ok()?.checked_mul(b).ok()?;
            push_surd_piece(&cross, &mut rat_part, &mut rads)?;
        }
    }
    Some((rat_part, rads))
}

fn push_surd_piece(s: &QuadSurd, rat_part: &mut Rat, rads: &mut Vec<QuadSurd>) -> Option<()> {
    if s.b().is_zero() {
        *rat_part = rat_part.checked_add(s.a()).ok()?;
        return Some(());
    }
    if !s.a().is_zero() {
        *rat_part = rat_part.checked_add(s.a()).ok()?;
        let pure = s.checked_sub(&QuadSurd::from_rat(s.a())).ok()?;
        rads.push(pure);
    } else {
        rads.push(s.clone());
    }
    Some(())
}

fn cancel_rational_parts(
    l: &(Rat, Vec<QuadSurd>),
    r: &(Rat, Vec<QuadSurd>),
) -> Option<(Vec<QuadSurd>, Vec<QuadSurd>)> {
    let mut out_l = l.1.clone();
    let mut out_r = r.1.clone();
    match l.0.cmp(&r.0) {
        Ordering::Greater => {
            out_l.push(QuadSurd::from_rat(&l.0.checked_sub(&r.0).ok()?));
        }
        Ordering::Less => {
            out_r.push(QuadSurd::from_rat(&r.0.checked_sub(&l.0).ok()?));
        }
        Ordering::Equal => {}
    }
    Some((out_l, out_r))
}

fn sum_expr(terms: &[QuadSurd]) -> Expr {
    let items: Vec<Expr> = terms.iter().map(QuadSurd::to_expr).collect();
    if items.len() == 1 {
        items[0].clone()
    } else {
        Expr::add(items)
    }
}

fn as_small_root_deg(expr: &Expr) -> Option<u64> {
    let Expr::Int(i) = expr else { return None };
    let v = i.to_i64()?;
    (2..=12).contains(&v).then_some(v as u64)
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn lcm_u64(a: u64, b: u64) -> Option<u64> {
    let g = gcd_u64(a, b);
    if g == 0 {
        return None;
    }
    (a / g).checked_mul(b)
}

fn pow_rat(base: &Rat, exp: u32) -> Option<Rat> {
    let mut acc = Rat::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base).ok()?;
    }
    Some(acc)
}
