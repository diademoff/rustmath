//! Deterministic alternative representations (mixed numbers and decimals)
//! derived directly from verified solver [`Answer`] values.

use math_core::num::{Int, Rat};
use math_core::{Answer, Expr, FuncKind, MathConst, Root};

/// Derives deduplicated alternative display forms (mixed fractions, exact
/// terminating decimals, or 6-decimal approximations) for `answer`.
#[must_use]
pub fn alternative_forms(answer: &Answer, rendered_answer: &str) -> Vec<String> {
    let raw = match answer {
        Answer::Expr(expr) => expr_forms(expr),
        Answer::RootSet { roots, .. } if roots.len() == 1 => expr_forms(&roots[0].expr),
        Answer::RootSet { roots, .. } if (2..=4).contains(&roots.len()) => {
            root_set_forms(roots).unwrap_or_default()
        }
        Answer::Complex(form) => match expr_forms(&form.rectangular) {
            out if out.is_empty() => expr_forms(&form.modulus),
            out => out,
        },
        Answer::Series(value) => value.sum.as_ref().map(expr_forms).unwrap_or_default(),
        Answer::Eigen(result) if !result.pairs.is_empty() && result.pairs.len() <= 4 => result
            .pairs
            .iter()
            .map(|pair| {
                expr_forms(&pair.eigenvalue)
                    .into_iter()
                    .find(|item| item.starts_with('≈'))
            })
            .collect::<Option<Vec<_>>>()
            .unwrap_or_default(),
        _ => Vec::new(),
    };
    let mut out = Vec::new();
    for item in raw {
        if !item.is_empty() && item != rendered_answer && !out.contains(&item) {
            out.push(item);
        }
    }
    out
}

fn expr_forms(expr: &Expr) -> Vec<String> {
    match expr {
        Expr::Int(_) => Vec::new(),
        Expr::Rat(rat) => {
            let mut forms = mixed_fraction(rat).into_iter().collect::<Vec<_>>();
            if let Some((dec, approx)) = rational_decimal(rat) {
                forms.push(if approx { format!("≈ {dec}") } else { dec });
            }
            forms
        }
        _ => eval_f64(expr)
            .and_then(format_f64_digits)
            .map(|dec| vec![format!("≈ {dec}")])
            .unwrap_or_default(),
    }
}

fn root_set_forms(roots: &[Root]) -> Option<Vec<String>> {
    let (mut mixed, mut decs) = (Vec::new(), Vec::new());
    let (mut has_mixed, mut has_non_int, mut any_approx) = (false, false, false);
    for root in roots {
        match &root.expr {
            Expr::Int(n) => {
                mixed.push(n.to_string());
                decs.push(n.to_string());
            }
            Expr::Rat(rat) => {
                has_non_int = true;
                let (dec, approx) = rational_decimal(rat)?;
                any_approx |= approx;
                let m = mixed_fraction(rat).inspect(|_| has_mixed = true);
                mixed.push(m.unwrap_or_else(|| rat.to_string()));
                decs.push(dec);
            }
            other => {
                let dec = eval_f64(other).and_then(format_f64_digits)?;
                (has_non_int, any_approx) = (true, true);
                mixed.push(other.to_string());
                decs.push(dec);
            }
        }
    }
    if !has_non_int {
        return None;
    }
    let mut out = has_mixed
        .then(|| mixed.join(", "))
        .into_iter()
        .collect::<Vec<_>>();
    let joined = decs.join(", ");
    out.push(if any_approx {
        format!("≈ {joined}")
    } else {
        joined
    });
    Some(out)
}

fn mixed_fraction(rat: &Rat) -> Option<String> {
    let (q, abs_p) = (rat.denom(), rat.numer().abs());
    if q.is_one() || abs_p <= q {
        return None;
    }
    let whole = abs_p.checked_div_euclid(&q).ok()?;
    let rem = abs_p.checked_rem_euclid(&q).ok()?;
    if whole.is_zero() || rem.is_zero() {
        return None;
    }
    let sign = if rat.is_negative() { "-" } else { "" };
    Some(format!("{sign}{whole} {rem}/{q}"))
}

fn rational_decimal(rat: &Rat) -> Option<(String, bool)> {
    let (q, abs_p) = (rat.denom(), rat.numer().abs());
    let sign = if rat.is_negative() { "-" } else { "" };
    let mut rem_q = q.clone();
    let k = strip_factor(&mut rem_q, 2).max(strip_factor(&mut rem_q, 5));
    if rem_q.is_one() && (1..=12).contains(&k) {
        let scale = Int::from_u64(10).checked_pow(k).ok()?;
        let total = abs_p
            .checked_mul(&scale)
            .ok()?
            .checked_div_euclid(&q)
            .ok()?;
        return Some((format_scaled(sign, &total, &scale, k as usize), false));
    }
    let scale = Int::from_u64(1_000_000);
    let two_q = q.checked_add(&q).ok()?;
    let total = abs_p
        .checked_mul(&Int::from_u64(2_000_000))
        .ok()?
        .checked_add(&q)
        .ok()?
        .checked_div_euclid(&two_q)
        .ok()?;
    (!total.is_zero()).then(|| (format_scaled(sign, &total, &scale, 6), true))
}

fn strip_factor(n: &mut Int, prime: u64) -> u32 {
    let d = Int::from_u64(prime);
    let mut count = 0u32;
    while let Ok(Some(next)) = n.checked_div_exact(&d) {
        *n = next;
        count = count.saturating_add(1);
    }
    count
}

fn format_scaled(sign: &str, total: &Int, scale: &Int, width: usize) -> String {
    let whole = total
        .checked_div_euclid(scale)
        .unwrap_or_else(|_| Int::zero());
    let frac = total
        .checked_rem_euclid(scale)
        .unwrap_or_else(|_| Int::zero())
        .to_string();
    let padded = format!("{}{frac}", "0".repeat(width.saturating_sub(frac.len())));
    let trimmed = padded.trim_end_matches('0');
    if trimmed.is_empty() {
        format!("{sign}{whole}")
    } else {
        format!("{sign}{whole}.{trimmed}")
    }
}

fn int_to_f64(v: &Int) -> Option<f64> {
    v.to_i64()
        .map(|n| n as f64)
        .or_else(|| v.to_string().parse::<f64>().ok())
}

fn eval_f64(expr: &Expr) -> Option<f64> {
    let val = match expr {
        Expr::Int(n) => int_to_f64(n)?,
        Expr::Rat(r) => int_to_f64(&r.numer())? / int_to_f64(&r.denom())?,
        Expr::Const(MathConst::Pi) => std::f64::consts::PI,
        Expr::Const(MathConst::E) => std::f64::consts::E,
        Expr::Add(ts) => ts.iter().try_fold(0.0, |acc, t| Some(acc + eval_f64(t)?))?,
        Expr::Mul(fs) => fs.iter().try_fold(1.0, |acc, f| Some(acc * eval_f64(f)?))?,
        Expr::Pow(b, e) => {
            let (bv, ev) = (eval_f64(b)?, eval_f64(e)?);
            if bv < 0.0 && (ev.round() - ev).abs() > 1e-12 {
                return None;
            }
            bv.powf(ev)
        }
        Expr::Func(kind, args) => eval_func(*kind, args)?,
        _ => return None,
    };
    val.is_finite().then_some(val)
}

fn eval_func(kind: FuncKind, args: &[Expr]) -> Option<f64> {
    let a = eval_f64(args.first()?)?;
    let val = match (kind, args) {
        (FuncKind::Sqrt, [_]) if a >= 0.0 => a.sqrt(),
        (FuncKind::Abs, [_]) => a.abs(),
        (FuncKind::Root, [_, r_expr]) => {
            let r = eval_f64(r_expr)?;
            let odd = (a.round() - a).abs() <= 1e-12 && (a.round() as i64) % 2 != 0;
            if a == 0.0 || (r < 0.0 && !odd) {
                return None;
            }
            if r >= 0.0 {
                r.powf(1.0 / a)
            } else {
                -(-r).powf(1.0 / a)
            }
        }
        (FuncKind::Ln, [_]) if a > 0.0 => a.ln(),
        (FuncKind::Log10, [_]) if a > 0.0 => a.log10(),
        (FuncKind::Log, [_, b_expr]) => {
            let b = eval_f64(b_expr)?;
            if a <= 0.0 || b <= 0.0 || (b - 1.0).abs() < 1e-12 {
                return None;
            }
            a.ln() / b.ln()
        }
        (FuncKind::Sin, [_]) => a.sin(),
        (FuncKind::Cos, [_]) => a.cos(),
        (FuncKind::Tan, [_]) => a.tan(),
        (FuncKind::Cot, [_]) if a.tan() != 0.0 => 1.0 / a.tan(),
        (FuncKind::Asin, [_]) if (-1.0..=1.0).contains(&a) => a.asin(),
        (FuncKind::Acos, [_]) if (-1.0..=1.0).contains(&a) => a.acos(),
        (FuncKind::Atan, [_]) => a.atan(),
        (FuncKind::Sinh, [_]) => a.sinh(),
        (FuncKind::Cosh, [_]) => a.cosh(),
        (FuncKind::Tanh, [_]) => a.tanh(),
        (FuncKind::Sign, [_]) => {
            if a == 0.0 {
                0.0
            } else {
                a.signum()
            }
        }
        _ => return None,
    };
    val.is_finite().then_some(val)
}

fn format_f64_digits(val: f64) -> Option<String> {
    if !val.is_finite() || val.abs() >= 1e15 {
        return None;
    }
    let rounded = if val.abs() < 0.5e-6 { 0.0 } else { val };
    let raw = format!("{rounded:.6}");
    let sign = if rounded != 0.0 && raw.starts_with('-') {
        "-"
    } else {
        ""
    };
    let trimmed = raw
        .trim_start_matches('-')
        .trim_end_matches('0')
        .trim_end_matches('.');
    Some(format!("{sign}{trimmed}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use math_core::MathConst;
    use math_core::verify::fixtures::{root, root_set};
    fn f(e: Expr, r: &str) -> Vec<String> {
        alternative_forms(&Answer::Expr(e), r)
    }
    fn rs(es: Vec<Expr>, r: &str) -> Vec<String> {
        alternative_forms(&root_set(es.into_iter().map(|e| root(e, 1)).collect()), r)
    }
    fn sq(n: i64) -> Expr {
        Expr::func(FuncKind::Sqrt, vec![Expr::int(n)])
    }
    fn half(e: Expr) -> Expr {
        Expr::mul(vec![Expr::rat(1, 2), e])
    }
    #[test]
    fn improper_pos() {
        assert_eq!(f(Expr::rat(7, 2), "7/2"), ["3 1/2", "3.5"]);
    }
    #[test]
    fn improper_neg() {
        assert_eq!(f(Expr::rat(-7, 2), "-7/2"), ["-3 1/2", "-3.5"]);
    }
    #[test]
    fn proper_exact() {
        assert_eq!(f(Expr::rat(1, 8), "1/8"), ["0.125"]);
        assert_eq!(f(Expr::rat(1, 40), "1/40"), ["0.025"]);
    }
    #[test]
    fn repeating() {
        assert_eq!(f(Expr::rat(1, 3), "1/3"), ["≈ 0.333333"]);
        assert_eq!(f(Expr::rat(-2, 3), "-2/3"), ["≈ -0.666667"]);
    }
    #[test]
    fn improper_rep() {
        assert_eq!(f(Expr::rat(10, 3), "10/3"), ["3 1/3", "≈ 3.333333"]);
    }
    #[test]
    fn int_and_sym() {
        assert!(f(Expr::int(5), "5").is_empty());
        assert!(f(Expr::mul(vec![Expr::int(2), Expr::sym("x")]), "2x").is_empty());
    }
    #[test]
    fn sqrt_two() {
        assert_eq!(f(sq(2), "sqrt(2)"), ["≈ 1.414214"]);
    }
    #[test]
    fn golden_ratio() {
        assert_eq!(
            f(half(Expr::add(vec![Expr::int(1), sq(5)])), "phi"),
            ["≈ 1.618034"]
        );
    }
    #[test]
    fn pi_and_ln() {
        assert_eq!(
            f(half(Expr::constant(MathConst::Pi)), "pi/2"),
            ["≈ 1.570796"]
        );
        assert_eq!(f(Expr::ln(Expr::int(2)), "ln(2)"), ["≈ 0.693147"]);
    }
    #[test]
    fn single_root() {
        assert_eq!(rs(vec![Expr::rat(7, 2)], "7/2"), ["3 1/2", "3.5"]);
    }
    #[test]
    fn multi_root_exact() {
        assert_eq!(
            rs(vec![Expr::rat(3, 2), Expr::int(-2)], "3/2, -2"),
            ["1 1/2, -2", "1.5, -2"]
        );
    }
    #[test]
    fn multi_root_irrat() {
        let (r1, r2) = (
            half(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), sq(5)]),
            ])),
            half(Expr::add(vec![Expr::int(1), sq(5)])),
        );
        assert_eq!(rs(vec![r1, r2], "r"), ["≈ -0.618034, 1.618034"]);
    }
    #[test]
    fn dedup_and_non_real() {
        assert!(rs(vec![Expr::int(-2), Expr::int(3)], "-2, 3").is_empty());
        assert_eq!(f(Expr::rat(7, 2), "3 1/2"), ["3.5"]);
        assert!(f(sq(-1), "sqrt(-1)").is_empty());
        assert!(f(Expr::constant(MathConst::I), "i").is_empty());
    }
}
