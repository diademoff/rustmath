//! Closed complex multi-surd expression evaluator and negative-radical step rewriter.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::{Int, Rat};

use super::complex_multisurd::{ComplexMS, RealMS, num_err, rat_to_expr};

const MAX_DEPTH: usize = 64;

/// True when `expr` contains a closed even root of a strictly negative rational.
pub(crate) fn contains_neg_even_root(expr: &Expr) -> bool {
    contains_neg_even_root_depth(expr, 0)
}

fn contains_neg_even_root_depth(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            neg_const_rat(&args[0]).is_some() || contains_neg_even_root_depth(&args[0], depth + 1)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let even = as_i64(&args[0]).is_some_and(|n| n >= 2 && n % 2 == 0);
            (even && neg_const_rat(&args[1]).is_some())
                || contains_neg_even_root_depth(&args[1], depth + 1)
        }
        _ => expr.any_child(|c| contains_neg_even_root_depth(c, depth + 1)),
    }
}

/// Rewrites `sqrt(-r)` (for rational `r > 0`) to `i * sqrt(r)` for textbook steps.
pub(crate) fn rewrite_neg_sqrts(expr: &Expr) -> Option<Expr> {
    let (out, changed) = rewrite_neg_sqrts_inner(expr, 0);
    changed.then_some(out)
}

fn rewrite_neg_sqrts_inner(expr: &Expr, depth: usize) -> (Expr, bool) {
    if depth > MAX_DEPTH {
        return (expr.clone(), false);
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Some(pos) = neg_const_rat(&args[0]) {
                return (imag_sqrt(&pos), true);
            }
            let (a, c) = rewrite_neg_sqrts_inner(&args[0], depth + 1);
            (Expr::func(FuncKind::Sqrt, vec![a]), c)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && as_i64(&args[0]) == Some(2) => {
            if let Some(pos) = neg_const_rat(&args[1]) {
                return (imag_sqrt(&pos), true);
            }
            (expr.clone(), false)
        }
        Expr::Add(items) => map_list(items, depth, Expr::add),
        Expr::Mul(items) => map_list(items, depth, Expr::mul),
        Expr::Pow(b, e) => {
            let (b2, cb) = rewrite_neg_sqrts_inner(b, depth + 1);
            let (e2, ce) = rewrite_neg_sqrts_inner(e, depth + 1);
            (Expr::pow(b2, e2), cb || ce)
        }
        _ => (expr.clone(), false),
    }
}

fn imag_sqrt(pos: &Rat) -> Expr {
    Expr::mul(vec![
        Expr::func(FuncKind::Sqrt, vec![rat_to_expr(pos)]),
        Expr::constant(MathConst::I),
    ])
}

fn map_list(items: &[Expr], depth: usize, wrap: fn(Vec<Expr>) -> Expr) -> (Expr, bool) {
    let mut changed = false;
    let mapped = items
        .iter()
        .map(|x| {
            let (y, c) = rewrite_neg_sqrts_inner(x, depth + 1);
            changed |= c;
            y
        })
        .collect();
    (wrap(mapped), changed)
}

/// Evaluates a closed complex multi-surd expression to exact rectangular form.
pub(crate) fn eval_expr(expr: &Expr) -> Result<ComplexMS, Unsupported> {
    eval_depth(expr, 0)
}

fn eval_depth(expr: &Expr, depth: usize) -> Result<ComplexMS, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Ok(ComplexMS::real(RealMS::from_rat(Rat::from_int(v.clone())))),
        Expr::Rat(v) => Ok(ComplexMS::real(RealMS::from_rat(v.clone()))),
        Expr::Const(MathConst::I) => Ok(ComplexMS {
            re: RealMS::zero(),
            im: RealMS::from_rat(Rat::one()),
        }),
        Expr::Add(items) => items
            .iter()
            .try_fold(ComplexMS::real(RealMS::zero()), |acc, x| {
                acc.add(&eval_depth(x, next)?)
            }),
        Expr::Mul(items) => eval_mul(items, next),
        Expr::Pow(b, e) => {
            if let Some(p) = as_i64(e) {
                return eval_depth(b, next)?.pow_int(p);
            }
            if is_half(e) {
                return sqrt_ms(&eval_depth(b, next)?);
            }
            Err(Unsupported::OutOfScope("complex_unrepresentable"))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            sqrt_ms(&eval_depth(&args[0], next)?)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && as_i64(&args[0]) == Some(2) => {
            sqrt_ms(&eval_depth(&args[1], next)?)
        }
        Expr::Func(FuncKind::Conj, args) if args.len() == 1 => {
            let v = eval_depth(&args[0], next)?;
            Ok(ComplexMS {
                re: v.re,
                im: v.im.neg(),
            })
        }
        Expr::Func(FuncKind::Re, args) if args.len() == 1 => {
            Ok(ComplexMS::real(eval_depth(&args[0], next)?.re))
        }
        Expr::Func(FuncKind::Im, args) if args.len() == 1 => {
            Ok(ComplexMS::real(eval_depth(&args[0], next)?.im))
        }
        _ => Err(Unsupported::OutOfScope("complex_unrepresentable")),
    }
}

fn eval_mul(items: &[Expr], depth: usize) -> Result<ComplexMS, Unsupported> {
    let (mut num_even, mut den_even, mut rest) = (Vec::new(), Vec::new(), Vec::new());
    for item in items {
        if let Some((n, pos)) = extract_even_neg_root(item)
            && n > 2
        {
            num_even.push((n, pos));
        } else if let Expr::Pow(base, exp) = item
            && as_i64(exp) == Some(-1)
            && let Some((n, pos)) = extract_even_neg_root(base)
            && n > 2
        {
            den_even.push((n, pos));
        } else {
            rest.push(item);
        }
    }
    let mut acc = ComplexMS::real(RealMS::from_rat(Rat::one()));
    for item in rest {
        acc = acc.mul(&eval_depth(item, depth)?)?;
    }
    if num_even.len() != den_even.len() {
        return Err(Unsupported::OutOfScope("complex_unrepresentable"));
    }
    for (n, a) in num_even {
        let Some(pos_idx) = den_even.iter().position(|(m, _)| *m == n) else {
            return Err(Unsupported::OutOfScope("complex_unrepresentable"));
        };
        let (_, b) = den_even.remove(pos_idx);
        let ratio = a.checked_div(&b).map_err(num_err)?;
        let val = even_root_positive_rat(&ratio, n)?;
        acc = acc.mul(&ComplexMS::real(val))?;
    }
    Ok(acc)
}

fn extract_even_neg_root(expr: &Expr) -> Option<(i64, Rat)> {
    let Expr::Func(FuncKind::Root, args) = expr else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let n = as_i64(&args[0])?;
    if n < 2 || n % 2 != 0 {
        return None;
    }
    Some((n, neg_const_rat(&args[1])?))
}

fn even_root_positive_rat(ratio: &Rat, n: i64) -> Result<RealMS, Unsupported> {
    if n == 4 {
        let r1 = sqrt_pos_rat(ratio)?;
        if let Some(q) = r1.as_rat() {
            return sqrt_pos_rat(&q);
        }
    }
    Err(Unsupported::OutOfScope("complex_unrepresentable"))
}

fn sqrt_ms(val: &ComplexMS) -> Result<ComplexMS, Unsupported> {
    if !val.im.is_zero() {
        return Err(Unsupported::OutOfScope("complex_unrepresentable"));
    }
    let Some(r) = val.re.as_rat() else {
        return Err(Unsupported::OutOfScope("complex_unrepresentable"));
    };
    if r.is_negative() {
        Ok(ComplexMS {
            re: RealMS::zero(),
            im: sqrt_pos_rat(&r.neg_val())?,
        })
    } else {
        Ok(ComplexMS::real(sqrt_pos_rat(&r)?))
    }
}

fn sqrt_pos_rat(r: &Rat) -> Result<RealMS, Unsupported> {
    if r.is_zero() {
        return Ok(RealMS::zero());
    }
    let p = r
        .numer()
        .to_i64()
        .ok_or(Unsupported::OutOfScope("complex_multisurd_overflow"))?;
    let q = r
        .denom()
        .to_i64()
        .ok_or(Unsupported::OutOfScope("complex_multisurd_overflow"))?;
    let prod = p
        .checked_mul(q)
        .ok_or(Unsupported::OutOfScope("complex_multisurd_overflow"))?;
    let (sq, sqfree) = split_squarefree(prod);
    let coeff = Rat::from_i64(sq)
        .checked_div(&Rat::from_i64(q))
        .map_err(num_err)?;
    Ok(RealMS::single(sqfree, coeff))
}

fn split_squarefree(mut n: i64) -> (i64, i64) {
    let (mut sq, mut f) = (1i64, 2i64);
    while f.saturating_mul(f) <= n {
        while n % (f * f) == 0 {
            sq *= f;
            n /= f * f;
        }
        f += if f == 2 { 1 } else { 2 };
    }
    (sq, n)
}

fn neg_const_rat(expr: &Expr) -> Option<Rat> {
    let r = eval_rat_const(expr, 0)?;
    r.is_negative().then(|| r.neg_val())
}

fn eval_rat_const(expr: &Expr, depth: usize) -> Option<Rat> {
    if depth > 16 {
        return None;
    }
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |acc, x| {
            acc.checked_add(&eval_rat_const(x, depth + 1)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(Rat::one(), |acc, x| {
            acc.checked_mul(&eval_rat_const(x, depth + 1)?).ok()
        }),
        Expr::Pow(b, e) => {
            let base = eval_rat_const(b, depth + 1)?;
            let exp = i32::try_from(as_i64(e)?).ok()?;
            base.checked_pow(exp).ok()
        }
        _ => None,
    }
}

fn as_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        Expr::Rat(v) if v.is_integer() => v.numer().to_i64(),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1i64, |acc, x| acc.checked_mul(as_i64(x)?)),
        _ => None,
    }
}

fn is_half(expr: &Expr) -> bool {
    matches!(expr, Expr::Rat(v) if v.numer().is_one() && v.denom() == Int::from_i64(2))
}
