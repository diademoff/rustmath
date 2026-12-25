//! Independent TCB verification for strictly monotone 1-variable equations.
#![forbid(unsafe_code)]

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, Step, StepKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exact_eval;
use super::obligations::VerificationContext;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mono {
    Const,
    Inc,
    Dec,
}

/// Independently verifies that `ctx.original_problem` is strictly monotone on its
/// intrinsic domain and that the claimed single root is an exact zero in that domain.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    verify_inner(ctx, step).is_some()
}

fn verify_inner(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
    {
        return None;
    }
    let var = ctx.target_var?;
    let Expr::Rel(RelOp::Eq, lhs, rhs) = ctx.original_problem else {
        return None;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    let [root] = roots.as_slice() else {
        return None;
    };
    if root.multiplicity != 1 {
        return None;
    }
    let root_r = exact_eval::constant_rational(&root.expr)?;
    let (lo, hi) = intrinsic_interval(ctx.original_problem, var);
    if lo.as_ref().is_some_and(|l| &root_r < l) || hi.as_ref().is_some_and(|h| &root_r > h) {
        return None;
    }
    let diff = Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]);
    let dir = mono_dir(&diff, var, lo.as_ref(), hi.as_ref())?;
    if dir == Mono::Const {
        return None;
    }
    let val = eval_rat_point(&diff, var, &root_r)?;
    val.is_zero().then_some(())
}

fn intrinsic_interval(e: &Expr, var: &SymbolId) -> (Option<Rat>, Option<Rat>) {
    let (mut lo, mut hi) = (None, None);
    walk_bounds(e, var, &mut lo, &mut hi);
    (lo, hi)
}

fn walk_bounds(e: &Expr, var: &SymbolId, lo: &mut Option<Rat>, hi: &mut Option<Rat>) {
    if let Expr::Func(FuncKind::Sqrt, args) = e
        && let [rad] = args.as_slice()
        && rad.free_symbols().contains(var)
        && let Ok(Some(up)) = UniPoly::from_expr(rad, var)
        && up.degree() == Some(1)
        && let Ok(root) = up.coeff(0).neg_val().checked_div(&up.coeff(1))
    {
        if up.coeff(1).is_positive() {
            if lo.as_ref().is_none_or(|prev| &root > prev) {
                *lo = Some(root);
            }
        } else if hi.as_ref().is_none_or(|prev| &root < prev) {
            *hi = Some(root);
        }
    }
    let _ = e.any_child(|c| {
        walk_bounds(c, var, lo, hi);
        false
    });
}

fn combine_add(a: Mono, b: Mono) -> Option<Mono> {
    match (a, b) {
        (Mono::Const, x) | (x, Mono::Const) => Some(x),
        (Mono::Inc, Mono::Inc) => Some(Mono::Inc),
        (Mono::Dec, Mono::Dec) => Some(Mono::Dec),
        _ => None,
    }
}

fn flip_mono(m: Mono) -> Mono {
    match m {
        Mono::Const => Mono::Const,
        Mono::Inc => Mono::Dec,
        Mono::Dec => Mono::Inc,
    }
}

fn mono_dir(e: &Expr, var: &SymbolId, lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Mono> {
    if !e.free_symbols().contains(var) {
        return Some(Mono::Const);
    }
    match e {
        Expr::Symbol(s) if s == var => Some(Mono::Inc),
        Expr::Add(xs) => xs.iter().try_fold(Mono::Const, |acc, x| {
            combine_add(acc, mono_dir(x, var, lo, hi)?)
        }),
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut var_item: Option<&Expr> = None;
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if var_item.is_none() {
                    var_item = Some(x);
                } else {
                    return None;
                }
            }
            if coeff.is_zero() {
                return Some(Mono::Const);
            }
            let inner = mono_dir(var_item?, var, lo, hi)?;
            Some(if coeff.is_positive() {
                inner
            } else {
                flip_mono(inner)
            })
        }
        Expr::Pow(b, exp) => {
            if let Expr::Int(k) = exp.as_ref()
                && let Some(ki) = k.to_i64()
                && ki > 0
                && ki % 2 != 0
            {
                return mono_dir(b, var, lo, hi);
            }
            if let Some(br) = exact_eval::constant_rational(b)
                && br.is_positive()
                && !br.is_one()
            {
                let em = mono_dir(exp, var, lo, hi)?;
                return Some(if br > Rat::one() { em } else { flip_mono(em) });
            }
            None
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => poly_mono_on(&args[0], var, lo, hi),
        _ => None,
    }
}

fn poly_mono_on(e: &Expr, var: &SymbolId, lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Mono> {
    if let Some(m) = mono_dir(e, var, lo, hi) {
        return Some(m);
    }
    let up = UniPoly::from_expr(e, var).ok()??;
    if up.degree() != Some(2) {
        return None;
    }
    let (a, b) = (up.coeff(2), up.coeff(1));
    let vertex = b
        .neg_val()
        .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    if a.is_positive() {
        if lo.is_some_and(|l| l >= &vertex) {
            return Some(Mono::Inc);
        }
        if hi.is_some_and(|h| h <= &vertex) {
            return Some(Mono::Dec);
        }
    } else if a.is_negative() {
        if lo.is_some_and(|l| l >= &vertex) {
            return Some(Mono::Dec);
        }
        if hi.is_some_and(|h| h <= &vertex) {
            return Some(Mono::Inc);
        }
    }
    None
}

fn eval_rat_point(e: &Expr, var: &SymbolId, val: &Rat) -> Option<QuadSurd> {
    match e {
        Expr::Int(n) => Some(QuadSurd::from_rat(&Rat::from_int(n.clone()))),
        Expr::Rat(r) => Some(QuadSurd::from_rat(r)),
        Expr::Symbol(s) if s == var => Some(QuadSurd::from_rat(val)),
        Expr::Add(xs) => {
            let mut acc = QuadSurd::from_rat(&Rat::zero());
            for x in xs {
                acc = acc.checked_add(&eval_rat_point(x, var, val)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = QuadSurd::from_rat(&Rat::one());
            for x in xs {
                acc = acc.checked_mul(&eval_rat_point(x, var, val)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, exp) => {
            let bv = eval_rat_point(b, var, val)?;
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let ki = k.to_i64()?;
            if bv.b().is_zero() {
                let r = bv.a();
                if r.is_zero() && ki > 0 {
                    return Some(QuadSurd::from_rat(&Rat::zero()));
                }
                if r.is_one() {
                    return Some(QuadSurd::from_rat(&Rat::one()));
                }
                if *r == Rat::from_i64(-1) {
                    return Some(QuadSurd::from_rat(&Rat::from_i64(if ki % 2 == 0 {
                        1
                    } else {
                        -1
                    })));
                }
            }
            if !(-12..=12).contains(&ki) {
                return None;
            }
            if ki >= 0 {
                bv.checked_pow(ki as u32).ok()
            } else {
                QuadSurd::from_rat(&Rat::one())
                    .checked_div(&bv.checked_pow(ki.unsigned_abs() as u32).ok()?)
                    .ok()
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = eval_rat_point(&args[0], var, val)?;
            if !inner.b().is_zero() || inner.a().is_negative() {
                return None;
            }
            QuadSurd::from_sqrt_rat(inner.a()).ok()
        }
        _ => None,
    }
}
