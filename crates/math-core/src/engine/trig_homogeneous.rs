//! Generalized homogeneous and rational-tangent trigonometric equations in `u = k*x`.
//!
//! Reduces quadrant-shifted angles (`f(q*pi/2 ± m*u)`), expands double angles
//! (`sin(2u) = 2sc`, `cos(2u) = c^2 - s^2`), clears `tan/cot/sec/csc` denominators
//! while tracking excluded poles, homogenizes same-parity terms with `s^2 + c^2 = 1`,
//! and solves the resulting degree `1..=4` polynomial in `t = tan(u)`.
#![forbid(unsafe_code)]

use super::trig_hom_proj::{
    Poles, RatSC, base_frequency, const_rat, homogenize_to_tan_poly, mark_poly_pole, neg_poly,
    parse_angle, parse_quarter_angle, sin_cos_for,
};
use super::{ineq_roots, kernels, m3_trig_eq, m3_trig_steps};
use crate::ast::{Expr, FuncKind, MathConst, Obligation, RelOp, StepKind, SymbolId};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

fn trig_atom_sc(
    kind: FuncKind,
    arg: &Expr,
    x: &SymbolId,
    freq: &Rat,
    poles: &mut Poles,
) -> Option<RatSC> {
    let (slope, q) = parse_angle(arg, x)?;
    let ratio = slope.checked_div(freq).ok()?;
    let mult = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()?;
    let (sin_e, cos_e) = sin_cos_for(mult, q)?;
    match kind {
        FuncKind::Sin => Some(RatSC::from_poly(sin_e)),
        FuncKind::Cos => Some(RatSC::from_poly(cos_e)),
        FuncKind::Tan => {
            mark_poly_pole(&cos_e, poles)?;
            Some(RatSC {
                num: sin_e,
                den: cos_e,
            })
        }
        FuncKind::Cot => {
            mark_poly_pole(&sin_e, poles)?;
            Some(RatSC {
                num: cos_e,
                den: sin_e,
            })
        }
        FuncKind::Sec => {
            mark_poly_pole(&cos_e, poles)?;
            Some(RatSC {
                num: MultiPoly::one(),
                den: cos_e,
            })
        }
        FuncKind::Csc => {
            mark_poly_pole(&sin_e, poles)?;
            Some(RatSC {
                num: MultiPoly::one(),
                den: sin_e,
            })
        }
        _ => None,
    }
}

fn pow_rat_sc(b: &Expr, k: &Expr, x: &SymbolId, freq: &Rat, poles: &mut Poles) -> Option<RatSC> {
    let r = const_rat(k)?;
    let p = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
    if !(-6..=6).contains(&p) || p == 0 {
        return None;
    }
    let (mut base, exp_count) = if p % 2 == 0
        && let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = b
        && args.len() == 1
        && parse_angle(&args[0], x).is_none()
        && let Some(sq) = quarter_pi_square(*kind, &args[0], x, freq)
    {
        (sq, p.unsigned_abs() / 2)
    } else {
        (to_rat_sc(b, x, freq, poles)?, p.unsigned_abs())
    };
    if p < 0 {
        if base.num.is_zero() {
            return None;
        }
        mark_poly_pole(&base.num, poles)?;
        base = RatSC {
            num: base.den,
            den: base.num,
        };
    }
    let mut acc = base.clone();
    for _ in 1..exp_count {
        acc = acc.mul(&base)?;
    }
    Some(acc)
}

pub(super) fn to_rat_sc(e: &Expr, x: &SymbolId, freq: &Rat, poles: &mut Poles) -> Option<RatSC> {
    if let Some(r) = const_rat(e) {
        return Some(RatSC::from_poly(MultiPoly::constant(r)));
    }
    match e {
        Expr::Func(kind, args) if args.len() == 1 => trig_atom_sc(*kind, &args[0], x, freq, poles),
        Expr::Add(v) if !v.is_empty() => {
            let mut acc = to_rat_sc(&v[0], x, freq, poles)?;
            for item in &v[1..] {
                acc = acc.add(&to_rat_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Mul(v) if !v.is_empty() => {
            let mut acc = RatSC::from_poly(MultiPoly::one());
            for item in v {
                acc = acc.mul(&to_rat_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Pow(b, k) => pow_rat_sc(b, k, x, freq, poles),
        _ => None,
    }
}

fn quarter_pi_square(kind: FuncKind, arg: &Expr, x: &SymbolId, freq: &Rat) -> Option<RatSC> {
    let (slope, q) = parse_quarter_angle(arg, x)?;
    if q % 2 == 0 {
        return None;
    }
    let ratio = slope
        .checked_mul(&Rat::from_i64(2))
        .ok()?
        .checked_div(freq)
        .ok()?;
    let mult2 = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()?;
    let (_, cos2) = sin_cos_for(mult2, q.rem_euclid(4))?;
    let signed = if kind == FuncKind::Sin {
        neg_poly(&cos2)?
    } else {
        cos2
    };
    let num = MultiPoly::one()
        .checked_add(&signed)
        .ok()?
        .checked_scale(&Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?)
        .ok()?;
    Some(RatSC::from_poly(num))
}

fn project_at_freq(
    a: &Expr,
    b: &Expr,
    x: &SymbolId,
    freq: Rat,
) -> Option<(Rat, UniPoly, bool, Poles)> {
    let mut poles = Poles::default();
    let la = to_rat_sc(a, x, &freq, &mut poles)?;
    let rb = to_rat_sc(b, x, &freq, &mut poles)?;
    let diff = la
        .add(&RatSC {
            num: neg_poly(&rb.num)?,
            den: rb.den,
        })?
        .num;
    let (poly, has_cos_root) = homogenize_to_tan_poly(&diff, 12)?;
    let pole_inf = has_cos_root && !poles.cos;
    Some((freq, poly, pole_inf, poles))
}

fn project_equation(problem: &Expr, x: &SymbolId) -> Option<(Rat, UniPoly, bool, Poles)> {
    if problem.node_count() > 220 || problem.depth() > 22 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let (freq, can_halve) = base_frequency(problem, x)?;
    if let Some(res) = project_at_freq(a, b, x, freq.clone()) {
        return Some(res);
    }
    if can_halve {
        let half = freq.checked_div(&Rat::from_i64(2)).ok()?;
        return project_at_freq(a, b, x, half);
    }
    None
}

fn angle_expr(freq: &Rat, x: &SymbolId) -> Expr {
    let sym = Expr::Symbol(x.clone());
    if freq.is_one() {
        sym
    } else {
        canon(&Expr::mul(vec![rat_to_expr(freq), sym]))
            .unwrap_or_else(|_| Expr::mul(vec![rat_to_expr(freq), Expr::Symbol(x.clone())]))
    }
}

fn scaled_expr(base: Expr, freq: &Rat) -> Option<Expr> {
    if freq.is_one() {
        return canon(&base).ok();
    }
    let inv = freq.checked_recip().ok()?;
    canon(&Expr::mul(vec![rat_to_expr(&inv), base])).ok()
}

type TrigFamilies = (Vec<Expr>, Vec<(Expr, Expr)>);

fn build_factors_and_families(
    roots: Vec<QuadSurd>,
    pole: bool,
    freq: &Rat,
    x: &SymbolId,
) -> Option<TrigFamilies> {
    let u = angle_expr(freq, x);
    let cos = Expr::func(FuncKind::Cos, vec![u.clone()]);
    let sin = Expr::func(FuncKind::Sin, vec![u]);
    let pi = Expr::Const(MathConst::Pi);
    let period = scaled_expr(pi.clone(), freq)?;
    let mut factors = vec![];
    let mut families = vec![];
    if pole {
        factors.push(cos.clone());
        families.push((
            scaled_expr(Expr::mul(vec![Expr::rat(1, 2), pi]), freq)?,
            period.clone(),
        ));
    }
    for root in roots {
        let arg = root.to_expr();
        let base = if root.is_zero() {
            Expr::int(0)
        } else {
            scaled_expr(Expr::func(FuncKind::Atan, vec![arg.clone()]), freq)?
        };
        let factor = if root.is_zero() {
            sin.clone()
        } else {
            Expr::add(vec![
                sin.clone(),
                Expr::mul(vec![Expr::int(-1), arg, cos.clone()]),
            ])
        };
        families.push((base, period.clone()));
        factors.push(factor);
    }
    Some((factors, families))
}

fn pole_excludes(poles: &Poles, root: &QuadSurd) -> bool {
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    if (poles.sin && root.is_zero()) || (poles.pm1 && (root == &one || root == &neg_one)) {
        return true;
    }
    poles.extra.iter().any(|poly| {
        let Some(deg) = poly.degree() else {
            return true;
        };
        let mut acc = QuadSurd::from_rat(&Rat::zero());
        for k in (0..=deg).rev() {
            let Ok(prod) = acc.checked_mul(root) else {
                return false;
            };
            let Ok(next) = prod.checked_add(&QuadSurd::from_rat(&poly.coeff(k))) else {
                return false;
            };
            acc = next;
        }
        acc.is_zero()
    })
}

pub(super) fn solve(problem: &Expr, x: &SymbolId) -> Option<kernels::KernelOutcome> {
    let (freq, p, pole, poles) = project_equation(problem, x)?;
    let raw_roots = ineq_roots::roots_of(&p).ok()?;
    let roots: Vec<QuadSurd> = raw_roots
        .into_iter()
        .filter(|r| !pole_excludes(&poles, r))
        .collect();
    if roots.is_empty() && !pole {
        return None;
    }
    let (mut factors, families) = build_factors_and_families(roots, pole, &freq, x)?;
    let lhs = if factors.len() <= 1 {
        factors.pop()?
    } else {
        Expr::mul(factors)
    };
    let reduced = Expr::rel(RelOp::Eq, lhs, Expr::int(0));
    if crate::verify::is_no_op(problem, &reduced) {
        return None;
    }
    let answer = m3_trig_eq::periodic_answer(problem, x, &families);
    let mut out = kernels::outcome(
        reduced.clone(),
        Obligation::TrigEquationProof,
        Some(answer),
        vec![],
    );
    out.guards = m3_trig_eq::trig_domain_guards(problem);
    out.step.kind = StepKind::Transform;
    out.step.rule = Some("kernel_zero_product_split");
    out.extra_steps.push((
        Some("trig_eq_basic"),
        m3_trig_steps::final_step(&reduced, Obligation::TrigEquationProof),
    ));
    Some(out)
}
