//! Single log-atom substitution (`E(log_B(f(x))) = 0`), reciprocal variable-base
//! atoms, commensurate constant factors (`3^{x+1}-3 = 3*(3^x-1)`), `QuadSurd` `t`-roots,
//! cross-exp-log equations (`A^{log_B(C)} = C^{log_B(D)}`), and GCD-reduced commensurate logs.
#![forbid(unsafe_code)]

#[path = "log_atom_subst_helpers.rs"]
mod helpers;

use crate::ast::{
    Answer, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, InjectiveKind, MethodId,
    Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, SymbolId,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

pub(super) use self::helpers::find_innermost_var_log;
use self::helpers::{
    PrimeVec, const_factor_primes, find_var_base_log, has_odd_log_occ, replace_log_atom,
};
use super::exp_log_ext::{
    base_log_ratio, collect_input_guards, filter_candidates, finish_verified, gcd_i64, lcm_i64,
    log_parts, push_unique, wrap_reduced_solution,
};
use super::exp_subst_common::{eval_const_rat, scale_vec, vec_to_const_rat};
use super::poly_extract::rat_expr;

fn base_pow_surd(bp: &PrimeVec, t: &QuadSurd) -> Option<Expr> {
    if t.b().is_zero()
        && let Some(sc) = scale_vec(bp, t.a())
    {
        if let Some(val) = vec_to_const_rat(&sc) {
            return Some(rat_expr(&val));
        }
        if let Some(v2) = scale_vec(&sc, &Rat::from_i64(2)).and_then(|s| vec_to_const_rat(&s)) {
            return Some(QuadSurd::from_sqrt_rat(&v2).ok()?.to_expr());
        }
    }
    let lcm_d = bp
        .values()
        .try_fold(1i64, |a, r| lcm_i64(a, r.denom().to_i64()?))?;
    let base_rat = vec_to_const_rat(&scale_vec(bp, &Rat::from_i64(lcm_d))?)?;
    let exp = t
        .checked_div(&QuadSurd::from_rat(&Rat::from_i64(lcm_d)))
        .ok()?;
    Some(Expr::pow(rat_expr(&base_rat), exp.to_expr()))
}

fn finish_direct_roots(
    input: &Expr,
    var: &SymbolId,
    roots: Vec<Root>,
    domain: Domain,
) -> Option<(Solution, Report)> {
    if roots.is_empty() {
        return None;
    }
    let x = Expr::Symbol(var.clone());
    let reduced = if roots.len() == 1 {
        Expr::rel(RelOp::Eq, x, roots[0].expr.clone())
    } else {
        let fs = roots
            .iter()
            .map(|r| {
                Expr::add(vec![
                    x.clone(),
                    Expr::mul(vec![Expr::int(-1), r.expr.clone()]),
                ])
            })
            .collect();
        Expr::rel(RelOp::Eq, Expr::mul(fs), Expr::int(0))
    };
    let (kept, discarded) = filter_candidates(roots, Vec::new(), &domain, input, var);
    let steps = vec![Step::transform(
        RuleId::new("exp_quad_roots"),
        input.clone(),
        reduced.clone(),
        Obligation::ApplyInjective {
            kind: InjectiveKind::LogSameBase,
        },
        Confidence::Proved,
        Vec::new(),
    )];
    finish_verified(
        input,
        var.clone(),
        steps,
        reduced,
        domain,
        kept,
        discarded,
        Completeness::Complete,
        MethodId::LogarithmicEqStandard,
    )
}

fn solve_branches_direct(
    input: &Expr,
    var: &SymbolId,
    atom_arg: &Expr,
    vals: &[Rat],
    guards: Vec<Constraint>,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    let mut roots: Vec<Root> = Vec::new();
    for v in vals {
        let (sol, _) = super::api::solve_with_report(
            &Expr::rel(RelOp::Eq, atom_arg.clone(), rat_expr(v)),
            opts,
        )
        .ok()?;
        domain.constraints.extend(sol.domain.constraints);
        match sol.answer {
            Answer::RootSet {
                roots: rs,
                completeness: Completeness::Complete,
            } => {
                rs.into_iter().for_each(|r| {
                    if !roots.iter().any(|p| p.expr == r.expr) {
                        roots.push(r);
                    }
                });
            }
            Answer::NoSolution { .. } => {}
            _ => return None,
        }
    }
    finish_direct_roots(input, var, roots, domain)
}

fn solve_nonvar_atom_branches(
    input: &Expr,
    var: &SymbolId,
    atom_arg: &Expr,
    bp: &PrimeVec,
    t_roots: &[Root],
    guards: Vec<Constraint>,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let vals: Vec<Rat> = t_roots
        .iter()
        .map(|tr| scale_vec(bp, &eval_const_rat(&tr.expr)?).and_then(|s| vec_to_const_rat(&s)))
        .collect::<Option<_>>()?;
    let fs: Vec<Expr> = vals
        .iter()
        .map(|v| {
            Expr::add(vec![
                atom_arg.clone(),
                Expr::mul(vec![Expr::int(-1), rat_expr(v)]),
            ])
        })
        .collect();
    let reduced = Expr::rel(
        RelOp::Eq,
        if fs.len() == 1 {
            fs[0].clone()
        } else {
            Expr::mul(fs)
        },
        Expr::int(0),
    );
    if let Ok((inner, _)) = super::api::solve_with_report(&reduced, opts)
        && let Some(res) = wrap_reduced_solution(
            input,
            reduced,
            var.clone(),
            inner,
            guards.clone(),
            "exp_quad_roots",
            InjectiveKind::LogSameBase,
            MethodId::LogarithmicEqStandard,
        )
    {
        return Some(res);
    }
    solve_branches_direct(input, var, atom_arg, &vals, guards, opts)
}

pub(super) fn try_single_log_atom(
    input: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let (atom_arg, atom_base) =
        find_innermost_var_log(input, var).or_else(|| find_var_base_log(input, var))?;
    let bp = const_factor_primes(&atom_base).filter(|p| !p.is_empty())?;
    let atom_pos = has_odd_log_occ(input, &bp, var, &atom_arg);
    let t_sym = SymbolId::new("__t");
    let raw_t = replace_log_atom(input, var, &atom_arg, &bp, atom_pos, &t_sym)?;
    let t_eq = canon(&raw_t).unwrap_or(raw_t);
    let (t_sol, _) =
        super::api::solve_with_report(&t_eq, &Opts::new().with_target_var(t_sym)).ok()?;
    let Answer::RootSet {
        roots: t_roots,
        completeness: Completeness::Complete,
    } = t_sol.answer
    else {
        return None;
    };
    if t_roots.is_empty() || t_roots.len() > 6 {
        return None;
    }
    let mut guards = Vec::new();
    collect_input_guards(input, var, &mut guards);
    if atom_arg == Expr::Symbol(var.clone()) {
        let roots = t_roots
            .iter()
            .map(|tr| {
                Some(Root {
                    expr: base_pow_surd(&bp, &QuadSurd::try_from_expr(&tr.expr).ok()??)?,
                    multiplicity: 1,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let mut domain = Domain::real();
        domain.constraints.extend(guards);
        return finish_direct_roots(input, var, roots, domain);
    }
    solve_nonvar_atom_branches(input, var, &atom_arg, &bp, &t_roots, guards, opts)
}

fn split_eq_pair(input: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = input else {
        return None;
    };
    let sum = match (l.as_ref(), r.as_ref()) {
        (Expr::Add(xs), Expr::Int(v)) | (Expr::Int(v), Expr::Add(xs))
            if v.is_zero() && xs.len() == 2 =>
        {
            xs
        }
        _ => return Some((l.as_ref().clone(), r.as_ref().clone())),
    };
    Some((
        sum[0].clone(),
        canon(&Expr::mul(vec![Expr::int(-1), sum[1].clone()])).ok()?,
    ))
}

fn parse_pow_log_side(expr: &Expr) -> Option<(Expr, Rat, Expr, Expr)> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let (mut coeff, mut found) = (Rat::one(), None);
    let slice = match exp.as_ref() {
        Expr::Mul(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    for x in slice {
        if let Some(r) = eval_const_rat(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some((a, lb)) = log_parts(x)
        {
            found = Some((a.clone(), lb));
        } else {
            return None;
        }
    }
    let (a, lb) = found?;
    (!coeff.is_zero()).then_some((base.as_ref().clone(), coeff, a, lb))
}

fn pow_int(e: &Expr, p: i64) -> Expr {
    if p == 1 {
        e.clone()
    } else {
        Expr::pow(e.clone(), Expr::int(p))
    }
}

fn reduced_ratio_pair(r1: &Rat, r2: &Rat) -> Option<(i64, i64)> {
    let scale = Rat::from_i64(lcm_i64(r1.denom().to_i64()?, r2.denom().to_i64()?)?);
    let (m1, m2) = (
        r1.checked_mul(&scale).ok()?.numer().to_i64()?,
        r2.checked_mul(&scale).ok()?.numer().to_i64()?,
    );
    let g = gcd_i64(m1, m2).max(1);
    let (mut p1, mut p2) = (m1 / g, m2 / g);
    if p1 < 0 {
        (p1, p2) = (-p1, -p2);
    }
    ((1..=4).contains(&p1) && p2 != 0 && p2.abs() <= 4).then_some((p1, p2))
}

pub(super) fn try_cross_exp_log_eq(
    input: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let (left, right) = split_eq_pair(input)?;
    let ((p, k1, r1, b1), (q, k2, r2, b2)) =
        (parse_pow_log_side(&left)?, parse_pow_log_side(&right)?);
    let (ratio, bg) = base_log_ratio(&b1, &b2, var)?;
    let (n1, n2) = reduced_ratio_pair(&k1, &k2.checked_mul(&ratio).ok()?)?;
    let eq = |a: &Expr, b: &Expr| canon(a).ok() == canon(b).ok();
    let (common, a_s, b_s) = if eq(&r1, &q) {
        (&q, &p, &r2)
    } else if eq(&p, &r2) {
        (&p, &r1, &q)
    } else if eq(&p, &q) {
        (&p, &r1, &r2)
    } else if eq(&r1, &r2) {
        (&r1, &p, &q)
    } else {
        return None;
    };
    let f1 = Expr::add(vec![common.clone(), Expr::int(-1)]);
    let (pa, pb) = (pow_int(a_s, n1), pow_int(b_s, n2.abs()));
    let f2 = if n2 > 0 {
        Expr::add(vec![pa, Expr::mul(vec![Expr::int(-1), pb])])
    } else {
        Expr::add(vec![Expr::mul(vec![pa, pb]), Expr::int(-1)])
    };
    let reduced = Expr::rel(RelOp::Eq, Expr::mul(vec![f1, f2]), Expr::int(0));
    let mut guards = Vec::new();
    collect_input_guards(input, var, &mut guards);
    bg.into_iter().for_each(|g| push_unique(&mut guards, g));
    for e in [&p, &q, &r1, &r2] {
        if e.free_symbols().contains(var) {
            push_unique(&mut guards, Constraint::positive(e.clone()));
        }
    }
    let (inner, _) = super::api::solve_with_report(&reduced, opts).ok()?;
    wrap_reduced_solution(
        input,
        reduced,
        var.clone(),
        inner,
        guards,
        "exp_eq_same_base",
        InjectiveKind::ExpSameBase,
        MethodId::ExponentialEqStandard,
    )
}

fn parse_scaled_pos_log(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    let (mut c, mut item) = (Rat::one(), None);
    let slice = match expr {
        Expr::Mul(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    for f in slice {
        if let Some(r) = eval_const_rat(f) {
            c = c.checked_mul(&r).ok()?;
        } else if item.is_none() {
            item = Some(f);
        } else {
            return None;
        }
    }
    let (arg, base) = log_parts(item?)?;
    if base.free_symbols().contains(var) {
        return None;
    }
    let (inner, rexp) = match arg {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            (a[0].clone(), Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let n = eval_const_rat(&a[0])
                .filter(Rat::is_integer)?
                .numer()
                .to_i64()
                .filter(|&k| (2..=4).contains(&k))?;
            (a[1].clone(), Rat::new(Int::one(), Int::from_i64(n)).ok()?)
        }
        _ => (arg.clone(), Rat::one()),
    };
    Some((c.checked_mul(&rexp).ok()?, inner, base))
}

pub(super) fn try_commensurate_log_eq(
    input: &Expr,
    var: &SymbolId,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    let (left, right) = split_eq_pair(input)?;
    let ((c1, a1, b1), (c2, a2, b2)) = (
        parse_scaled_pos_log(&left, var)?,
        parse_scaled_pos_log(&right, var)?,
    );
    let (ratio, _) = base_log_ratio(&b1, &b2, var)?;
    let (p1, p2) = reduced_ratio_pair(&c1, &c2.checked_mul(&ratio).ok()?)?;
    let reduced = if p2 > 0 {
        Expr::rel(RelOp::Eq, pow_int(&a1, p1), pow_int(&a2, p2))
    } else {
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![pow_int(&a1, p1), pow_int(&a2, -p2)]),
            Expr::int(1),
        )
    };
    let mut guards = Vec::new();
    collect_input_guards(input, var, &mut guards);
    let (inner, _) = super::api::solve_with_report(&reduced, opts).ok()?;
    wrap_reduced_solution(
        input,
        reduced,
        var.clone(),
        inner,
        guards,
        "log_eq_exponentiate",
        InjectiveKind::LogSameBase,
        MethodId::LogarithmicEqStandard,
    )
}
