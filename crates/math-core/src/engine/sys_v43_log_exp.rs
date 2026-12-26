//! Exact v4.3.0 separable 2-atom `(Plain | Exp | Log)` substitution for 2x2
//! logarithmic and exponential systems, plus dispatch to extended routes.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Domain, Expr, FuncKind, Opts, RelOp, Solution, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::eval::{
    exact_cmp_real, expr_from_rat, pow_expr_exact, primitive_base, rat_from_expr, rat_log_exact,
    tuple_satisfies_all,
};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, extract_tuples, gcd_i64, solve_sub_clean, subproof_from,
};
use super::log_exp_rw::{cancel_exp_log, match_log_var_power, rewrite_sep};

#[derive(Clone, Debug)]
pub(super) enum VarAtom {
    Plain,
    Exp { base: Rat, scale: Rat },
    Log { base: Rat },
}

/// Attempts all v4.3.0 log/exponential 2x2 system routes.
pub(super) fn try_solve_log_exp(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if vars.len() != 2 || !has_log_or_var_exp(input) {
        return Ok(None);
    }
    let pair = [vars[0].clone(), vars[1].clone()];
    if let Some(sol) = solve_separable_2atom(input, items, &pair, opts)? {
        return Ok(Some(sol));
    }
    super::log_exp_ext::try_solve_ext(input, items, &pair, opts)
}

pub(super) fn has_log_or_var_exp(e: &Expr) -> bool {
    match e {
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, _) => true,
        Expr::Pow(_, exp) if !exp.free_symbols().is_empty() => true,
        _ => e.any_child(has_log_or_var_exp),
    }
}

/// Route L1: Generalized separable 2-atom substitution `(u, v) = (A(x), B(y))`.
fn solve_separable_2atom(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let pre: Vec<Expr> = rows.iter().map(cancel_exp_log).collect();
    let pos_vars = vars_guarded_positive(&pre, vars);
    let (u, v) = (SymbolId::new("__u_sub"), SymbolId::new("__v_sub"));
    if vars.contains(&u) || vars.contains(&v) {
        return Ok(None);
    }
    let (Some(a0), Some(a1)) = (
        detect_var_atom(&pre, &vars[0], pos_vars[0]),
        detect_var_atom(&pre, &vars[1], pos_vars[1]),
    ) else {
        return Ok(None);
    };
    if matches!(a0, VarAtom::Plain) && matches!(a1, VarAtom::Plain) {
        return Ok(None);
    }
    let Some(uv_sys) = build_uv_system(&pre, vars, (&a0, &a1), (&u, &v), pos_vars)? else {
        return Ok(None);
    };
    let Some(uv_sol) = solve_sub_clean(&uv_sys, opts) else {
        return Ok(None);
    };
    let Some(uv_tuples) = extract_tuples(&uv_sol.answer, &[u.clone(), v.clone()]) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    let out = lift_uv_tuples(&uv_tuples, rows, vars, (&a0, &a1), (&u, &v), &domain);
    let args = vec![atom_to_expr(&a0, &vars[0]), atom_to_expr(&a1, &vars[1])];
    let detail = Some(StepDetail::SubProof(Box::new(subproof_from(uv_sol))));
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        out,
        domain,
        "sys_v43_log_exp_atoms",
        args,
        detail,
    )))
}

fn build_uv_system(
    pre: &[Expr],
    vars: &[SymbolId; 2],
    atoms: (&VarAtom, &VarAtom),
    uv: (&SymbolId, &SymbolId),
    pos_vars: [bool; 2],
) -> Result<Option<Expr>, Unsupported> {
    let mut uv_rows = Vec::with_capacity(pre.len());
    for row in pre {
        let Some(rw) = rewrite_sep(row, vars, atoms, uv, pos_vars) else {
            return Ok(None);
        };
        uv_rows.push(canon(&rw)?);
    }
    let uv_sys = Expr::system(uv_rows);
    let clean = uv_sys.free_symbols().iter().all(|s| s == uv.0 || s == uv.1);
    Ok(clean.then_some(uv_sys))
}

fn lift_uv_tuples(
    uv_tuples: &[Tuple],
    rows: &[Expr],
    vars: &[SymbolId; 2],
    atoms: (&VarAtom, &VarAtom),
    uv: (&SymbolId, &SymbolId),
    domain: &Domain,
) -> Vec<Tuple> {
    let mut out = Vec::new();
    for t in uv_tuples {
        let (Some(uval), Some(vval)) = (t.get(uv.0), t.get(uv.1)) else {
            continue;
        };
        let (Some(xv), Some(yv)) = (lift_atom(atoms.0, uval), lift_atom(atoms.1, vval)) else {
            continue;
        };
        let mut xy = Tuple::new();
        xy.insert(vars[0].clone(), canon(&xv).unwrap_or(xv));
        xy.insert(vars[1].clone(), canon(&yv).unwrap_or(yv));
        if tuple_satisfies_all(rows, &xy, domain) {
            out.push(xy);
        }
    }
    out
}

fn atom_to_expr(atom: &VarAtom, var: &SymbolId) -> Expr {
    match atom {
        VarAtom::Plain => Expr::Symbol(var.clone()),
        VarAtom::Exp { base, scale } => {
            let exp = if scale.is_one() {
                Expr::Symbol(var.clone())
            } else {
                Expr::mul(vec![expr_from_rat(scale), Expr::Symbol(var.clone())])
            };
            Expr::pow(expr_from_rat(base), exp)
        }
        VarAtom::Log { base } => Expr::log(Expr::Symbol(var.clone()), expr_from_rat(base)),
    }
}

fn lift_atom(atom: &VarAtom, val: &Expr) -> Option<Expr> {
    match atom {
        VarAtom::Plain => Some(val.clone()),
        VarAtom::Exp { base, scale } => {
            if exact_cmp_real(val, &Expr::int(0)) != Some(Ordering::Greater) {
                return None;
            }
            let raw_exp = if let Some(vr) = rat_from_expr(val)
                && let Some(r) = rat_log_exact(&vr, base)
            {
                expr_from_rat(&r)
            } else {
                Expr::log(val.clone(), expr_from_rat(base))
            };
            if scale.is_one() {
                Some(raw_exp)
            } else {
                let inv = scale.checked_recip().ok()?;
                Some(Expr::mul(vec![expr_from_rat(&inv), raw_exp]))
            }
        }
        VarAtom::Log { base } => match rat_from_expr(val) {
            Some(vr) => pow_expr_exact(base, &vr),
            None => Some(Expr::pow(expr_from_rat(base), val.clone())),
        },
    }
}

fn vars_guarded_positive(rows: &[Expr], vars: &[SymbolId; 2]) -> [bool; 2] {
    let mut flags = [false, false];
    for r in rows {
        mark_pos_log_vars(r, vars, &mut flags);
    }
    flags
}

fn mark_pos_log_vars(e: &Expr, vars: &[SymbolId; 2], flags: &mut [bool; 2]) {
    if let Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, args) = e
        && let Some(arg) = args.first()
    {
        for (i, v) in vars.iter().enumerate() {
            if is_pos_var_arg(arg, v) {
                flags[i] = true;
            }
        }
    }
    let _ = e.any_child(|c| {
        mark_pos_log_vars(c, vars, flags);
        false
    });
}

fn is_pos_var_arg(arg: &Expr, var: &SymbolId) -> bool {
    match arg {
        Expr::Symbol(s) => s == var,
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => xs[0] == Expr::Symbol(var.clone()),
        Expr::Pow(b, e) if **b == Expr::Symbol(var.clone()) => rat_from_expr(e)
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .is_some_and(|k| k % 2 != 0),
        _ => false,
    }
}

fn detect_var_atom(rows: &[Expr], var: &SymbolId, pos_var: bool) -> Option<VarAtom> {
    let (mut exp_base, mut log_base) = (None, None);
    let (mut exp_coeffs, mut saw_plain) = (Vec::new(), false);
    for r in rows {
        scan_var_atom(
            r,
            var,
            pos_var,
            &mut exp_base,
            &mut exp_coeffs,
            &mut log_base,
            &mut saw_plain,
        );
    }
    match (exp_base, log_base, saw_plain) {
        (Some(base), None, false) => Some(VarAtom::Exp {
            base,
            scale: pick_exp_scale(&exp_coeffs)?,
        }),
        (None, Some(base), false) => Some(VarAtom::Log { base }),
        (None, None, true) => Some(VarAtom::Plain),
        _ => None,
    }
}

fn pick_exp_scale(coeffs: &[Rat]) -> Option<Rat> {
    let (mut num_g, mut den_l, mut all_neg) = (0i64, 1i64, true);
    for c in coeffs {
        if !c.is_negative() {
            all_neg = false;
        }
        let n = c.numer().to_i64()?.unsigned_abs() as i64;
        let d = c.denom().to_i64()?;
        num_g = gcd_i64(num_g, n);
        den_l = den_l.checked_div(gcd_i64(den_l, d))?.checked_mul(d)?;
    }
    if num_g <= 0 || den_l <= 0 || den_l > 6 {
        return None;
    }
    let scale = Rat::new(Int::from_i64(num_g), Int::from_i64(den_l)).ok()?;
    Some(if all_neg { scale.neg_val() } else { scale })
}

fn scan_var_atom(
    e: &Expr,
    var: &SymbolId,
    pos_var: bool,
    exp_base: &mut Option<Rat>,
    exp_coeffs: &mut Vec<Rat>,
    log_base: &mut Option<Rat>,
    saw_plain: &mut bool,
) {
    if let Expr::Pow(b, exp) = e
        && let Some(br) = rat_from_expr(b)
        && br.is_positive()
        && !br.is_one()
        && exp.free_symbols().contains(var)
        && let Some(coeff) = var_coeff_in_affine(exp, var)
    {
        if let Some(pb) = primitive_base(&br) {
            if exp_base.is_none() {
                *exp_base = Some(pb.clone());
            }
            if let Some(ratio) = rat_log_exact(&br, &pb)
                && let Ok(eff) = coeff.checked_mul(&ratio)
            {
                exp_coeffs.push(eff);
            }
        }
        return;
    }
    if let Some((lb, _)) = match_log_var_power(e, var, pos_var) {
        if log_base.is_none() {
            *log_base = primitive_base(&lb).or(Some(lb));
        }
        return;
    }
    if matches!(e, Expr::Symbol(s) if s == var) {
        *saw_plain = true;
        return;
    }
    let _ = e.any_child(|c| {
        scan_var_atom(c, var, pos_var, exp_base, exp_coeffs, log_base, saw_plain);
        false
    });
}

fn var_coeff_in_affine(exp: &Expr, var: &SymbolId) -> Option<Rat> {
    let poly = MultiPoly::from_expr(exp).ok()??;
    let mut coeff = Rat::zero();
    for (mono, c) in poly.terms() {
        if mono.values().copied().sum::<u32>() > 1 {
            return None;
        }
        if mono.len() == 1 && mono.get(var) == Some(&1) {
            coeff = coeff.checked_add(c).ok()?;
        }
    }
    (!coeff.is_zero()).then_some(coeff)
}
