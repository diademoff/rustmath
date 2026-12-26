//! Family C2-logexp (part 2): Symbolic 2x2 linear log (`[77]`), bound-squeeze
//! and perfect-square exp+ineq (`[16]`, `[72]`, `[111]`, `[151]`), 1-var exp+side
//! & sequential exp (`[78]`, `[80]`), monotone log-product (`[229]`), integer
//! log ineq (`[75]`), and fractional-power symmetric (`[234]`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::common::{const_rat, diff_expr, rat_expr, tuple_ok};

use super::build_tuple_sol;

/// Dispatches part-2 log/exp system routes.
pub(super) fn try_solve_ext(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_solve_sym_const_log_2x2(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_sqz::try_solve_exp_abs_squeeze(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_sqb::try_solve_exp_sq_bound(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_seq::try_solve_1var_exp_side(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_seq::try_solve_seq_exp_quad(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_seq::try_solve_int_log_ineq(input, items, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::logexp_misc::try_solve_monotone_log_prod(input, items, opts)? {
        return Ok(Some(res));
    }
    super::logexp_misc::try_solve_frac_pow_sym(input, items, opts)
}

/// LE3: Symbolic-constant 2x2 linear log system (`[77]`).
fn try_solve_sym_const_log_2x2(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    let (vx, vy) = (&vars[0], &vars[1]);
    let (u, v) = (SymbolId::new("__lu"), SymbolId::new("__lv"));
    let Some((polys, const_atoms)) = parse_const_log_2x2_polys(items, vx, vy, &u, &v)? else {
        return Ok(None);
    };
    let Some((qu, qv)) = cramer_2x2_mp(&polys[0], &polys[1], &u, &v)? else {
        return Ok(None);
    };
    let (Some(xv), Some(yv)) = (
        lift_log_lin_comb(&qu, &const_atoms),
        lift_log_lin_comb(&qv, &const_atoms),
    ) else {
        return Ok(None);
    };
    let t = BTreeMap::from([(vx.clone(), xv), (vy.clone(), yv)]);
    let tuples = if tuple_ok(items, &t) {
        vec![t]
    } else {
        Vec::new()
    };
    Ok(build_tuple_sol(
        input,
        vars,
        tuples,
        "sys_v43_log_exp_elim",
        Vec::new(),
    ))
}

type ConstLogPolys = (Vec<MultiPoly>, BTreeMap<Rat, SymbolId>);

fn parse_const_log_2x2_polys(
    items: &[Expr],
    vx: &SymbolId,
    vy: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<ConstLogPolys>, Unsupported> {
    let mut const_atoms = BTreeMap::new();
    let mut base: Option<Rat> = None;
    let mut polys = Vec::with_capacity(2);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return Ok(None);
        };
        let Some(rw) =
            rewrite_const_log_lin(&diff_expr(l, r), vx, vy, u, v, &mut base, &mut const_atoms)
        else {
            return Ok(None);
        };
        let Some(mp) = MultiPoly::from_expr(&rw)? else {
            return Ok(None);
        };
        if mp.degree_in(u) > 1
            || mp.degree_in(v) > 1
            || mp.degree_in(vx) > 0
            || mp.degree_in(vy) > 0
        {
            return Ok(None);
        }
        polys.push(mp);
    }
    Ok((!const_atoms.is_empty()).then_some((polys, const_atoms)))
}

fn cramer_2x2_mp(
    p0: &MultiPoly,
    p1: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let coeff = |p: &MultiPoly, sym: &SymbolId| -> MultiPoly {
        p.coeffs_in(sym)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
    };
    let rhs = |p: &MultiPoly| -> Result<MultiPoly, Unsupported> {
        p.coeffs_in(u)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(v)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .checked_neg()
    };
    let (a1, b1, c1) = (coeff(p0, u), coeff(p0, v), rhs(p0)?);
    let (a2, b2, c2) = (coeff(p1, u), coeff(p1, v), rhs(p1)?);
    let det = a1.checked_mul(&b2)?.checked_sub(&b1.checked_mul(&a2)?)?;
    if det.is_zero() {
        return Ok(None);
    }
    let du = c1.checked_mul(&b2)?.checked_sub(&b1.checked_mul(&c2)?)?;
    let dv = a1.checked_mul(&c2)?.checked_sub(&c1.checked_mul(&a2)?)?;
    let (Some(qu), Some(qv)) = (du.exact_div(&det)?, dv.exact_div(&det)?) else {
        return Ok(None);
    };
    Ok(Some((qu, qv)))
}

fn rewrite_const_log_lin(
    e: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
    base: &mut Option<Rat>,
    atoms: &mut BTreeMap<Rat, SymbolId>,
) -> Option<Expr> {
    if let Expr::Func(FuncKind::Log, args) = e
        && args.len() == 2
    {
        let b = const_rat(&args[1]).filter(|r| r.is_positive() && !r.is_one())?;
        if let Some(prev) = base {
            if prev != &b {
                return None;
            }
        } else {
            *base = Some(b);
        }
        if let Some(c) = const_rat(&args[0]).filter(Rat::is_positive) {
            if c.is_one() {
                return Some(Expr::int(0));
            }
            let sym = atom_for_const(atoms, c);
            return Some(Expr::Symbol(sym));
        }
        let (c, var) = match_const_mul_var(&args[0], vx, vy)?;
        let vsym = if &var == vx { u.clone() } else { v.clone() };
        if c.is_one() {
            return Some(Expr::Symbol(vsym));
        }
        let csym = atom_for_const(atoms, c);
        return Some(Expr::add(vec![Expr::Symbol(csym), Expr::Symbol(vsym)]));
    }
    match e {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_const_log_lin(x, vx, vy, u, v, base, atoms))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_const_log_lin(x, vx, vy, u, v, base, atoms))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(e.clone()),
    }
}

fn atom_for_const(atoms: &mut BTreeMap<Rat, SymbolId>, c: Rat) -> SymbolId {
    if let Some(s) = atoms.get(&c) {
        return s.clone();
    }
    let s = SymbolId::new(format!("__lc{}", atoms.len()));
    atoms.insert(c, s.clone());
    s
}

fn match_const_mul_var(e: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, SymbolId)> {
    match e {
        Expr::Symbol(s) if s == vx || s == vy => Some((Rat::one(), s.clone())),
        Expr::Mul(xs) => {
            let (mut c, mut v) = (Rat::one(), None);
            for x in xs {
                if let Expr::Symbol(s) = x
                    && (s == vx || s == vy)
                    && v.is_none()
                {
                    v = Some(s.clone());
                } else {
                    c = c.checked_mul(&const_rat(x)?).ok()?;
                }
            }
            if c.is_positive() { Some((c, v?)) } else { None }
        }
        _ => None,
    }
}

fn lift_log_lin_comb(p: &MultiPoly, atoms: &BTreeMap<Rat, SymbolId>) -> Option<Expr> {
    if !p.terms().keys().all(|m| m.values().sum::<u32>() == 1) {
        return None;
    }
    let mut rev = BTreeMap::new();
    for (c, s) in atoms {
        rev.insert(s.clone(), c.clone());
    }
    let mut val = Rat::one();
    for (m, coeff) in p.terms() {
        let (sym, _) = m.iter().next()?;
        let base_c = rev.get(sym)?;
        if !coeff.is_integer() {
            return None;
        }
        let k = i32::try_from(coeff.numer().to_i64()?).ok()?;
        val = val.checked_mul(&base_c.checked_pow(k).ok()?).ok()?;
    }
    Some(rat_expr(&val))
}
