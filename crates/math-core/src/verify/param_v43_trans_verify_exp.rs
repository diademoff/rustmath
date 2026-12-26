//! Independent TCB verifier dispatch, extraction, and critical points for Part A exponentials.
#![forbid(unsafe_code)]

use crate::ast::{Answer, Confidence, Domain, Expr, MathConst, RelOp, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::exp_atom::{collect_abs_bases_tcb, find_exp_atom_tcb, replace_abs_tcb, replace_exp_tcb};
use super::exp_eval::build_expected_exp;
use super::region::{
    answers_match_tcb, extract_param_region_tcb, region_subcell_witnesses_tcb, subst_answer_tcb,
};
use super::util::{
    as_rat_tcb, certified_roots_tcb, diff_expr_tcb, flip_op, mp_to_const_uni_tcb, mp_to_uni_tcb,
    rat_expr_tcb,
};

pub(super) struct VExpAtom {
    pub(super) base_e: Expr,
    pub(super) base_gt1: bool,
    pub(super) slope: Rat,
    pub(super) shift: Rat,
}

pub(super) enum VExpModel {
    VarBase {
        op: RelOp,
        c_num: UniPoly,
        c_den: UniPoly,
    },
    ConstBasePow {
        op: RelOp,
        base: Rat,
        rhs: Rat,
    },
    ProdPosExp {
        root_e: Expr,
    },
    PolyExp {
        op: RelOp,
        atom: VExpAtom,
        a: UniPoly,
        b: UniPoly,
        c: UniPoly,
        poles: Vec<Rat>,
        abs_x: bool,
    },
}

pub(super) fn is_exp_part_a(problem: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    extract_exp_model(problem, var, Some(param)).is_some()
}

pub(super) fn exp_crit_points(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Rat>> {
    let model = extract_exp_model(problem, var, Some(param))?;
    collect_exp_crit(&model)
}

/// Independently verifies a Part A exponential uniform or branch conclusion.
pub(super) fn verify_exp_answer(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let model = extract_exp_model(ctx.original_problem, var, param)?;
    let claimed = ctx.answer?;
    let ok = match param {
        None => verify_exp_0param(&model, var, claimed),
        Some(p) => verify_exp_1param(&model, ctx.active_domain, var, p, claimed),
    };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn verify_exp_0param(model: &VExpModel, var: &SymbolId, claimed: &Answer) -> bool {
    let Some(expected) = build_expected_exp(model, var, None, &Rat::zero(), true) else {
        return false;
    };
    answers_match_tcb(claimed, &expected, None)
}

fn verify_exp_1param(
    model: &VExpModel,
    domain: &Domain,
    var: &SymbolId,
    param: &SymbolId,
    claimed: &Answer,
) -> bool {
    let Some(crit) = collect_exp_crit(model) else {
        return false;
    };
    let Some(reg) = extract_param_region_tcb(domain, param) else {
        return false;
    };
    let Some(wits) = region_subcell_witnesses_tcb(&reg, &crit) else {
        return false;
    };
    wits.iter().all(|(sample, at_pt)| {
        let Some(expected) = build_expected_exp(model, var, Some(param), sample, *at_pt) else {
            return false;
        };
        if *at_pt {
            let sub_claimed = subst_answer_tcb(claimed, param, sample);
            answers_match_tcb(&sub_claimed, &expected, None)
        } else {
            answers_match_tcb(claimed, &expected, Some((param, sample)))
        }
    })
}

fn extract_exp_model(
    problem: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VExpModel> {
    let Expr::Rel(op, lhs, rhs) = problem else {
        return None;
    };
    if let Some(p) = param
        && let Some(m) = extract_var_base(*op, lhs, rhs, var, p)
    {
        return Some(m);
    }
    if param.is_none()
        && let Some(m) = extract_const_pow_0param(*op, lhs, rhs, var)
    {
        return Some(m);
    }
    if *op == RelOp::Eq
        && let Some(m) = extract_prod_pos_exp(lhs, rhs, var)
    {
        return Some(m);
    }
    let diff = diff_expr_tcb(lhs, rhs);
    if *op == RelOp::Eq
        && let Some(m) = extract_abs_exp_tcb(&diff, var, param)
    {
        return Some(m);
    }
    extract_const_exp_poly(*op, &diff, var, param)
}

fn extract_var_base(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<VExpModel> {
    let is_ax = |e: &Expr| {
        matches!(
            e,
            Expr::Pow(b, ex)
                if b.as_ref() == &Expr::Symbol(param.clone())
                    && ex.as_ref() == &Expr::Symbol(var.clone())
        )
    };
    let (eff_op, rhs_e) = if is_ax(lhs) && !rhs.free_symbols().contains(var) {
        (op, rhs)
    } else if is_ax(rhs) && !lhs.free_symbols().contains(var) {
        (flip_op(op), lhs)
    } else {
        return None;
    };
    let (n, d) = extract_multivar_rational(rhs_e).ok()??;
    Some(VExpModel::VarBase {
        op: eff_op,
        c_num: mp_to_uni_tcb(&n, param)?,
        c_den: mp_to_uni_tcb(&d, param)?,
    })
}

fn extract_const_pow_0param(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Option<VExpModel> {
    let unwrap_bx = |e: &Expr| -> Option<Rat> {
        let Expr::Pow(b, ex) = e else {
            return None;
        };
        if ex.as_ref() != &Expr::Symbol(var.clone()) {
            return None;
        }
        let br = as_rat_tcb(b)?;
        br.is_positive().then_some(br)
    };
    if let (Some(base), Some(c)) = (unwrap_bx(lhs), as_rat_tcb(rhs)) {
        return Some(VExpModel::ConstBasePow { op, base, rhs: c });
    }
    if let (Some(c), Some(base)) = (as_rat_tcb(lhs), unwrap_bx(rhs)) {
        return Some(VExpModel::ConstBasePow {
            op: flip_op(op),
            base,
            rhs: c,
        });
    }
    None
}

fn extract_prod_pos_exp(lhs: &Expr, rhs: &Expr, var: &SymbolId) -> Option<VExpModel> {
    let prod = if rhs == &Expr::int(0) {
        lhs
    } else if lhs == &Expr::int(0) {
        rhs
    } else {
        return None;
    };
    let Expr::Mul(fs) = prod else {
        return None;
    };
    let mut alg = Vec::new();
    let mut saw = false;
    for f in fs {
        if matches!(f, Expr::Pow(b, e) if e.free_symbols().contains(var)
            && (matches!(b.as_ref(), Expr::Const(MathConst::E))
                || as_rat_tcb(b).is_some_and(|r| r.is_positive() && !r.is_one())))
        {
            saw = true;
        } else {
            alg.push(f.clone());
        }
    }
    if !saw || alg.is_empty() {
        return None;
    }
    let ae = if alg.len() == 1 {
        alg.remove(0)
    } else {
        Expr::mul(alg)
    };
    let mp = MultiPoly::from_expr(&ae).ok()??;
    if mp.degree_in(var) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let c1 = cs.get(&1)?.as_constant()?;
    let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let r_mp = c0
        .checked_neg()
        .ok()?
        .checked_scale(&c1.checked_recip().ok()?)
        .ok()?;
    Some(VExpModel::ProdPosExp {
        root_e: r_mp.to_expr(),
    })
}

fn extract_abs_exp_tcb(diff: &Expr, var: &SymbolId, param: Option<&SymbolId>) -> Option<VExpModel> {
    let mut bases = Vec::new();
    collect_abs_bases_tcb(diff, var, &mut bases);
    let mut base = bases.first()?.clone();
    for b in bases {
        let rt = b.checked_exact_sqrt().ok().flatten().unwrap_or(b);
        if rt < base {
            base = rt;
        }
    }
    if base <= Rat::one() {
        return None;
    }
    let t_sym = SymbolId::new("__vt");
    let rw = replace_abs_tcb(diff, var, &base, &t_sym)?;
    if rw.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    if mp.degree_in(&t_sym) != 2 {
        return None;
    }
    let cs = mp.coeffs_in(&t_sym);
    let to_u = |d: u32| -> Option<UniPoly> {
        let p = cs.get(&d).cloned().unwrap_or_else(MultiPoly::zero);
        match param {
            Some(sym) => mp_to_uni_tcb(&p, sym),
            None => mp_to_const_uni_tcb(&p),
        }
    };
    Some(VExpModel::PolyExp {
        op: RelOp::Eq,
        atom: VExpAtom {
            base_e: rat_expr_tcb(&base),
            base_gt1: true,
            slope: Rat::one(),
            shift: Rat::zero(),
        },
        a: to_u(2)?,
        b: to_u(1)?,
        c: to_u(0)?,
        poles: Vec::new(),
        abs_x: true,
    })
}

fn extract_const_exp_poly(
    op: RelOp,
    diff: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VExpModel> {
    let atom = find_exp_atom_tcb(diff, var)?;
    let t_sym = SymbolId::new("__vt");
    let rw = replace_exp_tcb(diff, var, &atom, &t_sym)?;
    if rw.free_symbols().contains(var) {
        return None;
    }
    let (num, den) = extract_multivar_rational(&rw).ok()??;
    if num.degree_in(&t_sym) > 2 || den.degree_in(&t_sym) > 2 {
        return None;
    }
    let poles = extract_exp_poles_tcb(&den, &t_sym)?;
    let cs = num.coeffs_in(&t_sym);
    let to_u = |d: u32| -> Option<UniPoly> {
        let p = cs.get(&d).cloned().unwrap_or_else(MultiPoly::zero);
        match param {
            Some(sym) => mp_to_uni_tcb(&p, sym),
            None => mp_to_const_uni_tcb(&p),
        }
    };
    Some(VExpModel::PolyExp {
        op,
        atom,
        a: to_u(2)?,
        b: to_u(1)?,
        c: to_u(0)?,
        poles,
        abs_x: false,
    })
}

fn extract_exp_poles_tcb(den: &MultiPoly, t_sym: &SymbolId) -> Option<Vec<Rat>> {
    if den.degree_in(t_sym) == 0 {
        return den.as_constant().is_some().then(Vec::new);
    }
    let u = mp_to_uni_tcb(den, t_sym)?;
    let mut out = Vec::new();
    for r in certified_roots_tcb(&u)? {
        if !r.b().is_zero() {
            return None;
        }
        if r.a().is_positive() {
            out.push(r.a().clone());
        }
    }
    Some(out)
}

fn collect_exp_crit(model: &VExpModel) -> Option<Vec<Rat>> {
    let mut polys = Vec::new();
    let mut only_pos = false;
    let mut crit = Vec::new();
    match model {
        VExpModel::VarBase { c_num, c_den, .. } => {
            only_pos = true;
            crit.push(Rat::one());
            polys.push(c_num.clone());
            polys.push(c_den.clone());
        }
        VExpModel::ConstBasePow { .. } | VExpModel::ProdPosExp { .. } => return Some(Vec::new()),
        VExpModel::PolyExp {
            a,
            b,
            c,
            poles,
            abs_x,
            ..
        } => collect_poly_exp_crit_polys(a, b, c, poles, *abs_x, &mut polys)?,
    }
    for p in &polys {
        for r in certified_roots_tcb(p)? {
            if !r.b().is_zero() {
                return None;
            }
            if !only_pos || r.a().is_positive() {
                crit.push(r.a().clone());
            }
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

fn collect_poly_exp_crit_polys(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    poles: &[Rat],
    abs_x: bool,
    polys: &mut Vec<UniPoly>,
) -> Option<()> {
    polys.extend([a.clone(), b.clone(), c.clone()]);
    if !a.is_zero() {
        let four_ac = a
            .checked_mul(c)
            .ok()?
            .checked_scale(&Rat::from_i64(4))
            .ok()?;
        polys.push(b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()?);
    }
    if abs_x {
        polys.push(a.checked_add(b).ok()?.checked_add(c).ok()?);
    }
    for p in poles {
        let p2 = p.checked_mul(p).ok()?;
        let at_p = a
            .checked_scale(&p2)
            .ok()?
            .checked_add(&b.checked_scale(p).ok()?)
            .ok()?
            .checked_add(c)
            .ok()?;
        polys.push(at_p);
    }
    Some(())
}
