//! Independent verifier for Family D4 Part 1b: irrational-discriminant
//! parametric exponential quadratics and 0-parameter exponential point branches.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, RelOp, Root, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{decode_param_constraints, region_witnesses_tcb};
use super::v43_param_ext_verify_opt::{v_rat_log, v_rewrite_exp_t};
use super::v43_param_ext_verify_parta::{v_ans_match, v_ans_match_surd};
use super::v43_param_ext_verify_util::{v_as_rat, v_certified_roots, v_diff_expr, v_mp_to_uni};

struct VExpQuad {
    base: i64,
    dir: i64,
    a: UniPoly,
    b: UniPoly,
    c: UniPoly,
    disc: UniPoly,
}

pub(super) fn is_exp_quad_irrat(prob: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    v_extract_exp_quad_irrat(prob, var, param).is_some()
}

fn v_extract_exp_quad_irrat(prob: &Expr, var: &SymbolId, param: &SymbolId) -> Option<VExpQuad> {
    let Expr::Rel(RelOp::Eq, l, r) = prob else {
        return None;
    };
    let diff = v_diff_expr(l, r);
    let ts = SymbolId::new("__veqt");
    for base in [2_i64, 3, 5, 7] {
        for neg_dir in [false, true] {
            let Some(rw) = v_rewrite_exp_t(&diff, var, &ts, base, neg_dir) else {
                continue;
            };
            if rw.free_symbols().contains(var) {
                continue;
            }
            let Ok(Some(mp)) = MultiPoly::from_expr(&rw) else {
                continue;
            };
            if mp.degree_in(&ts) != 2 {
                continue;
            }
            let cs = mp.coeffs_in(&ts);
            let a = v_mp_to_uni(cs.get(&2)?, param)?;
            let b = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
            let c = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
            let disc = b
                .checked_mul(&b)
                .ok()?
                .checked_sub(
                    &a.checked_mul(&c)
                        .ok()?
                        .checked_scale(&Rat::from_i64(4))
                        .ok()?,
                )
                .ok()?;
            let droots = v_certified_roots(&disc)?;
            if droots.iter().all(|s| s.b().is_zero()) {
                continue;
            }
            return Some(VExpQuad {
                base,
                dir: if neg_dir { -1 } else { 1 },
                a,
                b,
                c,
                disc,
            });
        }
    }
    None
}

pub(super) fn v_check_exp_quad_irrat(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let m = v_extract_exp_quad_irrat(ctx.original_problem, var, param)?;
    let pc = decode_param_constraints(ctx.active_domain, param)?;
    let mut extra = Vec::new();
    for cp in [&m.a, &m.b, &m.c, &m.disc] {
        extra.extend(v_certified_roots(cp)?);
    }
    let wits = region_witnesses_tcb(&pc, &extra)?;
    let claimed = ctx.answer?;
    for (pt, _) in &wits {
        if !v_verify_exp_quad_at(&m, param, pt, claimed) {
            return Some(Err(VerifyFailure::NonZeroResidual));
        }
    }
    Some(Ok(Confidence::Proved))
}

fn v_verify_exp_quad_at(m: &VExpQuad, param: &SymbolId, pt: &QuadSurd, claimed: &Answer) -> bool {
    let (Ok(av), Ok(bv), Ok(cv), Ok(dv)) = (
        m.a.eval_surd(pt),
        m.b.eval_surd(pt),
        m.c.eval_surd(pt),
        m.disc.eval_surd(pt),
    ) else {
        return false;
    };
    if av.is_zero() {
        return v_verify_exp_lin_root(m, param, pt, &bv, &cv, claimed);
    }
    let Ok(d_sign) = dv.sign_real() else {
        return false;
    };
    if d_sign == Ordering::Less {
        return matches!(
            claimed,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        );
    }
    let Ok(two_a) = av.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))) else {
        return false;
    };
    let Ok(nb) = QuadSurd::from_rat(&Rat::zero()).checked_sub(&bv) else {
        return false;
    };
    if d_sign == Ordering::Equal {
        let Ok(tv) = nb.checked_div(&two_a) else {
            return false;
        };
        return v_match_single_t(m, param, pt, &tv, claimed);
    }
    v_verify_exp_pos_disc(m, param, pt, &nb, &two_a, &dv, claimed)
}

fn v_verify_exp_pos_disc(
    m: &VExpQuad,
    param: &SymbolId,
    pt: &QuadSurd,
    nb: &QuadSurd,
    two_a: &QuadSurd,
    dv: &QuadSurd,
    claimed: &Answer,
) -> bool {
    if !dv.b().is_zero() {
        return false;
    }
    let Ok(sd) = QuadSurd::from_sqrt_rat(dv.a()) else {
        return false;
    };
    let mut rs = Vec::new();
    for cand in [
        nb.checked_sub(&sd).and_then(|n| n.checked_div(two_a)),
        nb.checked_add(&sd).and_then(|n| n.checked_div(two_a)),
    ] {
        if let Ok(tv) = cand
            && tv.sign_real().ok() == Some(Ordering::Greater)
        {
            rs.push(Root {
                expr: v_lift_log(tv.to_expr(), m.base, m.dir),
                multiplicity: 1,
            });
        }
    }
    let exp = if rs.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::RootSet {
            roots: rs,
            completeness: Completeness::Complete,
        }
    };
    v_ans_match_surd(claimed, &exp, param, pt)
}

fn v_verify_exp_lin_root(
    m: &VExpQuad,
    param: &SymbolId,
    pt: &QuadSurd,
    bv: &QuadSurd,
    cv: &QuadSurd,
    claimed: &Answer,
) -> bool {
    if bv.is_zero() {
        return matches!(
            claimed,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        );
    }
    let Ok(tv) = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(cv)
        .and_then(|n| n.checked_div(bv))
    else {
        return false;
    };
    v_match_single_t(m, param, pt, &tv, claimed)
}

fn v_match_single_t(
    m: &VExpQuad,
    param: &SymbolId,
    pt: &QuadSurd,
    tv: &QuadSurd,
    claimed: &Answer,
) -> bool {
    if tv.sign_real().ok() != Some(Ordering::Greater) {
        return matches!(
            claimed,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        );
    }
    let exp = Answer::RootSet {
        roots: vec![Root {
            expr: v_lift_log(tv.to_expr(), m.base, m.dir),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    v_ans_match_surd(claimed, &exp, param, pt)
}

fn v_lift_log(t_e: Expr, base: i64, dir: i64) -> Expr {
    if let Some(r) = v_as_rat(&t_e)
        && let Some(k) = v_rat_log(&r, base)
    {
        return Expr::int(k * dir);
    }
    let lg = Expr::log(t_e, Expr::int(base));
    if dir == 1 {
        lg
    } else {
        Expr::mul(vec![Expr::int(-1), lg])
    }
}

pub(super) fn v_check_0param_exp(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(RelOp::Eq, l, r) = ctx.original_problem else {
        return None;
    };
    let claimed = ctx.answer?;
    let diff = v_diff_expr(l, r);
    let ts = SymbolId::new("__v0et");
    for base in [2_i64, 3, 5, 7] {
        for neg_dir in [false, true] {
            let Some(rw) = v_rewrite_exp_t(&diff, var, &ts, base, neg_dir) else {
                continue;
            };
            if rw.free_symbols().contains(var) {
                continue;
            }
            let Ok(Some(u)) = UniPoly::from_expr(&rw, &ts) else {
                continue;
            };
            if !u.degree().is_some_and(|d| d == 1 || d == 2) {
                continue;
            }
            let dir = if neg_dir { -1 } else { 1 };
            let mut rs = Vec::new();
            for s in v_certified_roots(&u)? {
                if s.sign_real().ok()? == Ordering::Greater {
                    rs.push(Root {
                        expr: v_lift_log(s.to_expr(), base, dir),
                        multiplicity: 1,
                    });
                }
            }
            let exp = if rs.is_empty() {
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                }
            } else {
                Answer::RootSet {
                    roots: rs,
                    completeness: Completeness::Complete,
                }
            };
            return Some(if v_ans_match(claimed, &exp, None) {
                Ok(Confidence::Proved)
            } else {
                Err(VerifyFailure::NonZeroResidual)
            });
        }
    }
    None
}
