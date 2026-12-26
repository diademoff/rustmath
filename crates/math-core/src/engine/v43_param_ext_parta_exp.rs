//! Family D4 (exponential): Quadratic in `b^(+-x)` with irrational `QuadSurd` discriminant roots.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Expr, FuncKind, Guard, MethodId, RelOp, Report, Root,
    Solution, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{RawBranch, finalize_conditional, linear_guard};
use super::v43_param_ext_opt::{exact_rat_base_log, rewrite_exp_in_t};
use super::v43_param_ext_util::{
    as_rat, certified_uni_roots, clean_expr, diff_expr, mp_to_uni, poly_ratio_expr, rat_expr,
    sort_surds, surd_cell_samples,
};

struct ExpQuadModel {
    base: i64,
    exp_dir: i64,
    a: UniPoly,
    b: UniPoly,
    c: UniPoly,
    disc: UniPoly,
    d_roots: Vec<QuadSurd>,
    d_monic: Expr,
}

/// Solves `A(p)*t^2 + B(p)*t + C(p) = 0` (`t = base^(+-x) > 0`) when `disc` has irrational `QuadSurd` roots.
pub(super) fn try_exp_quad_irrat_disc(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    let diff = diff_expr(l, r);
    for base in [2_i64, 3, 5, 7] {
        for neg_dir in [false, true] {
            let Some(model) = extract_exp_quad_model(&diff, var, param, base, neg_dir) else {
                continue;
            };
            if let Some(res) = solve_exp_quad_tree(problem, var, param, &model) {
                return Some(res);
            }
        }
    }
    None
}

fn extract_exp_quad_model(
    diff: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    base: i64,
    neg_dir: bool,
) -> Option<ExpQuadModel> {
    let t_sym = SymbolId::new("__eqt");
    let rw = rewrite_exp_in_t(diff, var, &t_sym, base, neg_dir)?;
    if rw.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    if mp.degree_in(&t_sym) != 2 {
        return None;
    }
    let cs = mp.coeffs_in(&t_sym);
    let a = mp_to_uni(cs.get(&2)?, param)?;
    let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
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
    let d_roots = certified_uni_roots(&disc)?;
    if d_roots.iter().all(|s| s.b().is_zero()) {
        return None;
    }
    if a.degree().unwrap_or(0) > 1
        || b.degree().unwrap_or(0) > 1
        || c.degree().unwrap_or(0) > 1
        || disc.degree() != Some(2)
    {
        return None;
    }
    Some(ExpQuadModel {
        base,
        exp_dir: if neg_dir { -1 } else { 1 },
        d_monic: clean_expr(disc.monic().ok()?.to_expr(param)),
        a,
        b,
        c,
        disc,
        d_roots,
    })
}

fn solve_exp_quad_tree(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    m: &ExpQuadModel,
) -> Option<(Solution, Report)> {
    let mut pt_cuts = Vec::new();
    for p in [&m.a, &m.c] {
        if p.degree() == Some(1) {
            pt_cuts.push(p.coeff(0).neg_val().checked_div(&p.coeff(1)).ok()?);
        }
    }
    pt_cuts.sort();
    pt_cuts.dedup();
    let b_cut = (m.b.degree() == Some(1))
        .then(|| m.b.coeff(0).neg_val().checked_div(&m.b.coeff(1)).ok())
        .flatten()
        .filter(|r| !pt_cuts.contains(r));
    let mut out = Vec::new();
    emit_ternary_cuts(
        param,
        m,
        Vec::new(),
        None,
        None,
        &pt_cuts,
        b_cut.as_ref(),
        &mut out,
    )?;
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::ParametricStandard,
        out,
    )
}

#[allow(clippy::too_many_arguments)]
fn emit_ternary_cuts(
    param: &SymbolId,
    m: &ExpQuadModel,
    prefix: Vec<Guard>,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
    pt_cuts: &[Rat],
    b_cut: Option<&Rat>,
    out: &mut Vec<RawBranch>,
) -> Option<()> {
    let Some((first, tail)) = pt_cuts.split_first() else {
        if let Some(bc) = b_cut
            && lo.is_none_or(|l| bc > l)
            && hi.is_none_or(|h| bc < h)
        {
            let mut g_lo = prefix.clone();
            g_lo.push(linear_guard(param, RelOp::Lt, bc));
            emit_exp_quad_leaf(param, m, g_lo, lo, Some(bc), out)?;
            let mut g_hi = prefix;
            g_hi.push(linear_guard(param, RelOp::Ge, bc));
            return emit_exp_quad_leaf(param, m, g_hi, Some(bc), hi, out);
        }
        return emit_exp_quad_leaf(param, m, prefix, lo, hi, out);
    };
    let mut g_lt = prefix.clone();
    g_lt.push(linear_guard(param, RelOp::Lt, first));
    emit_ternary_cuts(param, m, g_lt, lo, Some(first), &[], b_cut, out)?;
    let mut g_eq = prefix.clone();
    g_eq.push(linear_guard(param, RelOp::Eq, first));
    out.push(RawBranch {
        condition: Condition::from_guards(g_eq),
        answer: eval_exp_pt_branch(m, first)?,
        rule: "param_v43_quad_case",
    });
    let mut g_gt = prefix;
    g_gt.push(linear_guard(param, RelOp::Gt, first));
    emit_ternary_cuts(param, m, g_gt, Some(first), hi, tail, b_cut, out)
}

fn emit_exp_quad_leaf(
    param: &SymbolId,
    m: &ExpQuadModel,
    guards: Vec<Guard>,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
    out: &mut Vec<RawBranch>,
) -> Option<()> {
    let has_inside_d = m.d_roots.iter().any(|dr| {
        lo.is_none_or(|l| dr.cmp_real(&QuadSurd::from_rat(l)).ok() == Some(Ordering::Greater))
            && hi.is_none_or(|h| dr.cmp_real(&QuadSurd::from_rat(h)).ok() == Some(Ordering::Less))
    });
    if !has_inside_d {
        let sample = pick_rat_in_open(lo, hi)?;
        out.push(RawBranch {
            condition: Condition::from_guards(guards),
            answer: build_exp_quad_open_ans(param, m, &sample)?,
            rule: "param_v43_quad_case",
        });
        return Some(());
    }
    let sample_dpos = pick_rat_where_disc(lo, hi, &m.disc, true)?;
    let ans_dpos = build_exp_quad_open_ans(param, m, &sample_dpos)?;
    if matches!(ans_dpos, Answer::NoSolution { .. }) {
        out.push(RawBranch {
            condition: Condition::from_guards(guards),
            answer: ans_dpos,
            rule: "param_v43_quad_case",
        });
        return Some(());
    }
    push_disc_split_branches(param, m, guards, ans_dpos, out)
}

fn push_disc_split_branches(
    param: &SymbolId,
    m: &ExpQuadModel,
    guards: Vec<Guard>,
    ans_dpos: Answer,
    out: &mut Vec<RawBranch>,
) -> Option<()> {
    let (lt_op, gt_op) = if m.disc.leading_coeff()?.is_negative() {
        (RelOp::Gt, RelOp::Lt)
    } else {
        (RelOp::Lt, RelOp::Gt)
    };
    let mut g_neg = guards.clone();
    g_neg.push(Guard::new(lt_op, m.d_monic.clone()));
    out.push(RawBranch {
        condition: Condition::from_guards(g_neg),
        answer: Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        rule: "param_v43_quad_case",
    });
    let mut g_eq = guards.clone();
    g_eq.push(Guard::zero(m.d_monic.clone()));
    let eq_t = poly_ratio_expr(
        &m.b.checked_neg().ok()?,
        &m.a.checked_scale(&Rat::from_i64(2)).ok()?,
        param,
    )?;
    out.push(RawBranch {
        condition: Condition::from_guards(g_eq),
        answer: Answer::RootSet {
            roots: vec![Root {
                expr: lift_t_log(eq_t, m.base, m.exp_dir),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        },
        rule: "param_v43_quad_case",
    });
    let mut g_pos = guards;
    g_pos.push(Guard::new(gt_op, m.d_monic.clone()));
    out.push(RawBranch {
        condition: Condition::from_guards(g_pos),
        answer: ans_dpos,
        rule: "param_v43_quad_case",
    });
    Some(())
}

fn eval_exp_pt_branch(m: &ExpQuadModel, pt: &Rat) -> Option<Answer> {
    let (av, bv, cv) = (
        m.a.eval_rat(pt).ok()?,
        m.b.eval_rat(pt).ok()?,
        m.c.eval_rat(pt).ok()?,
    );
    let tv = if av.is_zero() {
        if bv.is_zero() {
            return Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            });
        }
        cv.neg_val().checked_div(&bv).ok()?
    } else if cv.is_zero() {
        bv.neg_val().checked_div(&av).ok()?
    } else {
        return None;
    };
    if !tv.is_positive() {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    Some(Answer::RootSet {
        roots: vec![Root {
            expr: lift_t_log(rat_expr(&tv), m.base, m.exp_dir),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    })
}

fn build_exp_quad_open_ans(param: &SymbolId, m: &ExpQuadModel, sample: &Rat) -> Option<Answer> {
    let (av, bv, dv) = (
        m.a.eval_rat(sample).ok()?,
        m.b.eval_rat(sample).ok()?,
        m.disc.eval_rat(sample).ok()?,
    );
    if av.is_zero() || dv.is_negative() {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    let sd_v = QuadSurd::from_sqrt_rat(&dv).ok()?;
    let two_a = QuadSurd::from_rat(&av.checked_mul(&Rat::from_i64(2)).ok()?);
    let nb = QuadSurd::from_rat(&bv.neg_val());
    let tm = nb.checked_sub(&sd_v).ok()?.checked_div(&two_a).ok()?;
    let tp = nb.checked_add(&sd_v).ok()?.checked_div(&two_a).ok()?;
    let mut roots = Vec::new();
    for (tv, sgn) in [(&tm, -1_i64), (&tp, 1_i64)] {
        if tv.sign_real().ok()? == Ordering::Greater {
            let expr = lift_t_log(quad_root_expr(m, param, sgn)?, m.base, m.exp_dir);
            roots.push(Root {
                expr,
                multiplicity: 1,
            });
        }
    }
    if roots.is_empty() {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    roots.sort_by(|x, y| x.expr.cmp(&y.expr));
    Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    })
}

fn quad_root_expr(m: &ExpQuadModel, param: &SymbolId, sgn: i64) -> Option<Expr> {
    let sd = Expr::func(FuncKind::Sqrt, vec![clean_expr(m.disc.to_expr(param))]);
    let den = clean_expr(m.a.checked_scale(&Rat::from_i64(2)).ok()?.to_expr(param));
    let nb = clean_expr(m.b.checked_neg().ok()?.to_expr(param));
    Some(clean_expr(Expr::mul(vec![
        Expr::add(vec![nb, Expr::mul(vec![Expr::int(sgn), sd])]),
        Expr::pow(den, Expr::int(-1)),
    ])))
}

fn lift_t_log(t_e: Expr, base: i64, exp_dir: i64) -> Expr {
    if let Some(r) = as_rat(&t_e)
        && let Some(k) = exact_rat_base_log(&r, base)
    {
        return Expr::int(k * exp_dir);
    }
    let lg = Expr::log(t_e, Expr::int(base));
    if exp_dir == 1 {
        clean_expr(lg)
    } else {
        clean_expr(Expr::mul(vec![Expr::int(-1), lg]))
    }
}

fn pick_rat_in_open(lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Rat> {
    let two = Rat::from_i64(2);
    match (lo, hi) {
        (Some(l), Some(h)) => l.checked_add(h).ok()?.checked_div(&two).ok(),
        (Some(l), None) => l.checked_add(&Rat::one()).ok(),
        (None, Some(h)) => h.checked_sub(&Rat::one()).ok(),
        (None, None) => Some(Rat::zero()),
    }
}

fn pick_rat_where_disc(
    lo: Option<&Rat>,
    hi: Option<&Rat>,
    disc: &UniPoly,
    want_pos: bool,
) -> Option<Rat> {
    let mut pts = certified_uni_roots(disc)?;
    if let Some(l) = lo {
        pts.push(QuadSurd::from_rat(l));
    }
    if let Some(h) = hi {
        pts.push(QuadSurd::from_rat(h));
    }
    for s in surd_cell_samples(&sort_surds(pts)?)? {
        if !s.b().is_zero() {
            continue;
        }
        let r = s.a();
        if lo.is_some_and(|l| r <= l) || hi.is_some_and(|h| r >= h) {
            continue;
        }
        let dv = disc.eval_rat(r).ok()?;
        if (want_pos && dv.is_positive()) || (!want_pos && dv.is_negative()) {
            return Some(r.clone());
        }
    }
    None
}
