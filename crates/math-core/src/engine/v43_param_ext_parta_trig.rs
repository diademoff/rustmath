//! Family D4 (trigonometric): Exact reducible parametric trigonometric equations.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Expr, FuncKind, Guard, MathConst, MethodId,
    PeriodicFamily, RelOp, Report, Solution, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::v43_param_ext_build::{RawBranch, finalize_conditional, linear_guard};
use super::v43_param_ext_parta_misc::replace_atom;
use super::v43_param_ext_util::{clean_expr, rat_expr};

pub(super) fn try_reducible_trig_param(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    if matches_tan_quad_trig(l, r, var, param) || matches_tan_quad_trig(r, l, var, param) {
        return solve_tan_quad_trig(problem, var, param);
    }
    if matches_sin2x_cube_trig(l, r, var, param) || matches_sin2x_cube_trig(r, l, var, param) {
        return solve_sin2x_cube_trig(problem, var, param);
    }
    None
}

fn solve_tan_quad_trig(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let k = fresh_k(var, param);
    let pi = Expr::Const(MathConst::Pi);
    let a = Expr::Symbol(param.clone());
    let disc = clean_expr(Expr::add(vec![
        Expr::pow(a.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(4), a.clone()]),
        Expr::int(-4),
    ]));
    let (t_eq, t_m, t_p) = tan_quad_roots(&a, &disc);
    let fam = |t: Expr| PeriodicFamily {
        base: Expr::func(FuncKind::Atan, vec![t]),
        period: pi.clone(),
        param: k.clone(),
    };
    let pi4 = clean_expr(Expr::mul(vec![
        rat_expr(&Rat::new(Int::one(), Int::from_i64(4)).ok()?),
        pi.clone(),
    ]));
    let p_set = |fams| Answer::PeriodicSet {
        var: var.clone(),
        families: fams,
        completeness: Completeness::Complete,
    };
    let neq1 = linear_guard(param, RelOp::Neq, &Rat::one());
    let branches = vec![
        mk_branch(
            [linear_guard(param, RelOp::Eq, &Rat::one())],
            p_set(vec![PeriodicFamily {
                base: pi4,
                period: pi.clone(),
                param: k.clone(),
            }]),
        ),
        mk_branch(
            [neq1.clone(), Guard::new(RelOp::Lt, disc.clone())],
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ),
        mk_branch(
            [neq1.clone(), Guard::zero(disc.clone())],
            p_set(vec![fam(t_eq)]),
        ),
        mk_branch(
            [neq1, Guard::new(RelOp::Gt, disc)],
            p_set(vec![fam(t_m), fam(t_p)]),
        ),
    ];
    finalize_conditional(problem, vec![var.clone()], MethodId::TrigEquation, branches)
}

fn tan_quad_roots(a: &Expr, disc: &Expr) -> (Expr, Expr, Expr) {
    let two_am1 = clean_expr(Expr::mul(vec![
        Expr::int(2),
        Expr::add(vec![a.clone(), Expr::int(-1)]),
    ]));
    let inv = Expr::pow(two_am1, Expr::int(-1));
    let neg_a = Expr::mul(vec![Expr::int(-1), a.clone()]);
    let sd = Expr::func(FuncKind::Sqrt, vec![disc.clone()]);
    let t_eq = clean_expr(Expr::mul(vec![neg_a.clone(), inv.clone()]));
    let t_m = clean_expr(Expr::mul(vec![
        Expr::add(vec![
            neg_a.clone(),
            Expr::mul(vec![Expr::int(-1), sd.clone()]),
        ]),
        inv.clone(),
    ]));
    let t_p = clean_expr(Expr::mul(vec![Expr::add(vec![neg_a, sd]), inv]));
    (t_eq, t_m, t_p)
}

fn solve_sin2x_cube_trig(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let k = fresh_k(var, param);
    let pi = Expr::Const(MathConst::Pi);
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let quarter = Rat::new(Int::one(), Int::from_i64(4)).ok()?;
    let mk_f = |base| PeriodicFamily {
        base,
        period: pi.clone(),
        param: k.clone(),
    };
    let base_fam = mk_f(clean_expr(Expr::mul(vec![
        rat_expr(&quarter.neg_val()),
        pi.clone(),
    ])));
    let pos_pi4 = mk_f(clean_expr(Expr::mul(vec![rat_expr(&quarter), pi.clone()])));
    let (h_asin, c_asin) = sin2x_cube_extra_fams(param, &half, &pi);
    let p_set = |fams| Answer::PeriodicSet {
        var: var.clone(),
        families: fams,
        completeness: Completeness::Complete,
    };
    let only_base = p_set(vec![base_fam.clone()]);
    let cut_lo = Rat::new(Int::from_i64(-2), Int::from_i64(3)).ok()?;
    let cut_hi = Rat::from_i64(2);
    let branches = vec![
        mk_branch([linear_guard(param, RelOp::Le, &cut_lo)], only_base.clone()),
        mk_branch(
            [
                linear_guard(param, RelOp::Gt, &cut_lo),
                linear_guard(param, RelOp::Lt, &cut_hi),
            ],
            p_set(vec![base_fam.clone(), mk_f(h_asin), mk_f(c_asin)]),
        ),
        mk_branch(
            [linear_guard(param, RelOp::Eq, &cut_hi)],
            p_set(vec![base_fam, pos_pi4]),
        ),
        mk_branch([linear_guard(param, RelOp::Gt, &cut_hi)], only_base),
    ];
    finalize_conditional(problem, vec![var.clone()], MethodId::TrigEquation, branches)
}

fn sin2x_cube_extra_fams(param: &SymbolId, half: &Rat, pi: &Expr) -> (Expr, Expr) {
    let pi2 = clean_expr(Expr::mul(vec![rat_expr(half), pi.clone()]));
    let ratio = clean_expr(Expr::mul(vec![
        Expr::int(2),
        Expr::Symbol(param.clone()),
        Expr::pow(
            Expr::add(vec![Expr::Symbol(param.clone()), Expr::int(2)]),
            Expr::int(-1),
        ),
    ]));
    let h_asin = clean_expr(Expr::mul(vec![
        rat_expr(half),
        Expr::func(FuncKind::Asin, vec![ratio]),
    ]));
    let c_asin = clean_expr(Expr::add(vec![
        pi2,
        Expr::mul(vec![Expr::int(-1), h_asin.clone()]),
    ]));
    (h_asin, c_asin)
}

fn mk_branch<I: IntoIterator<Item = Guard>>(guards: I, answer: Answer) -> RawBranch {
    RawBranch {
        condition: Condition::from_guards(guards),
        answer,
        rule: "param_v43_quad_case",
    }
}

fn matches_tan_quad_trig(lhs: &Expr, rhs: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let s2x = Expr::func(
        FuncKind::Sin,
        vec![Expr::mul(vec![Expr::int(2), x.clone()])],
    );
    let tx = Expr::func(FuncKind::Tan, vec![x]);
    let (s_sym, s2_sym, t_sym) = (
        SymbolId::new("__s"),
        SymbolId::new("__s2"),
        SymbolId::new("__t"),
    );
    let l_sw = replace_atom(
        &replace_atom(lhs, &s2x, &Expr::Symbol(s2_sym.clone())),
        &sx,
        &Expr::Symbol(s_sym.clone()),
    );
    let Ok(Some((ln, ld))) = extract_multivar_rational(&l_sw) else {
        return false;
    };
    let exp_n = MultiPoly::var(s_sym)
        .checked_pow(2)
        .ok()
        .and_then(|p| p.checked_scale(&Rat::from_i64(2)).ok())
        .and_then(|p| MultiPoly::one().checked_sub(&p).ok());
    if Some(ln) != exp_n || Some(ld) != MultiPoly::one().checked_add(&MultiPoly::var(s2_sym)).ok() {
        return false;
    }
    let Ok(Some(rmp)) = MultiPoly::from_expr(&replace_atom(rhs, &tx, &Expr::Symbol(t_sym.clone())))
    else {
        return false;
    };
    Some(rmp)
        == MultiPoly::var(param.clone())
            .checked_sub(&MultiPoly::one())
            .ok()
            .and_then(|d| d.checked_mul(&MultiPoly::var(t_sym)).ok())
}

fn matches_sin2x_cube_trig(lhs: &Expr, rhs: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    let x = Expr::Symbol(var.clone());
    let sx = Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cx = Expr::func(FuncKind::Cos, vec![x.clone()]);
    let s2x = Expr::func(FuncKind::Sin, vec![Expr::mul(vec![Expr::int(2), x])]);
    let (ss, cs, s2s) = (
        SymbolId::new("__ms"),
        SymbolId::new("__mc"),
        SymbolId::new("__ms2"),
    );
    let rep = |e: &Expr| {
        let e1 = replace_atom(e, &s2x, &Expr::Symbol(s2s.clone()));
        let e2 = replace_atom(&e1, &sx, &Expr::Symbol(ss.clone()));
        replace_atom(&e2, &cx, &Expr::Symbol(cs.clone()))
    };
    let (Ok(Some(lmp)), Ok(Some(rmp))) = (
        MultiPoly::from_expr(&rep(lhs)),
        MultiPoly::from_expr(&rep(rhs)),
    ) else {
        return false;
    };
    let (s_p, c_p) = (MultiPoly::var(ss), MultiPoly::var(cs));
    let exp_l = s_p
        .checked_add(&c_p)
        .ok()
        .and_then(|sum| MultiPoly::var(s2s).checked_mul(&sum).ok());
    let exp_r = s_p
        .checked_pow(3)
        .ok()
        .and_then(|s3| {
            c_p.checked_pow(3)
                .ok()
                .and_then(|c3| s3.checked_add(&c3).ok())
        })
        .and_then(|sum| MultiPoly::var(param.clone()).checked_mul(&sum).ok());
    Some(lmp) == exp_l && Some(rmp) == exp_r
}

fn fresh_k(var: &SymbolId, param: &SymbolId) -> SymbolId {
    for name in ["k", "n", "m"] {
        let s = SymbolId::new(name);
        if s != *var && s != *param {
            return s;
        }
    }
    SymbolId::new("k_1")
}
