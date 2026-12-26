//! Pure exact Sturm + algebraic lifting TCB verifier for rational single-atom
//! trigonometric inequalities (`Confidence::Proved`, zero floats).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Confidence, Expr, FuncKind, MathConst, PeriodicInterval, RelOp, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{interval_roots, interval_scan, rational_eval, sturm, trig_equiv_angles};
use super::alg_check::match_u_intervals;
use super::eval_util::{AngleLin, cmp_const_real, const_eq, holds_ord, linear_angle, pi_expr};
use super::rat_rw::{smallest_trig_arg, tcb_rw_atom};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TcbAtom {
    Sin,
    Cos,
    Tan,
    Cot,
}

type TInterval = (Option<QuadSurd>, Option<QuadSurd>, bool, bool);
type UInterval = (Expr, Expr, bool, bool);

/// Pure exact rational single-atom verification (`N(t)/D(t) op 0` via Sturm completeness).
pub(super) fn verify_rational_single_atom(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    intervals: Option<&[PeriodicInterval]>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let base_u = smallest_trig_arg(left, right, var)?;
    let lin = linear_angle(&base_u, var)?;
    let t_sym = SymbolId::new("__tcb_t");
    let t_e = Expr::Symbol(t_sym.clone());
    for atom in [TcbAtom::Sin, TcbAtom::Cos, TcbAtom::Tan, TcbAtom::Cot] {
        let (mut ex_zero, mut ex_pm1) = (false, false);
        let (Some(nl), Some(nr)) = (
            tcb_rw_atom(left, &base_u, atom, &t_e, &mut ex_zero, &mut ex_pm1),
            tcb_rw_atom(right, &base_u, atom, &t_e, &mut ex_zero, &mut ex_pm1),
        ) else {
            continue;
        };
        if nl.free_symbols().contains(var) || nr.free_symbols().contains(var) {
            continue;
        }
        let Some((num, den)) = rational_eval::univariate_fraction(&nl, &nr, &t_sym) else {
            continue;
        };
        if let Some(res) =
            check_rat_atom_sturm(op, &num, &den, atom, ex_zero, ex_pm1, &lin, intervals)
        {
            return Some(res);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn check_rat_atom_sturm(
    op: RelOp,
    num: &UniPoly,
    den: &UniPoly,
    atom: TcbAtom,
    ex_zero: bool,
    ex_pm1: bool,
    lin: &AngleLin,
    intervals: Option<&[PeriodicInterval]>,
) -> Option<Result<Confidence, VerifyFailure>> {
    let t_ivs = exact_t_intervals(op, num, den, atom, ex_zero, ex_pm1)?;
    let Some(claimed) = intervals else {
        return Some(
            t_ivs
                .is_empty()
                .then_some(Confidence::Proved)
                .ok_or(VerifyFailure::NoSolutionUnproved),
        );
    };
    if t_ivs.is_empty() {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    let unit_pi = if matches!(atom, TcbAtom::Tan | TcbAtom::Cot) {
        1
    } else {
        2
    };
    let u_raw = lift_t_intervals_exact(&t_ivs, atom)?;
    let u_merged = merge_u_intervals_exact(u_raw, unit_pi)?;
    match_u_intervals(&u_merged, unit_pi, lin, claimed).then_some(Ok(Confidence::Proved))
}

fn exact_t_intervals(
    op: RelOp,
    num: &UniPoly,
    den: &UniPoly,
    atom: TcbAtom,
    ex_zero: bool,
    ex_pm1: bool,
) -> Option<Vec<TInterval>> {
    let mut crit = Vec::new();
    for p in [num, den] {
        if !p.is_zero() {
            let rs = interval_roots::roots_of(p)?;
            if sturm::real_root_count(p) != Ok(rs.len()) {
                return None;
            }
            crit.extend(rs);
        }
    }
    if matches!(atom, TcbAtom::Sin | TcbAtom::Cos) || ex_pm1 {
        crit.push(QuadSurd::from_rat(&Rat::from_i64(-1)));
        crit.push(QuadSurd::from_rat(&Rat::one()));
    }
    if ex_zero {
        crit.push(QuadSurd::from_rat(&Rat::zero()));
    }
    let pts = interval_roots::sorted_critical(crit)?;
    let samples = interval_scan::cell_samples(&pts)?;
    let pt_ok: Vec<bool> = pts
        .iter()
        .map(|t| eval_t_holds(op, num, den, atom, ex_zero, ex_pm1, t))
        .collect::<Option<_>>()?;
    let cell_ok: Vec<bool> = samples
        .iter()
        .map(|t| eval_t_holds(op, num, den, atom, ex_zero, ex_pm1, t))
        .collect::<Option<_>>()?;
    Some(build_t_intervals(&pts, &pt_ok, &cell_ok))
}

fn eval_t_holds(
    op: RelOp,
    num: &UniPoly,
    den: &UniPoly,
    atom: TcbAtom,
    ex_zero: bool,
    ex_pm1: bool,
    t: &QuadSurd,
) -> Option<bool> {
    let (one, neg1) = (
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if matches!(atom, TcbAtom::Sin | TcbAtom::Cos)
        && (t.cmp_real(&neg1).ok()? == Ordering::Less
            || t.cmp_real(&one).ok()? == Ordering::Greater)
    {
        return Some(false);
    }
    if (ex_zero && t.is_zero()) || (ex_pm1 && (*t == one || *t == neg1)) {
        return Some(false);
    }
    let ds = den.eval_surd(t).ok()?.sign_real().ok()?;
    if ds == Ordering::Equal {
        return Some(false);
    }
    let ns = num.eval_surd(t).ok()?.sign_real().ok()?;
    let s = if ds == Ordering::Less {
        ns.reverse()
    } else {
        ns
    };
    Some(holds_ord(op, s))
}

fn build_t_intervals(pts: &[QuadSurd], pt_ok: &[bool], cell_ok: &[bool]) -> Vec<TInterval> {
    if pts.is_empty() {
        return if cell_ok.first().copied().unwrap_or(false) {
            vec![(None, None, false, false)]
        } else {
            Vec::new()
        };
    }
    let mut out = Vec::new();
    let mut cur: Option<(Option<QuadSurd>, bool)> = cell_ok[0].then_some((None, false));
    for (i, pt) in pts.iter().enumerate() {
        let (p_in, next_c) = (pt_ok[i], cell_ok[i + 1]);
        match (cur.take(), p_in, next_c) {
            (Some(st), true, true) => cur = Some(st),
            (Some((lo, lc)), true, false) => out.push((lo, Some(pt.clone()), lc, true)),
            (Some((lo, lc)), false, true) => {
                out.push((lo, Some(pt.clone()), lc, false));
                cur = Some((Some(pt.clone()), false));
            }
            (Some((lo, lc)), false, false) => out.push((lo, Some(pt.clone()), lc, false)),
            (None, true, true) => cur = Some((Some(pt.clone()), true)),
            (None, true, false) => out.push((Some(pt.clone()), Some(pt.clone()), true, true)),
            (None, false, true) => cur = Some((Some(pt.clone()), false)),
            (None, false, false) => {}
        }
    }
    if let Some((lo, lc)) = cur {
        out.push((lo, None, lc, false));
    }
    out
}

fn lift_t_intervals_exact(t_ivs: &[TInterval], atom: TcbAtom) -> Option<Vec<UInterval>> {
    let mut out = Vec::new();
    for (lo, hi, lc, hc) in t_ivs {
        let mut pieces = match atom {
            TcbAtom::Sin => lift_sin_exact(lo.as_ref()?, hi.as_ref()?, *lc, *hc),
            TcbAtom::Cos => lift_cos_exact(lo.as_ref()?, hi.as_ref()?, *lc, *hc),
            TcbAtom::Tan => lift_tan_cot_exact(lo.as_ref(), hi.as_ref(), *lc, *hc, true)?,
            TcbAtom::Cot => lift_tan_cot_exact(lo.as_ref(), hi.as_ref(), *lc, *hc, false)?,
        };
        out.append(&mut pieces);
    }
    Some(out)
}

fn tcb_principal_angle(kind: FuncKind, val: &QuadSurd) -> Expr {
    let e = val.to_expr();
    trig_equiv_angles::special_value(kind, &e).unwrap_or_else(|| Expr::func(kind, vec![e]))
}

fn lift_sin_exact(a: &QuadSurd, b: &QuadSurd, lc: bool, hc: bool) -> Vec<UInterval> {
    let (pi, two_pi) = (Expr::Const(MathConst::Pi), pi_expr(&Rat::from_i64(2)));
    let (one, neg1) = (
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if *a == neg1 && *b == one && lc && hc {
        return vec![(Expr::int(0), two_pi, true, true)];
    }
    let (aa, ab) = (
        tcb_principal_angle(FuncKind::Asin, a),
        tcb_principal_angle(FuncKind::Asin, b),
    );
    let ma = Expr::add(vec![pi.clone(), Expr::mul(vec![Expr::int(-1), aa.clone()])]);
    let mb = Expr::add(vec![pi, Expr::mul(vec![Expr::int(-1), ab.clone()])]);
    if *b == one && hc {
        return vec![(aa, ma, lc, lc)];
    }
    if *a == neg1 && lc {
        return vec![(mb, Expr::add(vec![two_pi, ab]), hc, hc)];
    }
    let mut out = vec![(aa, ab, lc, hc)];
    if !(*a == *b && (*a == one || *a == neg1)) {
        out.push((mb, ma, hc, lc));
    }
    out
}

fn lift_cos_exact(a: &QuadSurd, b: &QuadSurd, lc: bool, hc: bool) -> Vec<UInterval> {
    let two_pi = pi_expr(&Rat::from_i64(2));
    let (one, neg1) = (
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if *a == neg1 && *b == one && lc && hc {
        return vec![(Expr::int(0), two_pi, true, true)];
    }
    let (ba, bb) = (
        tcb_principal_angle(FuncKind::Acos, a),
        tcb_principal_angle(FuncKind::Acos, b),
    );
    if *b == one && hc {
        return vec![(Expr::mul(vec![Expr::int(-1), ba.clone()]), ba, lc, lc)];
    }
    if *a == neg1 && lc {
        return vec![(
            bb.clone(),
            Expr::add(vec![two_pi, Expr::mul(vec![Expr::int(-1), bb])]),
            hc,
            hc,
        )];
    }
    let mut out = vec![(bb.clone(), ba.clone(), hc, lc)];
    if !(*a == *b && (*a == one || *a == neg1)) {
        out.push((
            Expr::add(vec![two_pi.clone(), Expr::mul(vec![Expr::int(-1), ba])]),
            Expr::add(vec![two_pi, Expr::mul(vec![Expr::int(-1), bb])]),
            lc,
            hc,
        ));
    }
    out
}

fn lift_tan_cot_exact(
    a: Option<&QuadSurd>,
    b: Option<&QuadSurd>,
    lc: bool,
    hc: bool,
    is_tan: bool,
) -> Option<Vec<UInterval>> {
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let neg_half = Expr::mul(vec![Expr::int(-1), half_pi.clone()]);
    let pi = Expr::Const(MathConst::Pi);
    if is_tan {
        let lo = a.map_or(neg_half, |s| tcb_principal_angle(FuncKind::Atan, s));
        let hi = b.map_or(half_pi, |s| tcb_principal_angle(FuncKind::Atan, s));
        Some(vec![(lo, hi, lc, hc)])
    } else {
        let lo = b.map_or_else(|| Expr::int(0), |s| tcb_principal_angle(FuncKind::Acot, s));
        let hi = a.map_or(pi, |s| tcb_principal_angle(FuncKind::Acot, s));
        Some(vec![(lo, hi, hc, lc)])
    }
}

fn merge_u_intervals_exact(mut ivs: Vec<UInterval>, unit_pi: i64) -> Option<Vec<UInterval>> {
    for i in 1..ivs.len() {
        let mut j = i;
        while j > 0 {
            let ord = cmp_const_real(&ivs[j - 1].0, &ivs[j].0)?;
            if ord == Ordering::Greater {
                ivs.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
    let mut out: Vec<UInterval> = Vec::new();
    for cur in ivs {
        if let Some(prev) = out.last_mut()
            && const_eq(&prev.1, &cur.0)
            && (prev.3 || cur.2)
        {
            prev.1 = cur.1;
            prev.3 = cur.3;
            continue;
        }
        out.push(cur);
    }
    if out.len() >= 2 {
        let per_u = pi_expr(&Rat::from_i64(unit_pi));
        let first_lo = out[0].0.clone();
        let last_hi = out[out.len() - 1].1.clone();
        let span = Expr::add(vec![last_hi, Expr::mul(vec![Expr::int(-1), first_lo])]);
        if const_eq(&span, &per_u) && (out[out.len() - 1].3 || out[0].2) {
            let first = out.remove(0);
            if let Some(last) = out.last_mut() {
                last.1 = Expr::add(vec![first.1, per_u]);
                last.3 = first.3;
            }
        }
    }
    Some(out)
}
