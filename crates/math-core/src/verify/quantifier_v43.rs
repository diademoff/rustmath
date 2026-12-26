//! Real polynomial projections. Only a complete rational partition may be certified.
use super::{
    VerificationContext, numeric_eval::rat_expr, param_v43_quad_roots::cuts,
    solution::difference_expr, sturm,
};
use crate::ast::{
    Answer, BaseSet, Bound, Confidence::Proved, Domain, Expr, Interval, Obligation, RelOp, RuleId,
    Step, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::{MultiPoly, UniPoly as P, unipoly::total_polynomial};
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
pub(crate) enum Quantifier {
    All,
    Count(RelOp, usize),
}

impl Quantifier {
    /// `None` denotes an infinite solution set, including a nonempty open interval.
    pub(crate) fn accepts(self, all: bool, finite: Option<usize>) -> bool {
        let Self::Count(op, bound) = self else {
            return all;
        };
        let cmp = finite.map_or(core::cmp::Ordering::Greater, |n| n.cmp(&bound));
        match op {
            RelOp::Eq => cmp.is_eq(),
            RelOp::Neq => cmp.is_ne(),
            RelOp::Ge => cmp.is_ge(),
            RelOp::Gt => cmp.is_gt(),
            RelOp::Le => cmp.is_le(),
            RelOp::Lt => cmp.is_lt(),
        }
    }

    fn distinguishes_finite_counts(self) -> bool {
        (1..=2).any(|n| self.accepts(false, Some(n)) != self.accepts(false, Some(0)))
    }
}

pub(crate) struct Query {
    pub kind: Quantifier,
    pub positive: bool,
    pub op: RelOp,
    pub var: SymbolId,
    pub pieces: Vec<(Interval, P)>,
}

fn call(e: &Expr) -> Option<(&str, &[Expr])> {
    match e {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } => Some((name.as_str(), args)),
        _ => None,
    }
}

pub(crate) fn applies(e: &Expr) -> bool {
    let head = if let Expr::Rel(_, l, _) = e {
        l.as_ref()
    } else {
        e
    };
    matches!(head, Expr::FuncCall { name, .. } if matches!(name.as_str(),
        "forall_rel" | "exists_rel" | "exists_uniq_rel" | "nexists_rel" | "card_set"))
}

fn predicate(input: &Expr) -> Option<(Quantifier, &[Expr])> {
    use Quantifier::{All, Count};
    if let Expr::Rel(op, lhs, rhs) = input {
        let ("card_set", [set]) = call(lhs)? else {
            return None;
        };
        let ("set_builder", args) = call(set)? else {
            return None;
        };
        let Expr::Int(n) = rhs.as_ref() else {
            return None;
        };
        return Some((Count(*op, usize::try_from(n.to_i64()?).ok()?), args));
    }
    let (name, args) = call(input)?;
    let kind = match name {
        "forall_rel" => All,
        "exists_rel" => Count(RelOp::Gt, 0),
        "exists_uniq_rel" => Count(RelOp::Eq, 1),
        "nexists_rel" => Count(RelOp::Eq, 0),
        _ => return None,
    };
    Some((kind, args))
}

pub(crate) fn parse(input: &Expr) -> Option<Query> {
    let (kind, args) = predicate(input)?;
    let [binder, Expr::Rel(op, l, r)] = args else {
        return None;
    };
    let ("set_in", [Expr::Symbol(x), set]) = call(binder)? else {
        return None;
    };
    let positive = match call(set)? {
        ("set_R", [z]) if *z == Expr::int(0) => false,
        ("interval_oo", [z, inf]) if *z == Expr::int(0) && inf.is_pos_infinity() => true,
        _ => return None,
    };
    if !total_polynomial(l) || !total_polynomial(r) {
        return None;
    }
    let residual = difference_expr(l, r);
    let mut vars = residual.free_symbols();
    vars.remove(x);
    if vars.len() != 1 {
        return None;
    }
    let var = vars.pop_first()?;
    let p = MultiPoly::from_expr(&residual).ok()??;
    if p.degree_in(x) > 2 || p.degree_in(&var) > 2 {
        return None;
    }
    let map = p.coeffs_in(x);
    let coeff =
        |i| P::from_expr(&map.get(&i).map_or(Expr::int(0), MultiPoly::to_expr), &var).ok()?;
    let (a, b, c) = (coeff(2)?, coeff(1)?, coeff(0)?);
    let only_identity_matters = match op {
        RelOp::Eq => !kind.distinguishes_finite_counts(),
        // A nonzero polynomial is nonzero on infinitely many points of either domain.
        RelOp::Neq => matches!(kind, Quantifier::Count(..)),
        _ => false,
    };
    let pieces = if only_identity_matters {
        let common = a.checked_gcd(&b).ok()?.checked_gcd(&c).ok()?;
        partition(P::zero(), P::zero(), common, positive)?
    } else {
        partition(a, b, c, positive)?
    };
    Some(Query {
        kind,
        positive,
        op: *op,
        var,
        pieces,
    })
}

// Degree, multiplicity and crossings of the excluded origin can change only at these cuts.
fn partition(a: P, b: P, c: P, positive: bool) -> Option<Vec<(Interval, P)>> {
    let mut points = BTreeSet::new();
    // At an isolated degree drop we evaluate all coefficients at the cut itself.
    if a.is_zero() {
        cuts(&b, &mut points)?;
    } else {
        let ac = a.checked_mul(&c).ok()?;
        let four_ac = ac.checked_scale(&Rat::from_i64(4)).ok()?;
        let d = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
        cuts(&a, &mut points)?;
        cuts(&d, &mut points)?;
    }
    if positive || (a.is_zero() && b.is_zero()) {
        cuts(&c, &mut points)?;
    }
    let at = |t: &Rat| {
        let coeffs = vec![
            c.eval_rat(t).ok()?,
            b.eval_rat(t).ok()?,
            a.eval_rat(t).ok()?,
        ];
        P::from_coeffs(coeffs).ok()
    };
    let mut out = vec![];
    let mut lower = Bound::neg_inf();
    let mut prev: Option<&Rat> = None;
    for r in &points {
        let mid = match prev {
            Some(l) => l.checked_add(r).ok()?.checked_div(&Rat::from_i64(2)).ok()?,
            None => r.checked_sub(&Rat::one()).ok()?,
        };
        let cut = Bound::open(rat_expr(r));
        out.push((Interval::new(lower, cut.clone()).ok()?, at(&mid)?));
        out.push((Interval::point(rat_expr(r)), at(r)?));
        lower = cut;
        prev = Some(r);
    }
    let last = prev.map_or(Some(Rat::zero()), |r| r.checked_add(&Rat::one()).ok())?;
    out.push((Interval::new(lower, Bound::pos_inf()).ok()?, at(&last)?));
    Some(out)
}

// Sturm counts distinct roots. A quadratic changes sign at a root iff both roots are simple.
fn holds(q: &Query, p: &P) -> Option<bool> {
    let n = sturm::real_root_count(p).ok()?;
    let roots = if q.positive {
        sturm::real_root_count_above(p, &Rat::zero()).ok()?
    } else {
        n
    };
    let crosses = roots > 0 && p.degree() == Some(n);
    let pos = crosses || p.leading_coeff().is_some_and(Rat::is_positive);
    let neg = crosses || p.leading_coeff().is_some_and(Rat::is_negative);
    let zero = p.is_zero() || roots > 0;
    let (on_pos, on_neg, on_zero) = match q.op {
        RelOp::Eq => (false, false, true),
        RelOp::Neq => (true, true, false),
        RelOp::Ge | RelOp::Gt => (true, false, q.op == RelOp::Ge),
        RelOp::Le | RelOp::Lt => (false, true, q.op == RelOp::Le),
    };
    let all = (!pos || on_pos) && (!neg || on_neg) && (!zero || on_zero);
    let infinite = (pos && on_pos) || (neg && on_neg) || (p.is_zero() && on_zero);
    let finite = (!infinite).then_some(if on_zero { roots } else { 0 });
    Some(q.kind.accepts(all, finite))
}

pub(crate) fn conclusion(e: &Expr, empty: bool) -> Step {
    let (rule, proof) = if empty {
        ("ineq_system_empty", Obligation::NoSolutionProof)
    } else {
        ("ineq_poly_sign_chart", Obligation::IntervalSignProof)
    };
    let rule = RuleId::new(rule);
    Step::conclusion(rule, e.clone(), e.clone(), proof, Proved, vec![])
}

fn prove(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let q = parse(ctx.original_problem)?;
    if ctx.active_domain != &Domain::real()
        || ctx.target_var != Some(&q.var)
        || ctx.target_vars != std::slice::from_ref(&q.var)
    {
        return None;
    }
    let mut expected: Vec<Interval> = Vec::new();
    let mut joining = false;
    for (i, p) in &q.pieces {
        let accepted = holds(&q, p)?;
        if accepted && joining {
            let prev = expected.last_mut()?;
            *prev = Interval::new(prev.lower().clone(), i.upper().clone()).ok()?;
        } else if accepted {
            expected.push(i.clone());
        }
        joining = accepted;
    }
    if *step != conclusion(ctx.original_problem, expected.is_empty()) {
        return None;
    }
    match ctx.answer? {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } if expected.is_empty() => Some(()),
        Answer::IntervalSet { var, intervals }
            if *var == q.var && !expected.is_empty() && *intervals == expected =>
        {
            Some(())
        }
        _ => None,
    }
}

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    prove(ctx, step)
        .is_none()
        .then_some(VerifyFailure::IntervalSignMismatch)
}
