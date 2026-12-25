//! Independent elimination bound using exact rational numerators and Sturm counts.
use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, RelOp, SubProof, SubProofRole, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};
use crate::verify::{rational_eval, sturm};

use super::residual;

pub(super) struct Bound {
    pub(super) equation: UniPoly,
    pub(super) pivot: MultiPoly,
    numer: UniPoly,
    denom: UniPoly,
}

impl Bound {
    pub(super) fn check_proof(&self, proof: &SubProof, x: &SymbolId) -> Option<()> {
        let const_no_sol = self.equation.degree() == Some(0) && proof.target_vars.is_empty();
        if proof.role != SubProofRole::ReducedEquation
            || proof.problem != Expr::rel(RelOp::Eq, self.equation.to_expr(x), Expr::int(0))
            || (!const_no_sol && proof.target_vars.as_slice() != std::slice::from_ref(x))
            || proof.domain.base_set != BaseSet::Real
            || !proof.domain.constraints.is_empty()
            || proof.confidence != Confidence::Proved
            || proof.steps.len() > 32
        {
            return None;
        }
        check_roots(&proof.answer, &self.equation)
    }

    pub(super) fn count(&self, positive: bool) -> Option<usize> {
        if positive {
            sturm::real_root_count_above(&self.equation, &Rat::zero()).ok()
        } else {
            sturm::real_root_count(&self.equation).ok()
        }
    }
}

pub(super) fn check_roots(answer: &Answer, polynomial: &UniPoly) -> Option<()> {
    let count = sturm::real_root_count(polynomial).ok()?;
    match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } if count == 0 => Some(()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if count == roots.len() => {
            let mut seen = Vec::new();
            for root in roots {
                let value = crate::verify::exact_eval::constant_expr_value(&root.expr)?;
                if seen.contains(&value) || !polynomial.eval_surd(&value).ok()?.is_zero() {
                    return None;
                }
                seen.push(value);
            }
            Some(())
        }
        _ => None,
    }
}

impl Bound {
    pub(super) fn sign_candidates(&self) -> Option<Vec<[QuadSurd; 2]>> {
        if self.equation.degree() == Some(0) {
            return Some(Vec::new());
        }
        let roots = crate::verify::interval_scan::roots_of(&self.equation)?;
        if roots.len() != self.count(false)? {
            return None;
        }
        roots
            .into_iter()
            .map(|x| {
                let y = self
                    .numer
                    .eval_surd(&x)
                    .ok()?
                    .checked_div(&self.denom.eval_surd(&x).ok()?)
                    .ok()?;
                Some([x, y])
            })
            .collect()
    }
}

fn cleared(expr: &Expr) -> Option<MultiPoly> {
    let (numer, denom) = rational_eval::fraction(expr)?;
    if denom.is_empty() || numer.len() > 16 {
        return None;
    }
    let mut terms = std::collections::BTreeMap::new();
    for (m, v) in numer {
        if !v.b().is_zero() {
            return None;
        }
        let mut monomial = std::collections::BTreeMap::new();
        for (var, power) in m {
            if !(1..=4).contains(&power) {
                return None;
            }
            monomial.insert(var, u32::try_from(power).ok()?);
        }
        terms.insert(monomial, v.a().clone());
    }
    MultiPoly::from_terms(terms).ok()
}

fn isolate<'a>(rows: &'a [MultiPoly; 2], y: &SymbolId) -> Option<(MultiPoly, &'a MultiPoly)> {
    let [a, b] = rows;
    if a.degree_in(y) == 1 {
        return Some((a.clone(), b));
    }
    if b.degree_in(y) == 1 {
        return Some((b.clone(), a));
    }
    let degree = a.degree_in(y);
    let p = a.coeffs_in(y).remove(&degree)?;
    let q = b.coeffs_in(y).remove(&degree)?;
    let factor = p.exact_div(&q).ok()??;
    let pivot = a
        .checked_sub(&b.checked_scale(factor.as_constant()?).ok()?)
        .ok()?;
    (pivot.degree_in(y) == 1).then_some((pivot, b))
}

pub(super) fn derive(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    nonzero: bool,
    excluded_polys: &[MultiPoly],
) -> Option<Bound> {
    let [p, q] = rows else { return None };
    let [x, y] = vars;
    let pair = [cleared(&residual(p))?, cleared(&residual(q))?];
    let (pivot, target) = isolate(&pair, y)?;
    let coeff = |p: &MultiPoly| UniPoly::from_expr(&p.to_expr(), x).ok().flatten();
    let mut linear = pivot.coeffs_in(y);
    let denom = coeff(&linear.remove(&1)?)?;
    let numer = coeff(&linear.remove(&0).unwrap_or_else(MultiPoly::zero))?
        .checked_neg()
        .ok()?;
    // Coprimality rules out any fiber where the pivot loses both coefficients.
    if denom.checked_gcd(&numer).ok()?.degree() != Some(0) {
        return None;
    }
    let mut equation = eval_fiber(target, y, &numer, &denom, coeff)?;
    if equation.is_zero() {
        return None;
    }
    if nonzero || denom.coeff(0).is_zero() {
        let variable = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
        while equation.coeff(0).is_zero() {
            equation = equation.checked_div_rem(&variable).ok()?.0;
        }
    }
    for guard in excluded_polys {
        if let Some(g_x) = eval_fiber(guard, y, &numer, &denom, coeff) {
            if g_x.is_zero() {
                equation = UniPoly::one();
                break;
            }
            while let Ok(common) = equation.checked_gcd(&g_x)
                && common.degree().is_some_and(|deg| deg >= 1)
            {
                equation = equation.checked_div_rem(&common).ok()?.0;
            }
        }
    }
    if equation.degree()? > 8 {
        return None;
    }
    Some(Bound {
        equation: equation.monic().ok()?,
        pivot,
        numer,
        denom,
    })
}

fn eval_fiber(
    poly: &MultiPoly,
    y: &SymbolId,
    numer: &UniPoly,
    denom: &UniPoly,
    coeff: impl Fn(&MultiPoly) -> Option<UniPoly>,
) -> Option<UniPoly> {
    let terms = poly.coeffs_in(y);
    let mut result = UniPoly::zero();
    let mut scale = UniPoly::one();
    // Horner evaluation of the numerator at y = numer(x)/denom(x).
    for i in (0..=poly.degree_in(y)).rev() {
        result = result.checked_mul(numer).ok()?;
        if let Some(term) = terms.get(&i) {
            result = result
                .checked_add(&coeff(term)?.checked_mul(&scale).ok()?)
                .ok()?;
        }
        scale = scale.checked_mul(denom).ok()?;
    }
    Some(result)
}
