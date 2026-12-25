//! Project a bivariate system along an equation linear in the second coordinate.
use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, Opts, RelOp, SubProof,
    SubProofRole, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::engine::{alg_eq, multivar_rat, transcendental_eq::const_surd};
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

pub(super) struct Projection {
    pub(super) equation: Expr,
    pub(super) pivot: Expr,
    pub(super) proof: SubProof,
    pub(super) points: Vec<[QuadSurd; 2]>,
}

pub(super) fn eliminate(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    positive: bool,
    guards: &mut Vec<Constraint>,
) -> Option<Projection> {
    let [x, y] = vars;
    let [a, b] = rows else { return None };
    let read = |row: &Expr, guards: &mut Vec<Constraint>| {
        let (l, r) = alg_eq::equation_parts(row)?;
        let diff = alg_eq::difference(l, r);
        guards.extend(multivar_rat::collect_denom_guards(&diff));
        let (poly, den) = multivar_rat::extract_fraction(&diff).ok()??;
        (!den.is_zero()
            && poly.terms().len() <= 16
            && poly.degree_in(y) <= 4
            && poly.degree_in(x) <= 4)
            .then_some(poly)
    };
    let pair = [read(a, guards)?, read(b, guards)?];
    let (pivot, target) = linear_member(&pair, y)?;
    let coefficients = pivot.coeffs_in(y);
    let factor = coefficients.get(&1)?;
    let rhs = coefficients
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_neg()
        .ok()?;
    let divisor = univariate(factor, x)?;
    let numer = univariate(&rhs, x)?;
    if divisor.checked_gcd(&numer).ok()?.degree() != Some(0) {
        return None;
    }
    let skip_zero = positive
        || divisor.coeff(0).is_zero()
        || guards.contains(&Constraint::non_zero(Expr::Symbol(x.clone())));
    let poly = projected(target, y, x, &rhs, factor, skip_zero, guards)?;
    let equation = Expr::rel(RelOp::Eq, poly.to_expr(x), Expr::int(0));
    let proof = solve_projection(&equation, x)?;
    let points = recover(&proof, &numer, &divisor)?;
    let pivot = Expr::rel(
        RelOp::Eq,
        factor
            .checked_mul(&MultiPoly::var(y.clone()))
            .ok()?
            .to_expr(),
        rhs.to_expr(),
    );
    Some(Projection {
        equation,
        pivot,
        proof,
        points,
    })
}

fn linear_member<'a>(rows: &'a [MultiPoly; 2], y: &SymbolId) -> Option<(MultiPoly, &'a MultiPoly)> {
    for (i, p) in rows.iter().enumerate() {
        if p.degree_in(y) == 1 {
            return Some((p.clone(), &rows[1 - i]));
        }
    }
    // Cancel proportional highest-degree terms, including nonconstant common factors.
    let [a, b] = rows;
    let degree = a.degree_in(y);
    if degree < 2 || degree != b.degree_in(y) {
        return None;
    }
    let leading = |p: &MultiPoly| {
        p.coeffs_in(y)
            .get(&degree)?
            .terms()
            .values()
            .next()
            .cloned()
    };
    let ratio = leading(a)?.checked_div(&leading(b)?).ok()?;
    let pivot = a.checked_sub(&b.checked_scale(&ratio).ok()?).ok()?;
    (pivot.degree_in(y) == 1).then_some((pivot, b))
}

fn univariate(p: &MultiPoly, x: &SymbolId) -> Option<UniPoly> {
    UniPoly::from_expr(&p.to_expr(), x).ok()?
}

fn projected(
    target: &MultiPoly,
    y: &SymbolId,
    x: &SymbolId,
    n: &MultiPoly,
    d: &MultiPoly,
    skip_zero: bool,
    guards: &[Constraint],
) -> Option<UniPoly> {
    let mut poly = homogenize(target, y, x, n, d)?;
    if skip_zero {
        let first = poly.coeffs().iter().position(|v| !v.is_zero())?;
        poly = UniPoly::from_coeffs(poly.coeffs()[first..].to_vec()).ok()?;
    }
    for guard in guards {
        let Constraint::NonZero(expr) = guard else {
            continue;
        };
        if let Ok(Some(g_poly)) = MultiPoly::from_expr(expr)
            && let Some(g_x) = homogenize(&g_poly, y, x, n, d)
        {
            if g_x.is_zero() {
                return Some(UniPoly::one());
            }
            while let Ok(common) = poly.checked_gcd(&g_x)
                && common.degree().is_some_and(|deg| deg >= 1)
            {
                poly = poly.checked_div_rem(&common).ok()?.0;
            }
        }
    }
    let result = poly.monic().ok()?;
    (result.degree()? <= 8).then_some(result)
}

fn homogenize(
    target: &MultiPoly,
    y: &SymbolId,
    x: &SymbolId,
    n: &MultiPoly,
    d: &MultiPoly,
) -> Option<UniPoly> {
    // Homogenizing avoids expanding a nested rational substitution.
    let mut total = MultiPoly::zero();
    let deg_y = target.degree_in(y);
    for (i, coefficient) in target.coeffs_in(y) {
        let term = coefficient
            .checked_mul(&n.checked_pow(i).ok()?)
            .ok()?
            .checked_mul(&d.checked_pow(deg_y - i).ok()?)
            .ok()?;
        total = total.checked_add(&term).ok()?;
    }
    univariate(&total, x)
}

fn solve_projection(equation: &Expr, x: &SymbolId) -> Option<SubProof> {
    let opts = if equation.free_symbols().contains(x) {
        Opts::new().with_target_var(x.clone())
    } else {
        Opts::new()
    };
    let solution = crate::solve(equation, &opts).ok()?;
    if solution.confidence != Confidence::Proved || solution.steps.len() > 32 {
        return None;
    }
    Some(SubProof {
        role: SubProofRole::ReducedEquation,
        problem: solution.problem,
        method: solution.method,
        target_vars: solution.target_vars,
        domain: solution.domain,
        steps: solution.steps,
        answer: solution.answer,
        confidence: solution.confidence,
    })
}

fn recover(proof: &SubProof, n: &UniPoly, d: &UniPoly) -> Option<Vec<[QuadSurd; 2]>> {
    match &proof.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots
            .iter()
            .map(|root| {
                let x = const_surd(&root.expr)?;
                let y = n
                    .eval_surd(&x)
                    .ok()?
                    .checked_div(&d.eval_surd(&x).ok()?)
                    .ok()?;
                Some([x, y])
            })
            .collect(),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(vec![]),
        _ => None,
    }
}
