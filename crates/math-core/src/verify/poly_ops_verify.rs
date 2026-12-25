//! Independent TCB verifier for `poly_deg`, `poly_rem`, and `set_eq`.
//!
//! Zero solver imports: independently recomputes polynomial degrees, checks
//! remainder division identity `(P - R) % Q == 0` with `deg(R) < deg(Q)`, and
//! certifies root-set equality via Sturm root counts and exact evaluation.

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, RelOp, Step, VerifyFailure};
use crate::poly::{MultiPoly, UniPoly};

use super::{exact_eval, sturm};

/// Verifies `poly_deg`, `poly_rem`, or `set_eq` steps.
pub(super) fn check(step: &Step) -> Result<Confidence, VerifyFailure> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = &step.before
    else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    match name.as_str() {
        "poly_deg" => check_poly_deg(args, &step.after),
        "poly_rem" => check_poly_rem(args, &step.after),
        "set_eq" => check_set_eq(args, &step.after),
        _ => Err(VerifyFailure::NumberTheoryMismatch),
    }
}

fn check_poly_deg(args: &[Expr], after: &Expr) -> Result<Confidence, VerifyFailure> {
    if args.is_empty() {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    let poly = MultiPoly::from_expr(&args[0])
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        .filter(|p| !p.is_zero())
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    if args.len() == 1 {
        let deg: usize = poly
            .terms()
            .keys()
            .map(|m| m.values().map(|&e| usize::try_from(e).unwrap_or(0)).sum())
            .max()
            .unwrap_or(0);
        let expected = Expr::int(i64::try_from(deg).unwrap_or(0));
        return (*after == expected)
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::NumberTheoryMismatch);
    }
    let mut expected_degs = Vec::with_capacity(args.len() - 1);
    for v in &args[1..] {
        let Expr::Symbol(sym) = v else {
            return Err(VerifyFailure::NumberTheoryMismatch);
        };
        let deg = poly
            .terms()
            .keys()
            .map(|m| usize::try_from(m.get(sym).copied().unwrap_or(0)).unwrap_or(0))
            .max()
            .unwrap_or(0);
        expected_degs.push(Expr::int(i64::try_from(deg).unwrap_or(0)));
    }
    let expected = if expected_degs.len() == 1 {
        expected_degs.remove(0)
    } else {
        Expr::Matrix(vec![expected_degs])
    };
    (*after == expected)
        .then_some(Confidence::Proved)
        .ok_or(VerifyFailure::NumberTheoryMismatch)
}

fn check_poly_rem(args: &[Expr], after: &Expr) -> Result<Confidence, VerifyFailure> {
    let [p_expr, q_expr] = args else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let mut syms = p_expr.free_symbols();
    syms.extend(q_expr.free_symbols());
    syms.extend(after.free_symbols());
    if syms.len() != 1 {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    let var = syms
        .into_iter()
        .next()
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let p = UniPoly::from_expr(p_expr, &var)
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let q = UniPoly::from_expr(q_expr, &var)
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        .filter(|poly| !poly.is_zero())
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let r = UniPoly::from_expr(after, &var)
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    if !r.is_zero() && r.degree() >= q.degree() {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    let diff = p
        .checked_sub(&r)
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    let (_, rem_check) = diff
        .checked_div_rem(&q)
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    if rem_check.is_zero() {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NumberTheoryMismatch)
    }
}

fn check_set_eq(args: &[Expr], after: &Expr) -> Result<Confidence, VerifyFailure> {
    if args.len() < 4 {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    let Expr::Symbol(var) = &args[0] else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let claimed = &args[3..];
    let Expr::Rel(op @ (RelOp::Eq | RelOp::Neq), lhs_set, rhs_set) = after else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let Expr::Matrix(lrows) = lhs_set.as_ref() else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let Expr::Matrix(rrows) = rhs_set.as_ref() else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let ([lvals], [rvals]) = (lrows.as_slice(), rrows.as_slice()) else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    if lvals != claimed {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    // Independently certify `rvals` is the exact complete real root set of `args[1] = args[2]`.
    let diff = Expr::add(vec![
        args[1].clone(),
        Expr::mul(vec![Expr::int(-1), args[2].clone()]),
    ]);
    let distinct_roots = verify_complete_root_list(&diff, var, rvals)?;
    let distinct_claimed = dedup_surds(claimed)?;
    let equal = distinct_claimed.len() == distinct_roots.len()
        && distinct_claimed
            .iter()
            .all(|c| distinct_roots.iter().any(|r| r == c));
    let expected_op = if equal { RelOp::Eq } else { RelOp::Neq };
    (*op == expected_op)
        .then_some(Confidence::Proved)
        .ok_or(VerifyFailure::NumberTheoryMismatch)
}

fn verify_complete_root_list(
    diff: &Expr,
    var: &crate::ast::SymbolId,
    rvals: &[Expr],
) -> Result<Vec<crate::canon::surd::QuadSurd>, VerifyFailure> {
    let poly = UniPoly::from_expr(diff, var)
        .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        .filter(|p| !p.is_zero())
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let sqfree = sturm::square_free_part(&poly).map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    let expected_count =
        sturm::real_root_count(&sqfree).map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    let mut distinct_roots = Vec::new();
    for r in rvals {
        let pt = exact_eval::constant_expr_value(r).ok_or(VerifyFailure::NumberTheoryMismatch)?;
        let val =
            exact_eval::eval_at_point(diff, var, &pt).ok_or(VerifyFailure::NumberTheoryMismatch)?;
        if !val.is_zero() || distinct_roots.iter().any(|prev| prev == &pt) {
            return Err(VerifyFailure::NumberTheoryMismatch);
        }
        distinct_roots.push(pt);
    }
    if distinct_roots.len() != expected_count {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    Ok(distinct_roots)
}

fn dedup_surds(items: &[Expr]) -> Result<Vec<crate::canon::surd::QuadSurd>, VerifyFailure> {
    let mut out = Vec::new();
    for c in items {
        let pt = exact_eval::constant_expr_value(c).ok_or(VerifyFailure::NumberTheoryMismatch)?;
        if !out.iter().any(|prev| prev == &pt) {
            out.push(pt);
        }
    }
    Ok(out)
}
