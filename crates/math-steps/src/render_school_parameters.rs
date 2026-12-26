//! Show sign and cardinality tests for quantified polynomials.
use math_core::num::Rat;
use math_core::poly::{MultiPoly, UniPoly};
use math_core::{Expr, LimitDir, RelOp, Step, SymbolId};

fn test(value: Expr, op: RelOp) -> Vec<Expr> {
    vec![Expr::rel(op, value, Expr::int(0))]
}

fn square(value: Expr) -> Expr {
    Expr::pow(value, Expr::int(2))
}

fn negate(op: RelOp) -> Option<RelOp> {
    use RelOp::{Eq, Ge, Gt, Le, Lt, Neq};
    Some(match op {
        Eq => Neq,
        Neq => Eq,
        Lt => Ge,
        Le => Gt,
        Gt => Le,
        Ge => Lt,
        _ => return None,
    })
}

// Both supported domains are infinite. A predicate independent of the bound
// variable selects either the empty set or the entire domain.
fn constant(step: &Step, key: &str, value: Expr, op: RelOp) -> Option<Vec<Vec<Expr>>> {
    use RelOp::{Eq, Ge, Gt, Le, Lt, Neq};
    let (comparison, count) = match (key, &step.before) {
        ("quantifier_unique", _) => (Eq, Expr::int(1)),
        ("quantifier_cardinality", Expr::Rel(cmp, _, n)) => (*cmp, n.as_ref().clone()),
        ("quantifier_none", _) => return Some(vec![test(value, negate(op)?)]),
        ("quantifier_forall" | "quantifier_exists", _) => return Some(vec![test(value, op)]),
        _ => return None,
    };
    let empty = if count == Expr::int(0) {
        matches!(comparison, Eq | Le | Ge)
    } else {
        matches!(comparison, Neq | Lt | Le)
    };
    let full = matches!(comparison, Neq | Gt | Ge);
    let opposite = negate(comparison)?;
    let check = |n, holds| {
        let cmp = if holds { comparison } else { opposite };
        vec![Expr::rel(cmp, n, count.clone())]
    };
    let mut rows = vec![check(Expr::int(0), empty), check(Expr::infinity(), full)];
    if full != empty {
        rows.push(test(value, if full { op } else { negate(op)? }));
    }
    Some(rows)
}

fn unbounded(p: &MultiPoly, x: &SymbolId, negative: bool) -> Vec<Expr> {
    let limit = Expr::limit(
        p.to_expr(),
        Some(x.clone()),
        Expr::infinity(),
        LimitDir::Both,
    );
    vec![
        limit,
        if negative {
            Expr::neg_infinity()
        } else {
            Expr::infinity()
        },
    ]
}

pub(super) fn rows(step: &Step) -> Option<Vec<Vec<Expr>>> {
    let (key, x, ray, relation) = crate::render_parameters::predicate(step)?;
    let Expr::Rel(op, left, right) = relation else {
        return None;
    };
    let p = MultiPoly::from_expr(left).ok()??;
    let p = p.checked_sub(&MultiPoly::from_expr(right).ok()??).ok()?;
    match p.degree_in(x) {
        0 => return constant(step, key, p.to_expr(), *op),
        2 => {}
        _ => return None,
    }
    let coefficients = p.coeffs_in(x);
    let zero = MultiPoly::zero();
    let a = coefficients.get(&2)?;
    let b = coefficients.get(&1).unwrap_or(&zero);
    let c = coefficients.get(&0).unwrap_or(&zero);
    let product = Expr::mul(vec![Expr::int(-4), a.to_expr(), c.to_expr()]);
    let formula = Expr::add(vec![square(b.to_expr()), product]);
    let d = MultiPoly::from_expr(&formula).ok()??.to_expr();
    let mut line = vec![formula, d.clone()];
    if !relation.free_symbols().contains(&SymbolId::new("D")) {
        line.insert(0, Expr::sym("D"));
    }
    let mut rows = vec![line];
    if key == "quantifier_forall" && matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le) {
        let above = matches!(op, RelOp::Gt | RelOp::Ge);
        if a.as_constant().is_some_and(|k| k.is_positive() != above) {
            rows.push(unbounded(&p, x, above));
        } else if !ray && a.as_constant().is_some()
            || b.as_constant().is_some_and(|k| k.is_negative() == above)
        {
            // On the open ray, the linear term must put the vertex strictly inside.
            if a.as_constant().is_none() {
                rows.push(test(a.to_expr(), if above { RelOp::Gt } else { RelOp::Lt }));
            }
            let strict = matches!(op, RelOp::Gt | RelOp::Lt);
            rows.push(test(d, if strict { RelOp::Lt } else { RelOp::Le }));
        }
    } else if !ray && *op == RelOp::Eq {
        root_count(&mut rows, key, step, a, d);
    }
    Some(rows)
}

fn root_count(rows: &mut Vec<Vec<Expr>>, key: &str, step: &Step, a: &MultiPoly, d: Expr) {
    let single = key == "quantifier_unique"
        || matches!(&step.before, Expr::Rel(RelOp::Eq, _, count) if **count == Expr::int(1));
    if a.as_constant().is_some() {
        let comparison = match key {
            "quantifier_exists" => RelOp::Ge,
            "quantifier_none" => RelOp::Lt,
            _ if single => RelOp::Eq,
            _ => return,
        };
        rows.push(test(d, comparison));
    } else if single && let Some(positive) = positive_quadratic(&d) {
        // D > 0 gives two simple roots unless the leading coefficient vanishes.
        rows.push(vec![d.clone(), positive]);
        rows.push(test(d, RelOp::Gt));
        rows.push(test(a.to_expr(), RelOp::Eq));
    }
}

fn positive_quadratic(expr: &Expr) -> Option<Expr> {
    let mut vars = expr.free_symbols();
    let var = vars.pop_first()?;
    let p = UniPoly::from_expr(expr, &var).ok()??;
    if !vars.is_empty() || p.degree() != Some(2) || !p.coeff(2).is_positive() {
        return None;
    }
    let a = p.coeff(2);
    let h = p
        .coeff(1)
        .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let k = p
        .coeff(0)
        .checked_sub(&a.checked_mul(&h.checked_pow(2).ok()?).ok()?)
        .ok()?;
    if !k.is_positive() {
        return None;
    }
    let number = |n| MultiPoly::constant(n).to_expr();
    let shifted = Expr::add(vec![Expr::Symbol(var), number(h)]);
    Some(Expr::add(vec![
        Expr::mul(vec![number(a), square(shifted)]),
        number(k),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use math_core::{Confidence, Obligation, RuleId, parse_protocol, to_expr};

    fn derive(input: &str) -> Option<Vec<Vec<Expr>>> {
        let expr = to_expr(&parse_protocol(input).ok()?).ok()?;
        rows(&Step::conclusion(
            RuleId::new("ineq_poly_sign_chart"),
            expr.clone(),
            expr,
            Obligation::IntervalSignProof,
            Confidence::Proved,
            vec![],
        ))
    }

    #[test]
    fn constant_conditions_compare_only_zero_and_infinity() -> Result<(), &'static str> {
        let query = "{function({card_set},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{a>0})})CMP}";
        let count = |op| derive(&query.replace("CMP", op));
        for comparison in ["=0", "<1", "<=2"] {
            let rows = count(comparison).ok_or("missing empty-set comparison")?;
            assert_eq!(rows.last(), Some(&test(Expr::sym("a"), RelOp::Le)));
        }
        for comparison in ["!=0", ">1", ">=2"] {
            let rows = count(comparison).ok_or("missing full-domain comparison")?;
            assert_eq!(rows.last(), Some(&test(Expr::sym("a"), RelOp::Gt)));
        }
        for comparison in ["=1", "!=2", ">=0", "<0"] {
            assert_eq!(count(comparison).map(|rows| rows.len()), Some(2));
        }
        Ok(())
    }

    #[test]
    fn strictly_positive_discriminant_leaves_the_degree_drop_as_the_only_candidate()
    -> Result<(), &'static str> {
        let rows = derive(
            "{function({card_set},{function({set_builder},{function({set_in},{u},{function({set_R},{0})})},{(1+r)*u^2+3*r*u-1=0})})=1}",
        ).ok_or("missing discriminant")?;
        let [_, completion, positive, linear] = rows.as_slice() else {
            return Err("missing square completion or degree drop");
        };
        assert_eq!(
            MultiPoly::from_expr(&completion[0]),
            MultiPoly::from_expr(&completion[1])
        );
        assert_eq!(*positive, test(completion[0].clone(), RelOp::Gt));
        let lead = Expr::add(vec![Expr::int(1), Expr::sym("r")]);
        assert_eq!(*linear, test(lead, RelOp::Eq));
        assert!(positive_quadratic(&square(Expr::sym("r"))).is_none());
        Ok(())
    }

    #[test]
    fn an_excluded_vertex_does_not_require_a_negative_discriminant() {
        let input = "{function({forall_rel},{function({set_in},{x},{function({interval_oo},{0},{\\infty})})},{m*x^2-4*x+3*m+1>0})}";
        assert_eq!(
            derive(&input.replace("-4*x", "+4*x")).map(|r| r.len()),
            Some(1)
        );
        let interior = derive(input);
        assert_eq!(interior.as_ref().map(Vec::len), Some(3));
        assert_eq!(
            interior.and_then(|rows| rows.get(1).cloned()),
            Some(test(Expr::sym("m"), RelOp::Gt))
        );
    }
}
