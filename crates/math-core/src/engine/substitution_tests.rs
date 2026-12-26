//! Simultaneous substitutions apply to free arguments, never to inserted values.
use super::parametric_helpers::substitute_into;
use crate::ast::{Expr, LimitDir, SymbolId};
use std::collections::BTreeMap;

fn substitutions() -> BTreeMap<SymbolId, Expr> {
    BTreeMap::from([
        (SymbolId::new("a"), Expr::sym("b")),
        (SymbolId::new("b"), Expr::int(7)),
    ])
}

#[test]
fn the_body_is_scoped_but_limits_are_external() {
    let b = SymbolId::new("b");
    let replace = BTreeMap::from([
        (b.clone(), Expr::int(5)),
        (SymbolId::new("a"), Expr::int(3)),
    ]);
    let cases = |a: Expr, end: Expr| {
        let body = Expr::add(vec![Expr::sym("b"), a]);
        vec![
            Expr::sum(body.clone(), b.clone(), end.clone(), end.clone()),
            Expr::integral(
                body.clone(),
                Some(b.clone()),
                Some((end.clone(), end.clone())),
            ),
            Expr::eval_bar(body.clone(), Some(b.clone()), end.clone(), end.clone()),
            Expr::limit(body.clone(), Some(b.clone()), end.clone(), LimitDir::Both),
            Expr::det(Expr::matrix(vec![vec![end]])),
        ]
    };
    let original = cases(Expr::sym("a"), Expr::sym("b"));
    assert_eq!(
        substitute_into(&Expr::system(original), &replace),
        Expr::system(cases(Expr::int(3), Expr::int(5)))
    );
}

#[test]
fn sum_renames_only_to_avoid_capture() {
    let sum = Expr::sum(
        Expr::add(vec![Expr::sym("a"), Expr::sym("b")]),
        SymbolId::new("b"),
        Expr::int(1),
        Expr::sym("b"),
    );
    let got = substitute_into(&sum, &substitutions());
    let Expr::Sum {
        body, var, upper, ..
    } = got
    else {
        unreachable!()
    };
    assert_ne!(var, SymbolId::new("b"));
    assert_eq!(*body, Expr::add(vec![Expr::sym("b"), Expr::Symbol(var)]));
    assert_eq!(*upper, Expr::int(7));
}

#[test]
fn tuple_quantifier_binds_the_body_but_not_its_domain() {
    let call = |name: &str, args: Vec<Expr>| Expr::func_call(SymbolId::new(name), 0, args);
    for tag in [
        "forall_rel",
        "exists_rel",
        "exists_uniq_rel",
        "set_builder",
        "opt_min",
        "opt_max",
    ] {
        let input = |x: Expr, domain: Expr, value: Expr| {
            let pair = call("tuple_expr", vec![x.clone(), Expr::sym("z")]);
            let binder = call("set_in", vec![pair, domain]);
            call(tag, vec![binder, Expr::add(vec![x, value, Expr::sym("z")])])
        };
        let original = input(Expr::sym("b"), Expr::sym("b"), Expr::sym("a"));
        let got = substitute_into(&original, &substitutions());
        let Expr::FuncCall { args, .. } = &got else {
            unreachable!()
        };
        let Expr::Add(parts) = &args[1] else {
            unreachable!()
        };
        assert_ne!(parts[0], Expr::sym("b"));
        assert_eq!(got, input(parts[0].clone(), Expr::int(7), Expr::sym("b")));
    }
}

#[test]
fn derivative_is_evaluated_after_differentiation() {
    let v = SymbolId::new("b");
    let input = Expr::deriv(Expr::mul(vec![Expr::sym("a"), Expr::sym("b")]), Some(v), 1);
    let output = substitute_into(&input, &substitutions());
    let Expr::FuncCall { name, args, .. } = output else {
        unreachable!()
    };
    assert_eq!(name.as_str(), "eval_where");
    let Expr::Deriv {
        body,
        var: Some(fresh),
        ..
    } = &args[0]
    else {
        unreachable!()
    };
    assert_ne!(fresh.as_str(), "b");
    assert_eq!(
        **body,
        Expr::mul(vec![Expr::sym("b"), Expr::Symbol(fresh.clone())])
    );
    assert_eq!(
        args[1],
        Expr::rel(
            crate::ast::RelOp::Eq,
            Expr::Symbol(fresh.clone()),
            Expr::int(7)
        )
    );
}
