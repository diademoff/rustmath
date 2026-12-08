//! Presentation conversion golden tests for all 19 `Expr` variants.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::display_ast::{
    DelimKind, DisplayNode, DisplayNodeKind, DisplayOpts, LimitDirDto, StackDelim, expr_to_display,
    expr_to_display_with_opts,
};
use math_core::{Expr, FuncKind, LimitDir, MathConst, RelOp, SymbolId};

fn join(items: &[DisplayNode]) -> String {
    items.iter().map(sig).collect::<Vec<_>>().join(",")
}

fn opt_sig(node: &Option<Box<DisplayNode>>) -> String {
    node.as_deref().map(sig).unwrap_or_default()
}

fn func_sig(
    name: &str,
    order: u8,
    base: &Option<Box<DisplayNode>>,
    exp: &Option<Box<DisplayNode>>,
    args: &[DisplayNode],
) -> String {
    let b = opt_sig(base);
    let e = opt_sig(exp);
    let b = if b.is_empty() {
        String::new()
    } else {
        format!("_{b}")
    };
    let o = if order == 0 {
        String::new()
    } else {
        format!("#{order}")
    };
    let e = if e.is_empty() {
        String::new()
    } else {
        format!("^{e}")
    };
    format!("{name}{b}{o}{e}({})", join(args))
}

fn calc_sig(node: &DisplayNode) -> Option<String> {
    Some(match &node.node {
        DisplayNodeKind::Deriv { order, var, body } => format!("d{order}:{var:?}({})", sig(body)),
        DisplayNodeKind::Prime { order, base } => {
            format!("{}{}", sig(base), "'".repeat(usize::from(*order)))
        }
        DisplayNodeKind::Limit {
            var,
            point,
            dir,
            body,
        } => {
            let dir = match dir {
                LimitDirDto::Both => "both",
                LimitDirDto::Left => "left",
                LimitDirDto::Right => "right",
            };
            format!("lim_{var:?}->{}:{dir}({})", sig(point), sig(body))
        }
        DisplayNodeKind::Integral {
            lower,
            upper,
            body,
            var,
        } => format!(
            "int_{}^{}({})d{var:?}",
            opt_sig(lower),
            opt_sig(upper),
            sig(body)
        ),
        DisplayNodeKind::EvalBar {
            body,
            var,
            lower,
            upper,
        } => format!("[{}]_{}^{}:{var:?}", sig(body), sig(lower), sig(upper)),
        DisplayNodeKind::Sigma {
            var,
            lower,
            upper,
            body,
        } => format!("sum_{var}={}^{}({})", sig(lower), sig(upper), sig(body)),
        _ => return None,
    })
}

fn agg_sig(node: &DisplayNode) -> Option<String> {
    Some(match &node.node {
        DisplayNodeKind::Matrix {
            delim,
            augmented_col,
            rows,
        } => format!(
            "mat{delim:?}:{augmented_col:?}[{}]",
            rows.iter()
                .map(|row| join(row))
                .collect::<Vec<_>>()
                .join(";")
        ),
        DisplayNodeKind::Stack { delim, rows } => format!("stack{delim:?}[{}]", join(rows)),
        DisplayNodeKind::IntervalSet { items } => format!("intervals[{}]", items.len()),
        DisplayNodeKind::Binom { kind, n, r } => format!("{kind:?}({},{})", sig(n), sig(r)),
        DisplayNodeKind::Rel { op, left, right } => {
            format!("{op:?}({},{})", sig(left), sig(right))
        }
        _ => return None,
    })
}

fn sig(node: &DisplayNode) -> String {
    match &node.node {
        DisplayNodeKind::Atom { text, .. } => text.clone(),
        DisplayNodeKind::Sub { base, index } => format!("{}_{}", sig(base), sig(index)),
        DisplayNodeKind::Unary { op, arg } => format!("{op:?}({})", sig(arg)),
        DisplayNodeKind::PlusMinus { left, right } => format!("{}+-{}", sig(left), sig(right)),
        DisplayNodeKind::Add { terms } => join(terms).replace(',', "+"),
        DisplayNodeKind::Mul { factors } => join(factors).replace(',', "*"),
        DisplayNodeKind::Frac { num, den } => format!("{}/{}", sig(num), sig(den)),
        DisplayNodeKind::Pow { base, exp } => format!("{}^{}", sig(base), sig(exp)),
        DisplayNodeKind::Root { degree, radicand } => match degree.as_deref() {
            Some(d) => format!("root[{}]({})", sig(d), sig(radicand)),
            None => format!("sqrt({})", sig(radicand)),
        },
        DisplayNodeKind::Delimited { kind, inner } => match kind {
            DelimKind::Paren => format!("({})", sig(inner)),
            DelimKind::Abs => format!("|{}|", sig(inner)),
        },
        DisplayNodeKind::Func {
            name,
            order,
            base,
            exp,
            args,
        } => func_sig(name, *order, base, exp, args),
        _ => calc_sig(node).or_else(|| agg_sig(node)).unwrap_or_default(),
    }
}

fn text(expr: &Expr) -> String {
    sig(&expr_to_display(expr))
}

#[test]
fn scalar_variants_cover_numbers_constants_and_symbols() {
    assert_eq!(text(&Expr::int(7)), "7");
    assert_eq!(text(&Expr::int(-7)), "Neg(7)");
    assert_eq!(text(&Expr::rat(-3, 4)), "Neg(3/4)");
    assert_eq!(text(&Expr::constant(MathConst::Pi)), "pi");
    assert_eq!(text(&Expr::constant(MathConst::E)), "e");
    assert_eq!(text(&Expr::constant(MathConst::I)), "i");
    assert_eq!(text(&Expr::constant(MathConst::Infinity)), "inf");
    assert_eq!(text(&Expr::sym("x_1")), "x_1");
    assert_eq!(text(&Expr::sym("C_1")), "C_1");
    assert_eq!(text(&Expr::sym("a_0")), "a_0");
    assert_eq!(text(&Expr::sym("Delta_x")), "Delta_x");
    for raw in ["x__1", "x_", "_x"] {
        assert!(matches!(
            expr_to_display(&Expr::sym(raw)).node,
            DisplayNodeKind::Atom { .. }
        ));
    }
}

#[test]
fn power_and_product_variants_cover_reciprocals_trig_and_wrapping() {
    assert_eq!(text(&Expr::pow(Expr::sym("x"), Expr::int(-1))), "1/x");
    assert_eq!(text(&Expr::pow(Expr::sym("x"), Expr::int(-2))), "1/x^2");
    assert_eq!(
        text(&Expr::pow(
            Expr::func(FuncKind::Sin, vec![Expr::sym("x")]),
            Expr::int(2)
        )),
        "sin^2(x)"
    );
    assert_eq!(
        text(&Expr::pow(
            Expr::func(FuncKind::Asin, vec![Expr::sym("x")]),
            Expr::int(2)
        )),
        "(asin(x))^2"
    );
    assert_eq!(
        text(&Expr::mul(vec![
            Expr::sym("x"),
            Expr::pow(Expr::sym("y"), Expr::int(-1)),
        ])),
        "x/y"
    );
    assert_eq!(
        text(&Expr::mul(vec![
            Expr::int(2),
            Expr::pow(
                Expr::add(vec![Expr::int(-1), Expr::sym("x")]),
                Expr::int(-1),
            ),
        ])),
        "2/x+Neg(1)"
    );
    assert_eq!(
        text(&Expr::mul(vec![
            Expr::int(2),
            Expr::add(vec![Expr::sym("x"), Expr::int(1)]),
        ])),
        "2*(x+1)"
    );
}

#[test]
fn function_variants_map_to_dedicated_nodes() {
    assert_eq!(
        text(&Expr::func(FuncKind::Sqrt, vec![Expr::sym("x")])),
        "sqrt(x)"
    );
    assert_eq!(
        text(&Expr::func(
            FuncKind::Root,
            vec![Expr::int(3), Expr::sym("x")]
        )),
        "root[3](x)"
    );
    assert_eq!(
        text(&Expr::func(FuncKind::Abs, vec![Expr::sym("x")])),
        "|x|"
    );
    assert_eq!(
        text(&Expr::func(
            FuncKind::Factorial,
            vec![Expr::add(vec![Expr::sym("x"), Expr::int(1)])]
        )),
        "Factorial((x+1))"
    );
    assert_eq!(
        text(&Expr::func(FuncKind::Conj, vec![Expr::sym("z")])),
        "Overline(z)"
    );
    assert_eq!(
        text(&Expr::func(
            FuncKind::Choose,
            vec![Expr::sym("n"), Expr::int(2)]
        )),
        "Choose(n,2)"
    );
    assert_eq!(
        text(&Expr::func(
            FuncKind::Perm,
            vec![Expr::sym("n"), Expr::int(2)]
        )),
        "Perm(n,2)"
    );
    assert_eq!(text(&Expr::log(Expr::sym("x"), Expr::int(2))), "log_2(x)");
    assert_eq!(
        text(&Expr::func(FuncKind::Re, vec![Expr::sym("z")])),
        "real(z)"
    );
    assert_eq!(
        text(&Expr::func(FuncKind::Im, vec![Expr::sym("z")])),
        "imag(z)"
    );
    assert_eq!(
        text(&Expr::func(FuncKind::Ln, vec![Expr::sym("x")])),
        "ln(x)"
    );
}

#[test]
fn relation_and_system_variants_convert() {
    let rel = Expr::rel(RelOp::Le, Expr::sym("x"), Expr::int(2));
    assert_eq!(text(&rel), "Le(x,2)");
    let sys = Expr::system(vec![rel.clone(), rel]);
    assert_eq!(text(&sys), "stackBrace[Le(x,2),Le(x,2)]");
    let opts = DisplayOpts {
        augmented_col: None,
        stack_delim: StackDelim::Bracket,
        mixed_answers: false,
    };
    assert_eq!(
        sig(&expr_to_display_with_opts(&sys, opts)),
        "stackBracket[Le(x,2),Le(x,2)]"
    );
}

#[test]
fn calculus_variants_convert() {
    assert_eq!(
        text(&Expr::Deriv {
            body: Box::new(Expr::sym("y")),
            var: None,
            order: 1
        }),
        "y'"
    );
    assert_eq!(
        text(&Expr::Deriv {
            body: Box::new(Expr::sym("y")),
            var: Some(SymbolId::new("x")),
            order: 2
        }),
        "d2:Some(\"x\")(y)"
    );
    assert_eq!(
        text(&Expr::Limit {
            body: Box::new(Expr::sym("x")),
            var: Some(SymbolId::new("x")),
            point: Box::new(Expr::int(0)),
            dir: LimitDir::Right
        }),
        "lim_Some(\"x\")->0:right(x)"
    );
    assert_eq!(
        text(&Expr::Integral {
            body: Box::new(Expr::sym("x")),
            var: Some(SymbolId::new("x")),
            bounds: Some((Box::new(Expr::int(0)), Box::new(Expr::int(1))))
        }),
        "int_0^1(x)dSome(\"x\")"
    );
    assert_eq!(
        text(&Expr::EvalBar {
            body: Box::new(Expr::sym("x")),
            var: None,
            lower: Box::new(Expr::int(0)),
            upper: Box::new(Expr::int(1))
        }),
        "[x]_0^1:None"
    );
    assert_eq!(
        text(&Expr::sum(
            Expr::sym("k"),
            SymbolId::new("k"),
            Expr::int(1),
            Expr::int(3)
        )),
        "sum_k=1^3(k)"
    );
}
