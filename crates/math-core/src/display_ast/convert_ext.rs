//! Function, calculus, matrix and structured-node display conversion.

use super::convert::{boxed, expr_to_display_with_opts};
use super::{
    AtomKind, BinomKindDto, DelimKind, DisplayNode, DisplayNodeKind, DisplayOpts, LimitDirDto,
    MatrixDelim, RelOpDto, UnaryOp,
};
use crate::ast::{Expr, FuncKind, LimitDir, RelOp, SymbolId};

pub(super) fn func_kind(kind: FuncKind, list: &[Expr], opts: DisplayOpts) -> DisplayNodeKind {
    match kind {
        FuncKind::Sqrt => DisplayNodeKind::Root {
            degree: None,
            radicand: arg_at(list, 0, opts),
        },
        FuncKind::Root => DisplayNodeKind::Root {
            degree: Some(arg_at(list, 0, opts)),
            radicand: arg_at(list, 1, opts),
        },
        FuncKind::Abs => DisplayNodeKind::Delimited {
            kind: DelimKind::Abs,
            inner: arg_at(list, 0, opts),
        },
        FuncKind::Factorial => DisplayNodeKind::Unary {
            op: UnaryOp::Factorial,
            arg: factorial_arg(list, opts),
        },
        FuncKind::Conj => DisplayNodeKind::Unary {
            op: UnaryOp::Overline,
            arg: arg_at(list, 0, opts),
        },
        FuncKind::Percent => DisplayNodeKind::Unary {
            op: UnaryOp::Percent,
            arg: arg_at(list, 0, opts),
        },
        FuncKind::Choose | FuncKind::Perm => DisplayNodeKind::Binom {
            kind: if kind == FuncKind::Choose {
                BinomKindDto::Choose
            } else {
                BinomKindDto::Perm
            },
            n: arg_at(list, 0, opts),
            r: arg_at(list, 1, opts),
        },
        FuncKind::Mixed => DisplayNodeKind::Mixed {
            whole: arg_at(list, 0, opts),
            num: arg_at(list, 1, opts),
            den: arg_at(list, 2, opts),
        },
        FuncKind::Log => DisplayNodeKind::Func {
            name: "log".to_owned(),
            order: 0,
            base: Some(arg_at(list, 1, opts)),
            exp: None,
            args: vec![*arg_at(list, 0, opts)],
        },
        FuncKind::Re => named_func("real", list, opts),
        FuncKind::Im => named_func("imag", list, opts),
        FuncKind::Dot | FuncKind::Cross => vector_product(kind, list, opts)
            .unwrap_or_else(|| named_func(&func_name(kind), list, opts)),
        _ => named_func(&func_name(kind), list, opts),
    }
}

// The display clients use × for two 3×1 columns and · for row vectors.
fn vector_product(kind: FuncKind, list: &[Expr], opts: DisplayOpts) -> Option<DisplayNodeKind> {
    let [Expr::Matrix(a), Expr::Matrix(b)] = list else {
        return None;
    };
    let size = |rows: &[Vec<Expr>]| match rows {
        [row] => Some(row.len()),
        _ if rows.iter().all(|r| r.len() == 1) => Some(rows.len()),
        _ => None,
    };
    let n = size(a)?;
    if n == 0 || size(b)? != n || (kind == FuncKind::Cross && n != 3) {
        return None;
    }
    let factors = [a, b].map(|matrix| {
        let cells = matrix
            .iter()
            .flatten()
            .map(|e| expr_to_display_with_opts(e, opts));
        let rows = if kind == FuncKind::Cross {
            cells.map(|cell| vec![cell]).collect()
        } else {
            vec![cells.collect()]
        };
        DisplayNode::new(DisplayNodeKind::Matrix {
            delim: MatrixDelim::Bracket,
            augmented_col: None,
            rows,
        })
    });
    Some(DisplayNodeKind::Mul {
        factors: factors.into(),
    })
}

pub(super) fn func_name(kind: FuncKind) -> String {
    match kind {
        FuncKind::Si => "Si".to_owned(),
        FuncKind::Ci => "Ci".to_owned(),
        FuncKind::Ei => "Ei".to_owned(),
        FuncKind::Li => "li".to_owned(),
        FuncKind::Erf => "erf".to_owned(),
        FuncKind::FresnelS => "S".to_owned(),
        FuncKind::FresnelC => "C".to_owned(),
        other => format!("{other:?}").to_ascii_lowercase(),
    }
}

fn factorial_arg(list: &[Expr], opts: DisplayOpts) -> Box<DisplayNode> {
    let Some(arg) = list.first() else {
        return Box::new(DisplayNode::atom(AtomKind::Symbol, "?"));
    };
    let node = expr_to_display_with_opts(arg, opts);
    let parens = matches!(
        arg,
        Expr::Add(_)
            | Expr::Mul(_)
            | Expr::Rat(_)
            | Expr::Pow(_, _)
            | Expr::Det(_)
            | Expr::FuncCall { .. }
    ) || matches!(arg, Expr::Func(kind, _) if *kind != FuncKind::Abs)
        || matches!(arg, Expr::Int(value) if value.is_negative());
    if parens {
        Box::new(DisplayNode::new(DisplayNodeKind::Delimited {
            kind: DelimKind::Paren,
            inner: Box::new(node),
        }))
    } else {
        Box::new(node)
    }
}

fn named_func(name: &str, list: &[Expr], opts: DisplayOpts) -> DisplayNodeKind {
    DisplayNodeKind::Func {
        name: name.to_owned(),
        order: 0,
        base: None,
        exp: None,
        args: list
            .iter()
            .map(|arg| expr_to_display_with_opts(arg, opts))
            .collect(),
    }
}

fn rel_op(op: RelOp) -> RelOpDto {
    match op {
        RelOp::Eq => RelOpDto::Eq,
        RelOp::Neq => RelOpDto::Neq,
        RelOp::Lt => RelOpDto::Lt,
        RelOp::Le => RelOpDto::Le,
        RelOp::Gt => RelOpDto::Gt,
        RelOp::Ge => RelOpDto::Ge,
    }
}

pub(super) fn structured_kind(expr: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    match expr {
        Expr::Rel(op, left, right) => DisplayNodeKind::Rel {
            op: rel_op(*op),
            left: boxed(left, opts),
            right: boxed(right, opts),
        },
        Expr::System(items) => DisplayNodeKind::Stack {
            delim: opts.stack_delim,
            rows: items
                .iter()
                .map(|item| expr_to_display_with_opts(item, opts))
                .collect(),
        },
        Expr::Matrix(rows) => matrix_kind(rows, MatrixDelim::Bracket, opts.augmented_col, opts),
        Expr::Det(inner) => {
            if let Expr::Matrix(rows) = inner.as_ref() {
                matrix_kind(rows, MatrixDelim::Bar, None, opts)
            } else {
                named_func("det", std::slice::from_ref(inner), opts)
            }
        }
        Expr::FuncCall { name, order, args } => func_call_kind(name.as_str(), *order, args, opts),
        Expr::Opaque(node) => opaque_kind(node, opts),
        _ => DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: expr.to_string(),
        },
    }
}

fn func_call_kind(name: &str, order: u8, args: &[Expr], opts: DisplayOpts) -> DisplayNodeKind {
    if order == 0 && name == "eval_at" && args.len() >= 3 && !args.len().is_multiple_of(2) {
        let mut out = Vec::with_capacity(1 + (args.len() - 1) / 2);
        out.push(args[0].clone());
        for [var, val] in args[1..].as_chunks::<2>().0 {
            out.push(Expr::rel(crate::ast::RelOp::Eq, var.clone(), val.clone()));
        }
        return named_func("eval", &out, opts);
    }
    if order == 0 && matches!(name, "compare" | "compare_real") && args.len() == 2 {
        return named_func("compare", args, opts);
    }
    if order == 0 && name == "union_ineq" && args.len() >= 2 {
        return DisplayNodeKind::Stack {
            delim: crate::display_ast::StackDelim::Bracket,
            rows: args
                .iter()
                .map(|item| expr_to_display_with_opts(item, opts))
                .collect(),
        };
    }
    DisplayNodeKind::Func {
        name: name.to_owned(),
        order,
        base: None,
        exp: None,
        args: args
            .iter()
            .map(|arg| expr_to_display_with_opts(arg, opts))
            .collect(),
    }
}

fn opaque_kind(node: &crate::ast::CoreNode, opts: DisplayOpts) -> DisplayNodeKind {
    // ± is presentation-only. Do not recursively reinterpret opaque operands.
    if node.kind == crate::ast::CoreNodeType::AddSubtract
        && let [left, right] = node.children.as_slice()
        && let (Ok(left), Ok(right)) = (crate::to_expr(left), crate::to_expr(right))
        && !left.contains_opaque()
        && !right.contains_opaque()
    {
        return DisplayNodeKind::PlusMinus {
            left: boxed(&left, opts),
            right: boxed(&right, opts),
        };
    }
    DisplayNodeKind::Atom {
        kind: AtomKind::Symbol,
        text: node.to_string(),
    }
}

fn matrix_kind(
    rows: &[Vec<Expr>],
    delim: MatrixDelim,
    augmented_col: Option<u8>,
    opts: DisplayOpts,
) -> DisplayNodeKind {
    let cell_opts = DisplayOpts {
        augmented_col: None,
        ..opts
    };
    DisplayNodeKind::Matrix {
        delim,
        augmented_col,
        rows: rows
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| expr_to_display_with_opts(cell, cell_opts))
                    .collect()
            })
            .collect(),
    }
}

pub(super) fn calculus_kind(expr: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    match expr {
        Expr::Deriv { body, var, order } => {
            let var_name = var.as_ref().map(|symbol| symbol.as_str().to_owned());
            if var.is_none() && matches!(body.as_ref(), Expr::Symbol(_) | Expr::FuncCall { .. }) {
                return DisplayNodeKind::Prime {
                    order: *order,
                    base: boxed(body, opts),
                };
            }
            DisplayNodeKind::Deriv {
                order: *order,
                var: var_name,
                body: boxed(body, opts),
            }
        }
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => DisplayNodeKind::Limit {
            var: var.as_ref().map(|symbol| symbol.as_str().to_owned()),
            point: boxed(point, opts),
            dir: match dir {
                LimitDir::Both => LimitDirDto::Both,
                LimitDir::Left => LimitDirDto::Left,
                LimitDir::Right => LimitDirDto::Right,
            },
            body: boxed(body, opts),
        },
        Expr::Integral { body, var, bounds } => integral_kind(body, var, bounds, opts),
        _ => DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: expr.to_string(),
        },
    }
}

fn integral_kind(
    body: &Expr,
    var: &Option<SymbolId>,
    bounds: &Option<(Box<Expr>, Box<Expr>)>,
    opts: DisplayOpts,
) -> DisplayNodeKind {
    let (lower, upper) = match bounds {
        Some((lower, upper)) => (Some(boxed(lower, opts)), Some(boxed(upper, opts))),
        None => (None, None),
    };
    DisplayNodeKind::Integral {
        lower,
        upper,
        body: boxed(body, opts),
        var: var.as_ref().map(|symbol| symbol.as_str().to_owned()),
    }
}

pub(super) fn tail_kind(expr: &Expr, opts: DisplayOpts) -> DisplayNodeKind {
    match expr {
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => DisplayNodeKind::EvalBar {
            body: boxed(body, opts),
            var: var.as_ref().map(|symbol| symbol.as_str().to_owned()),
            lower: boxed(lower, opts),
            upper: boxed(upper, opts),
        },
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => DisplayNodeKind::Sigma {
            var: var.as_str().to_owned(),
            lower: boxed(lower, opts),
            upper: boxed(upper, opts),
            body: boxed(body, opts),
        },
        _ => structured_kind(expr, opts),
    }
}

fn arg_at(args: &[Expr], index: usize, opts: DisplayOpts) -> Box<DisplayNode> {
    match args.get(index) {
        Some(arg) => boxed(arg, opts),
        None => Box::new(DisplayNode::atom(AtomKind::Symbol, "?")),
    }
}
