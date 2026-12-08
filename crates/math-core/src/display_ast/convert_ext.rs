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
        _ => named_func(&func_name(kind), list, opts),
    }
}

pub(super) fn func_name(kind: FuncKind) -> String {
    format!("{kind:?}").to_ascii_lowercase()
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
        Expr::FuncCall { name, order, args } => DisplayNodeKind::Func {
            name: name.as_str().to_owned(),
            order: *order,
            base: None,
            exp: None,
            args: args
                .iter()
                .map(|arg| expr_to_display_with_opts(arg, opts))
                .collect(),
        },
        Expr::Opaque(node) => DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: node.to_string(),
        },
        _ => DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: expr.to_string(),
        },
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
