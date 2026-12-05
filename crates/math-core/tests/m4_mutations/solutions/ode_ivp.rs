use super::super::{add, dx, eq, int, maybe_solve, mul, neg, pow, system};
use super::{extent, ic, why};
use math_core::ast::{Answer, Completeness, Expr, FuncKind, Opts, Solution};

fn first_linear_equations() -> Vec<Expr> {
    let x = extent();
    let y = why();
    let ex = || pow(Expr::constant(math_core::ast::MathConst::E), x.clone());
    let e2x = || {
        pow(
            Expr::constant(math_core::ast::MathConst::E),
            mul(vec![int(2), x.clone()]),
        )
    };
    let sine = || Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cosine = || Expr::func(FuncKind::Cos, vec![x.clone()]);
    vec![
        eq(dx(1), y.clone()),
        eq(dx(1), mul(vec![x.clone(), y.clone()])),
        eq(dx(1), mul(vec![int(2), x.clone()])),
        eq(dx(1), mul(vec![int(3), y.clone()])),
        eq(add(vec![dx(1), mul(vec![int(2), y.clone()])]), ex()),
        eq(add(vec![dx(1), y.clone()]), x.clone()),
        eq(add(vec![dx(1), y.clone()]), sine()),
        eq(add(vec![dx(1), y.clone()]), cosine()),
        eq(add(vec![dx(1), mul(vec![int(3), y.clone()])]), int(2)),
        eq(add(vec![dx(1), mul(vec![int(2), y.clone()])]), e2x()),
        eq(
            add(vec![dx(1), mul(vec![int(4), y.clone()])]),
            pow(x.clone(), int(2)),
        ),
        eq(
            add(vec![dx(1), mul(vec![int(2), x.clone(), y.clone()])]),
            x.clone(),
        ),
    ]
}

fn first_nonlinear_equations() -> Vec<Expr> {
    let x = extent();
    let y = why();
    let ex = || pow(Expr::constant(math_core::ast::MathConst::E), x.clone());
    vec![
        eq(dx(1), pow(y.clone(), int(2))),
        eq(dx(1), mul(vec![x.clone(), pow(y.clone(), int(2))])),
        eq(
            add(vec![dx(1), y.clone()]),
            mul(vec![x.clone(), pow(y.clone(), int(2))]),
        ),
        eq(
            add(vec![dx(1), mul(vec![int(2), y.clone()])]),
            mul(vec![ex(), pow(y.clone(), int(2))]),
        ),
        eq(
            dx(1),
            add(vec![
                mul(vec![y.clone(), pow(x.clone(), int(-1))]),
                mul(vec![x.clone(), pow(y.clone(), int(-1))]),
            ]),
        ),
        eq(
            dx(1),
            mul(vec![pow(y.clone(), int(2)), pow(x.clone(), int(-2))]),
        ),
        eq(
            add(vec![
                mul(vec![int(2), x.clone(), y.clone()]),
                mul(vec![pow(x.clone(), int(2)), dx(1)]),
            ]),
            int(0),
        ),
        eq(add(vec![y.clone(), mul(vec![x.clone(), dx(1)])]), int(0)),
        eq(
            add(vec![
                mul(vec![int(2), x.clone()]),
                mul(vec![int(2), y.clone(), dx(1)]),
            ]),
            int(0),
        ),
    ]
}

fn second_order_equations() -> Vec<Expr> {
    let x = extent();
    let y = why();
    let ex = || pow(Expr::constant(math_core::ast::MathConst::E), x.clone());
    let sine = || Expr::func(FuncKind::Sin, vec![x.clone()]);
    let cosine = || Expr::func(FuncKind::Cos, vec![x.clone()]);
    vec![
        eq(add(vec![dx(2), neg(y.clone())]), int(0)),
        eq(
            add(vec![
                dx(2),
                mul(vec![int(-3), dx(1)]),
                mul(vec![int(2), y.clone()]),
            ]),
            int(0),
        ),
        eq(add(vec![dx(2), dx(1)]), int(0)),
        eq(dx(2), int(0)),
        eq(
            add(vec![dx(2), mul(vec![int(2), dx(1)]), y.clone()]),
            int(0),
        ),
        eq(add(vec![dx(2), y.clone()]), int(0)),
        eq(
            add(vec![
                dx(2),
                mul(vec![int(2), dx(1)]),
                mul(vec![int(5), y.clone()]),
            ]),
            int(0),
        ),
        eq(add(vec![dx(2), mul(vec![int(4), y.clone()])]), int(0)),
        eq(add(vec![dx(2), mul(vec![int(-4), y.clone()])]), int(0)),
        eq(dx(2), x.clone()),
        eq(add(vec![dx(2), y.clone()]), x.clone()),
        eq(add(vec![dx(2), neg(y.clone())]), ex()),
        eq(add(vec![dx(2), y.clone()]), sine()),
        eq(add(vec![dx(2), mul(vec![int(4), y.clone()])]), cosine()),
    ]
}

pub fn ode_bases() -> Vec<Solution> {
    let mut equations = first_linear_equations();
    equations.extend(first_nonlinear_equations());
    equations.extend(second_order_equations());
    let mut out = Vec::new();
    for problem in equations {
        if let Some(solution) = maybe_solve(problem, &Opts::new()) {
            out.push(solution);
        }
    }
    super::need(out, "ODEs")
}

pub fn ode_nonlinear_bases() -> Vec<Solution> {
    let x = extent();
    let y = why();
    let ex = || pow(Expr::constant(math_core::ast::MathConst::E), x.clone());
    let equations = vec![
        eq(dx(1), pow(y.clone(), int(2))),
        eq(dx(1), mul(vec![x.clone(), pow(y.clone(), int(2))])),
        eq(dx(1), pow(y.clone(), int(3))),
        eq(
            add(vec![dx(1), y.clone()]),
            mul(vec![x.clone(), pow(y.clone(), int(2))]),
        ),
        eq(
            add(vec![dx(1), mul(vec![int(2), y.clone()])]),
            mul(vec![ex(), pow(y.clone(), int(2))]),
        ),
        eq(
            dx(1),
            add(vec![
                mul(vec![y.clone(), pow(x.clone(), int(-1))]),
                mul(vec![x.clone(), pow(y.clone(), int(-1))]),
            ]),
        ),
        eq(
            dx(1),
            mul(vec![pow(y.clone(), int(2)), pow(x.clone(), int(-2))]),
        ),
        eq(
            add(vec![
                mul(vec![int(2), x.clone()]),
                mul(vec![int(2), y.clone(), dx(1)]),
            ]),
            int(0),
        ),
    ];
    let mut out = Vec::new();
    for problem in equations {
        if let Some(solution) = maybe_solve(problem, &Opts::new())
            && matches!(&solution.answer, Answer::Ode(ode) if ode.completeness == Completeness::SoundOnly)
        {
            out.push(solution);
        }
    }
    super::need(out, "nonlinear ODEs")
}

pub fn ivp_bases() -> Vec<Solution> {
    let x = extent();
    let y = why();
    let equation_list = vec![
        eq(
            add(vec![dx(1), mul(vec![int(2), y.clone()])]),
            pow(Expr::constant(math_core::ast::MathConst::E), x.clone()),
        ),
        eq(add(vec![dx(1), y.clone()]), x.clone()),
        eq(add(vec![dx(1), mul(vec![int(3), y.clone()])]), int(2)),
        eq(dx(1), y.clone()),
        eq(dx(1), pow(y.clone(), int(2))),
        eq(
            add(vec![dx(1), mul(vec![int(2), x.clone(), y.clone()])]),
            x.clone(),
        ),
        eq(add(vec![dx(2), neg(y.clone())]), int(0)),
        eq(add(vec![dx(2), y.clone()]), int(0)),
        eq(
            add(vec![dx(2), mul(vec![int(2), dx(1)]), y.clone()]),
            int(0),
        ),
        eq(add(vec![dx(2), y.clone()]), x.clone()),
    ];
    let mut out = Vec::new();
    for (index, equation) in equation_list.into_iter().enumerate() {
        let mut conditions = vec![equation];
        conditions.push(ic(0, 0, int(1)));
        if index >= 6 {
            conditions.push(ic(1, 0, int(0)));
        }
        if let Some(solution) = maybe_solve(system(conditions), &Opts::new()) {
            out.push(solution);
        }
    }
    super::need(out, "IVPs")
}
