//! Standalone concrete Lean 4 export for checked rectangular affine systems.
//! User variable names are never interpolated; coordinates use closed `x0..x{n-1}`.

use super::form::{and, charge, number};
use super::{INTRO, LeanExport, LeanProposition};
use crate::{Budget, CheckedLinear, Error, Rational, Result, present};
use math_cert::linear::{Op, Program, Report, Term, Witness};
use std::collections::BTreeMap;

enum AffineVal {
    Scalar(Vec<Rational>),
    Row(Vec<Rational>, Rational),
    List(Vec<Rational>),
    Rows(Vec<(Vec<Rational>, Rational)>),
}

impl CheckedLinear {
    /// Generate a standalone Lean 4 theorem candidate for this checked linear
    /// system (either a complete affine characterization or an impossibility proof).
    /// No Lean process runs during export.
    pub fn export_lean(&self, b: &mut Budget) -> Result<LeanExport> {
        b.check()?;
        let cert = self.certificate();
        let n = cert.request.variables.len();
        if n == 0 {
            return Err(Error::Invariant("empty linear variable list"));
        }
        let rows = eval_rows(&cert.request.input, &cert.request.variables, b)?;
        let mut used = vec![false; n];
        let system = render_system(&rows, &mut used, b)?;
        let (body, is_empty) = match (&cert.report, &cert.witness) {
            (Report::Empty, Witness::Contradiction { .. }) => (format!("¬ {system}"), true),
            (Report::Affine { origin, directions }, Witness::PivotMinor { columns, .. }) => {
                let rhs = render_affine(n, origin, directions, columns, &mut used, b)?;
                (format!("({system} ↔ {rhs})"), false)
            }
            _ => return Err(Error::Invariant("unexpected linear certificate variant")),
        };
        let binders = (0..n)
            .map(|i| {
                if used[i] {
                    format!("x{i}")
                } else {
                    format!("_x{i}")
                }
            })
            .collect::<Vec<_>>()
            .join(" ");
        let statement = format!("∀ {binders} : R, {body}");
        let proof = if is_empty {
            format!("  intro {binders} h\n  grind\n")
        } else {
            format!("  intro {binders}\n  grind\n")
        };
        charge(statement.len(), b)?;
        let source =
            format!("{INTRO}    {statement} := by\n{proof}\n#print axioms rustmath_result\n");
        b.output(source.len())?;
        b.reserve(source.len())?;
        Ok(LeanExport {
            theorem: "rustmath_result",
            proposition: LeanProposition::LinearSystem,
            scope: "linearly_ordered_field",
            source,
        })
    }
}

fn render_linear_expr(
    coeffs: &[Rational],
    constant: &Rational,
    used: &mut [bool],
    b: &mut Budget,
) -> Result<String> {
    let mut terms = Vec::new();
    if !constant.is_zero() {
        terms.push(number(constant));
    }
    for (i, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        used[i] = true;
        if c.is_one() {
            terms.push(format!("x{i}"));
        } else {
            terms.push(format!("({} * x{i})", number(c)));
        }
    }
    let out = match terms.as_slice() {
        [] => "(0 : R)".into(),
        [only] => only.clone(),
        _ => terms
            .into_iter()
            .reduce(|acc, t| format!("({acc} + {t})"))
            .unwrap_or_else(|| "(0 : R)".into()),
    };
    charge(out.len(), b)?;
    Ok(out)
}

fn render_system(
    rows: &[(Vec<Rational>, Rational)],
    used: &mut [bool],
    b: &mut Budget,
) -> Result<String> {
    let mut prop = String::from("True");
    for (coeffs, rhs) in rows {
        let lhs = render_linear_expr(coeffs, &Rational::zero(), used, b)?;
        let eq = format!("({lhs} = {})", number(rhs));
        prop = and(&prop, &eq);
        charge(prop.len(), b)?;
    }
    Ok(prop)
}

fn render_affine(
    n: usize,
    origin: &[String],
    directions: &[Vec<String>],
    pivots: &[usize],
    used: &mut [bool],
    b: &mut Budget,
) -> Result<String> {
    let free = (0..n)
        .filter(|i| pivots.binary_search(i).is_err())
        .collect::<Vec<_>>();
    let mut prop = String::from("True");
    for &p in pivots {
        used[p] = true;
        let mut coeffs = vec![Rational::zero(); n];
        for (&f, dir) in free.iter().zip(directions) {
            coeffs[f] = present::coefficient(&dir[p], b)?;
        }
        let offset = present::coefficient(&origin[p], b)?;
        let expr = render_linear_expr(&coeffs, &offset, used, b)?;
        prop = and(&prop, &format!("(x{p} = {expr})"));
        charge(prop.len(), b)?;
    }
    Ok(prop)
}

fn eval_rows(
    program: &Program,
    variables: &[String],
    b: &mut Budget,
) -> Result<Vec<(Vec<Rational>, Rational)>> {
    let n = variables.len();
    let names = variables
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i + 1))
        .collect::<BTreeMap<_, _>>();
    let augmented = matches!(
        program.terms.last(),
        Some(Term::Apply { op: Op::Matrix, .. })
    );
    let mut seen: Vec<AffineVal> = Vec::with_capacity(program.terms.len());
    for term in &program.terms {
        b.work(1)?;
        let val = match term {
            Term::Number { decimal } => AffineVal::Scalar(vec![Rational::decimal(decimal, b)?]),
            Term::Variable { name } if !augmented => {
                let idx = *names
                    .get(name.as_str())
                    .ok_or(Error::Invariant("unknown linear variable in certificate"))?;
                let mut v = vec![Rational::zero(); idx + 1];
                v[idx] = Rational::one();
                AffineVal::Scalar(v)
            }
            Term::Apply { op, args } => {
                let parts = args
                    .iter()
                    .map(|&i| {
                        seen.get(i as usize)
                            .ok_or(Error::Invariant("invalid linear certificate index"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                eval_op(*op, &parts, n, b)?
            }
            _ => {
                return Err(Error::Unsupported(
                    "unsupported linear term for Lean export",
                ));
            }
        };
        seen.push(val);
    }
    match seen.pop() {
        Some(AffineVal::Row(a, rhs)) => Ok(vec![(a, rhs)]),
        Some(AffineVal::Rows(rows)) => Ok(rows),
        _ => Err(Error::Invariant("invalid linear certificate root")),
    }
}

fn eval_op(op: Op, args: &[&AffineVal], n: usize, b: &mut Budget) -> Result<AffineVal> {
    use AffineVal::{List, Row, Rows, Scalar};
    match (op, args) {
        (Op::Equal, [Scalar(x), Scalar(y)]) => {
            let mut v = combine_vec(x, y, true, b)?;
            v.resize(n + 1, Rational::zero());
            let rhs = v[0].neg();
            Ok(Row(v[1..].to_vec(), rhs))
        }
        (Op::List, _) if args.len() == n + 1 => {
            let mut row = Vec::with_capacity(n + 1);
            for arg in args {
                let Scalar(x) = arg else {
                    return Err(Error::Invariant("non-scalar matrix cell"));
                };
                row.push(x[0].clone());
            }
            Ok(List(row))
        }
        (Op::System | Op::Matrix, _) if !args.is_empty() => {
            let mut rows = Vec::with_capacity(args.len());
            for arg in args {
                match (op, arg) {
                    (Op::System, Row(a, rhs)) => rows.push((a.clone(), rhs.clone())),
                    (Op::Matrix, List(cells)) => {
                        let rhs = cells
                            .last()
                            .ok_or(Error::Invariant("empty matrix row"))?
                            .clone();
                        rows.push((cells[..n].to_vec(), rhs));
                    }
                    _ => return Err(Error::Invariant("invalid system row")),
                }
            }
            Ok(Rows(rows))
        }
        (Op::Require, [Scalar(x), ..]) => Ok(Scalar(x.clone())),
        (Op::Negate, [Scalar(x)]) => Ok(Scalar(scale_vec(x, &Rational::from(-1), false, b)?)),
        (Op::Add | Op::Subtract, [Scalar(x), Scalar(y)]) => {
            Ok(Scalar(combine_vec(x, y, op == Op::Subtract, b)?))
        }
        (Op::Multiply, [Scalar(x), Scalar(y)]) if x.len() == 1 => {
            Ok(Scalar(scale_vec(y, &x[0], false, b)?))
        }
        (Op::Multiply | Op::Divide, [Scalar(x), Scalar(y)]) if y.len() == 1 => {
            Ok(Scalar(scale_vec(x, &y[0], op == Op::Divide, b)?))
        }
        _ => Err(Error::Unsupported("unsupported linear op for Lean export")),
    }
}

fn scale_vec(x: &[Rational], k: &Rational, div: bool, b: &mut Budget) -> Result<Vec<Rational>> {
    let mut out = Vec::with_capacity(x.len());
    for a in x {
        out.push(if div { a.div(k, b)? } else { a.mul(k, b)? });
    }
    while out.len() > 1 && out.last().is_some_and(Rational::is_zero) {
        out.pop();
    }
    Ok(out)
}

fn combine_vec(x: &[Rational], y: &[Rational], sub: bool, b: &mut Budget) -> Result<Vec<Rational>> {
    let len = x.len().max(y.len());
    let zero = Rational::zero();
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let a = x.get(i).unwrap_or(&zero);
        let d = y.get(i).unwrap_or(&zero);
        out.push(if sub { a.sub(d, b)? } else { a.add(d, b)? });
    }
    while out.len() > 1 && out.last().is_some_and(Rational::is_zero) {
        out.pop();
    }
    Ok(out)
}
