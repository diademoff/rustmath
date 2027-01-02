//! Extract bivariate rational numerators, denominators, and holes from `Expr`.
//! Memoizes visited DAG nodes so shared subterms stay linear in graph size.
#![forbid(unsafe_code)]

use super::BiPoly;
use crate::{Budget, Error, Poly, Q, Result};
use math_kernel::{Expr, Id, Namespace, Term, op};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone)]
struct BiRat {
    num: BiPoly,
    den: BiPoly,
    has_holes: bool,
}

impl BiRat {
    fn poly(p: BiPoly) -> Self {
        Self {
            num: p,
            den: BiPoly::one(),
            has_holes: false,
        }
    }
}

struct Collector<'a> {
    expr: &'a Expr,
    param: &'a str,
    var: &'a str,
    out: &'a mut Vec<BiPoly>,
    seen: BTreeSet<BiPoly>,
    visited_preds: HashSet<Id>,
    scalar_cache: HashMap<Id, BiRat>,
}

impl<'a> Collector<'a> {
    fn push_poly(&mut self, p: BiPoly) {
        if !p.is_zero() && self.seen.insert(p.clone()) {
            self.out.push(p);
        }
    }

    fn collect_predicate(&mut self, id: Id, b: &mut Budget) -> Result<()> {
        if !self.visited_preds.insert(id) {
            return Ok(());
        }
        b.work(1)?;
        let Some((name, args)) = self.expr.system_call(id) else {
            return Err(Error::Unsupported("expected a bivariate predicate"));
        };
        match name {
            op::EQ | op::NE | op::LT | op::LE | op::GT | op::GE => self.collect_relation(args, b),
            op::AND | op::OR | op::IMPLIES | op::IFF => {
                let [l_id, r_id] = args else {
                    return Err(Error::Unsupported("binary logical operator expected"));
                };
                self.collect_predicate(*l_id, b)?;
                self.collect_predicate(*r_id, b)
            }
            "System" => {
                if args.is_empty() {
                    return Err(Error::Unsupported("nonempty system expected"));
                }
                for &arg in args {
                    self.collect_predicate(arg, b)?;
                }
                Ok(())
            }
            op::NOT => {
                let [arg] = args else {
                    return Err(Error::Unsupported("unary negation expected"));
                };
                self.collect_predicate(*arg, b)
            }
            op::REQUIRE => self.collect_require_pred(args, b),
            op::IN => self.collect_element_reals(args, b),
            _ => Err(Error::Unsupported(
                "unsupported predicate in parametric CAD",
            )),
        }
    }

    fn collect_relation(&mut self, args: &[Id], b: &mut Budget) -> Result<()> {
        let [l_id, r_id] = args else {
            return Err(Error::Unsupported("binary relation expected"));
        };
        let l = self.eval_scalar(*l_id, b)?;
        let r = self.eval_scalar(*r_id, b)?;
        self.push_poly(l.den.clone());
        self.push_poly(r.den.clone());
        let lhs = l.num.mul(&r.den, b)?;
        let rhs = r.num.mul(&l.den, b)?;
        self.push_poly(lhs.sub(&rhs, b)?);
        Ok(())
    }

    fn collect_require_pred(&mut self, args: &[Id], b: &mut Budget) -> Result<()> {
        let Some((first, deps)) = args.split_first() else {
            return Err(Error::Unsupported("require expects value and dependencies"));
        };
        if deps.is_empty() {
            return Err(Error::Unsupported(
                "require expects at least one dependency",
            ));
        }
        self.collect_predicate(*first, b)?;
        for &dep in deps {
            let d = self.eval_scalar(dep, b)?;
            self.push_poly(d.den);
        }
        Ok(())
    }

    fn collect_element_reals(&mut self, args: &[Id], b: &mut Budget) -> Result<()> {
        let [val_id, set_id] = args else {
            return Err(Error::Unsupported("membership predicate expected"));
        };
        if !matches!(
            self.expr.term(*set_id)?,
            Term::Symbol(Namespace::System, s) if s.as_ref() == op::REALS
        ) {
            return Err(Error::Unsupported("only real membership is supported"));
        }
        let val = self.eval_scalar(*val_id, b)?;
        self.push_poly(val.den);
        Ok(())
    }

    fn eval_scalar(&mut self, id: Id, b: &mut Budget) -> Result<BiRat> {
        if let Some(cached) = self.scalar_cache.get(&id) {
            return Ok(cached.clone());
        }
        b.work(1)?;
        let val = match self.expr.term(id)? {
            Term::Number(text) => {
                let q = Q::decimal(text, b)?;
                BiRat::poly(BiPoly::constant_a(Poly::constant(q)))
            }
            Term::Symbol(Namespace::User, name) => {
                if name.as_ref() == self.param {
                    BiRat::poly(BiPoly::constant_a(Poly::variable()))
                } else if name.as_ref() == self.var {
                    BiRat::poly(BiPoly::from_coeffs(vec![Poly::zero(), Poly::one()]))
                } else {
                    return Err(Error::Unsupported(
                        "expression contains symbol outside (parameter, variable)",
                    ));
                }
            }
            Term::Apply { .. } => self.eval_apply(id, b)?,
            Term::Symbol(Namespace::System, _) => {
                return Err(Error::Unsupported("unsupported symbol"));
            }
        };
        self.scalar_cache.insert(id, val.clone());
        Ok(val)
    }

    fn eval_apply(&mut self, id: Id, b: &mut Budget) -> Result<BiRat> {
        let Some((name, args)) = self.expr.system_call(id) else {
            return Err(Error::Unsupported("unsupported function call"));
        };
        match name {
            op::NEG => {
                let [a] = args else {
                    return Err(Error::Unsupported("unary negate expected"));
                };
                let mut v = self.eval_scalar(*a, b)?;
                v.num = v.num.neg(b)?;
                Ok(v)
            }
            op::ADD | op::SUB | op::MUL | op::DIV => self.eval_binary(name, args, b),
            op::REQUIRE => self.eval_require_scalar(args, b),
            op::POW => self.eval_pow(args, b),
            _ => Err(Error::Unsupported(
                "parametric CAD supports rational expressions only",
            )),
        }
    }

    fn eval_binary(&mut self, name: &str, args: &[Id], b: &mut Budget) -> Result<BiRat> {
        let [a, c] = args else {
            return Err(Error::Unsupported("binary arithmetic operator expected"));
        };
        let l = self.eval_scalar(*a, b)?;
        let r = self.eval_scalar(*c, b)?;
        let has_holes = l.has_holes || r.has_holes;
        match name {
            op::ADD | op::SUB => {
                let la = l.num.mul(&r.den, b)?;
                let ra = r.num.mul(&l.den, b)?;
                let num = if name == op::SUB {
                    la.sub(&ra, b)?
                } else {
                    la.add(&ra, b)?
                };
                Ok(BiRat {
                    num,
                    den: l.den.mul(&r.den, b)?,
                    has_holes,
                })
            }
            op::MUL => Ok(BiRat {
                num: l.num.mul(&r.num, b)?,
                den: l.den.mul(&r.den, b)?,
                has_holes,
            }),
            op::DIV => {
                self.push_poly(r.num.clone());
                self.push_poly(r.den.clone());
                Ok(BiRat {
                    num: l.num.mul(&r.den, b)?,
                    den: l.den.mul(&r.num, b)?,
                    has_holes: true,
                })
            }
            _ => Err(Error::Unsupported("unsupported binary operator")),
        }
    }

    fn eval_require_scalar(&mut self, args: &[Id], b: &mut Budget) -> Result<BiRat> {
        let Some((first, deps)) = args.split_first() else {
            return Err(Error::Unsupported("require expects value and dependencies"));
        };
        if deps.is_empty() {
            return Err(Error::Unsupported(
                "require expects at least one dependency",
            ));
        }
        let mut val = self.eval_scalar(*first, b)?;
        for &dep in deps {
            let d = self.eval_scalar(dep, b)?;
            self.push_poly(d.den);
            val.has_holes = true;
        }
        Ok(val)
    }

    fn eval_pow(&mut self, args: &[Id], b: &mut Budget) -> Result<BiRat> {
        let [base_id, exp_id] = args else {
            return Err(Error::Unsupported("binary power expected"));
        };
        let exp_val = self.eval_scalar(*exp_id, b)?;
        let exp_q = scalar_constant(&exp_val, b)?.ok_or(Error::Unsupported(
            "parametric CAD requires constant integer exponents",
        ))?;
        let Some(exp_i64) = exact_i64(&exp_q) else {
            return Err(Error::Unsupported(
                "parametric CAD requires integer exponents",
            ));
        };
        if exp_i64.unsigned_abs() > 32 {
            return Err(Error::Unsupported("exponent exceeds parametric CAD limit"));
        }
        let base = self.eval_scalar(*base_id, b)?;
        if exp_i64 == 0 {
            self.push_poly(base.num);
            self.push_poly(base.den);
            return Ok(BiRat {
                num: BiPoly::one(),
                den: BiPoly::one(),
                has_holes: true,
            });
        }
        let mag = exp_i64.unsigned_abs();
        if exp_i64 > 0 {
            Ok(BiRat {
                num: base.num.pow(mag, b)?,
                den: base.den.pow(mag, b)?,
                has_holes: base.has_holes,
            })
        } else {
            self.push_poly(base.num.clone());
            self.push_poly(base.den.clone());
            Ok(BiRat {
                num: base.den.pow(mag, b)?,
                den: base.num.pow(mag, b)?,
                has_holes: true,
            })
        }
    }
}

/// Collects every bivariate polynomial (in `Q[parameter][variable]`) whose signs
/// and zero sets govern `expr` (all relation numerators, denominators, and holes).
pub fn collect_bivariate_polys(
    expr: &Expr,
    parameter: &str,
    variable: &str,
    out: &mut Vec<BiPoly>,
    b: &mut Budget,
) -> Result<()> {
    let seen = out.iter().cloned().collect();
    let mut collector = Collector {
        expr,
        param: parameter,
        var: variable,
        out,
        seen,
        visited_preds: HashSet::new(),
        scalar_cache: HashMap::new(),
    };
    collector.collect_predicate(expr.root(), b)
}

fn scalar_constant(val: &BiRat, b: &mut Budget) -> Result<Option<Q>> {
    if val.has_holes || val.num.coeffs().len() > 1 || val.den.coeffs().len() > 1 {
        return Ok(None);
    }
    let n = val.num.coeff_x(0);
    let d = val.den.coeff_x(0);
    if !n.is_constant() || !d.is_constant() || d.is_zero() {
        return Ok(None);
    }
    Ok(Some(n.coefficient(0).div(&d.coefficient(0), b)?))
}

fn exact_i64(q: &Q) -> Option<i64> {
    let text = q.to_string();
    if text.contains('/') {
        return None;
    }
    text.parse::<i64>().ok()
}
