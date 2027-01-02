use super::{QuadraticMove, QuadraticTransition};
use rustmath::{
    Budget, Error, Expr, Goal, Id, Quadratic, QuadraticEquation, Query, Rational, Result, Session,
    op,
};

pub(super) struct Path<'a> {
    eq: &'a QuadraticEquation,
    session: &'a Session,
    current: String,
    steps: Vec<QuadraticTransition>,
}

impl<'a> Path<'a> {
    pub(super) fn derive(
        eq: &'a QuadraticEquation,
        session: &'a Session,
        b: &mut Budget,
    ) -> Result<Vec<QuadraticTransition>> {
        let mut path = Self {
            eq,
            session,
            current: eq.source.clone(),
            steps: vec![],
        };
        let delta = eq.left.difference(&eq.right, b)?;
        if !delta.is_quadratic() {
            path.derive_cancelled(b)?;
            return Ok(path.steps);
        }
        let two_a = Rational::from(2).mul(&delta.a, b)?;
        let shift = delta.b.div(&two_a, b)?;
        let rhs = shift.mul(&shift, b)?.sub(&delta.c.div(&delta.a, b)?, b)?;
        let completed = eq.completed_square(&shift, &rhs, b)?;
        if path.current != completed {
            path.reach_completed_square(&shift, &completed, b)?;
        }
        path.finish_from_square(&shift, &rhs, b)?;
        Ok(path.steps)
    }

    fn reach_completed_square(
        &mut self,
        shift: &Rational,
        completed: &str,
        b: &mut Budget,
    ) -> Result<()> {
        let (mut l, mut r) = (self.eq.left.clone(), self.eq.right.clone());
        let flip = l.a.is_zero() && !r.a.is_zero();
        let complex = needs_quadratic_collection(self.session, &self.eq.source, b)?;
        if flip || complex {
            self.push_poly(QuadraticMove::Simplify, &l, &r, b)?;
        }
        if flip {
            std::mem::swap(&mut l, &mut r);
            self.push_poly(QuadraticMove::Exchange, &l, &r, b)?;
        }
        if !r.a.is_zero() || !r.b.is_zero() {
            let transfer = Quadratic {
                a: r.a.clone(),
                b: r.b.clone(),
                c: Rational::zero(),
            };
            l = l.difference(&transfer, b)?;
            r.a = Rational::zero();
            r.b = Rational::zero();
            self.subtract_poly(transfer, &l, &r, b)?;
        }
        let scaled_square = Rational::from(4).mul(&l.a, b)?.mul(&l.c, b)? == l.b.mul(&l.b, b)?;
        if scaled_square {
            self.normalize_leading(&mut l, &mut r, b)?;
        } else {
            if !l.c.is_zero() {
                let transfer = Quadratic::constant(l.c.clone());
                r = r.difference(&transfer, b)?;
                l.c = Rational::zero();
                self.subtract_poly(transfer, &l, &r, b)?;
            }
            self.normalize_leading(&mut l, &mut r, b)?;
            if !shift.is_zero() {
                let add_const = shift.mul(shift, b)?;
                l.c = add_const.clone();
                r.c = r.c.add(&add_const, b)?;
                let term = self.eq.term(&Quadratic::constant(add_const), b)?;
                self.push_poly(QuadraticMove::Add { term }, &l, &r, b)?;
            }
        }
        if !shift.is_zero() {
            let shift_text = self.eq.term(&Quadratic::constant(shift.clone()), b)?;
            self.push_raw(
                QuadraticMove::CompleteSquare { shift: shift_text },
                completed.to_owned(),
                b,
            )?;
        }
        Ok(())
    }

    fn normalize_leading(
        &mut self,
        l: &mut Quadratic,
        r: &mut Quadratic,
        b: &mut Budget,
    ) -> Result<()> {
        if l.a.is_one() {
            return Ok(());
        }
        let divisor = self.eq.term(&Quadratic::constant(l.a.clone()), b)?;
        let inv = Rational::one().div(&l.a, b)?;
        *l = l.scale(&inv, b)?;
        *r = r.scale(&inv, b)?;
        self.push_poly(QuadraticMove::Divide { divisor }, l, r, b)
    }

    fn finish_from_square(
        &mut self,
        shift: &Rational,
        rhs: &Rational,
        b: &mut Budget,
    ) -> Result<()> {
        if rhs.sign().is_lt() {
            let rhs_text = self.eq.term(&Quadratic::constant(rhs.clone()), b)?;
            return self.push_raw(
                QuadraticMove::NegativeSquare { rhs: rhs_text },
                "0 = 1".into(),
                b,
            );
        }
        if rhs.is_zero() {
            let radicand = self.eq.term(&Quadratic::constant(Rational::zero()), b)?;
            let linear_eq = self.eq.equation(
                &Quadratic::affine(Rational::one(), shift.clone()),
                &Quadratic::constant(Rational::zero()),
                b,
            )?;
            self.push_raw(QuadraticMove::TakeSquareRoot { radicand }, linear_eq, b)?;
            if !shift.is_zero() {
                let center = shift.neg();
                let term = self.eq.term(&Quadratic::constant(center.clone()), b)?;
                let final_eq = self.eq.equation(
                    &Quadratic::affine(Rational::one(), Rational::zero()),
                    &Quadratic::constant(center),
                    b,
                )?;
                self.push_raw(QuadraticMove::Add { term }, final_eq, b)?;
            }
            return Ok(());
        }
        let radicand = self.eq.term(&Quadratic::constant(rhs.clone()), b)?;
        let branches = self.eq.square_root_branches(shift, rhs, b)?;
        self.push_raw(QuadraticMove::TakeSquareRoot { radicand }, branches, b)?;
        if !shift.is_zero() {
            let center = shift.neg();
            let term = self.eq.term(&Quadratic::constant(center.clone()), b)?;
            let (_, final_eq) = self.eq.isolated_roots(&center, rhs, b)?;
            self.push_raw(QuadraticMove::IsolateBranches { term }, final_eq, b)?;
        }
        Ok(())
    }

    fn derive_cancelled(&mut self, b: &mut Budget) -> Result<()> {
        let (mut l, mut r) = (self.eq.left.clone(), self.eq.right.clone());
        if needs_quadratic_collection(self.session, &self.eq.source, b)? {
            self.push_poly(QuadraticMove::Simplify, &l, &r, b)?;
        }
        let quad = Quadratic {
            a: r.a.clone(),
            b: Rational::zero(),
            c: Rational::zero(),
        };
        l.a = Rational::zero();
        r.a = Rational::zero();
        self.subtract_poly(quad, &l, &r, b)?;
        if l.b.is_zero() && !r.b.is_zero() {
            std::mem::swap(&mut l, &mut r);
            self.push_poly(QuadraticMove::Exchange, &l, &r, b)?;
        }
        if !r.b.is_zero() {
            let transfer = Quadratic::affine(r.b.clone(), Rational::zero());
            l = l.difference(&transfer, b)?;
            r.b = Rational::zero();
            self.subtract_poly(transfer, &l, &r, b)?;
        }
        if !l.b.is_zero() {
            if !l.c.is_zero() {
                let transfer = Quadratic::constant(l.c.clone());
                r = r.difference(&transfer, b)?;
                l.c = Rational::zero();
                self.subtract_poly(transfer, &l, &r, b)?;
            }
            if !l.b.is_one() {
                let divisor = self.eq.term(&Quadratic::constant(l.b.clone()), b)?;
                r.c = r.c.div(&l.b, b)?;
                l.b = Rational::one();
                self.push_poly(QuadraticMove::Divide { divisor }, &l, &r, b)?;
            }
        }
        Ok(())
    }

    fn subtract_poly(
        &mut self,
        transfer: Quadratic,
        left: &Quadratic,
        right: &Quadratic,
        b: &mut Budget,
    ) -> Result<()> {
        let term = self.eq.term(&transfer.neg(), b)?;
        self.push_poly(QuadraticMove::Add { term }, left, right, b)
    }

    fn push_poly(
        &mut self,
        action: QuadraticMove,
        left: &Quadratic,
        right: &Quadratic,
        b: &mut Budget,
    ) -> Result<()> {
        let next = self.eq.equation(left, right, b)?;
        self.push_raw(action, next, b)
    }

    fn push_raw(&mut self, action: QuadraticMove, next: String, b: &mut Budget) -> Result<()> {
        if self.current == next {
            return Ok(());
        }
        let query = Query::compare(Goal::Solutions, &self.current, &next);
        let proof = self.session.verify_step(query, Some(&action.reason()), b)?;
        if !proof.accepted() {
            return Err(Error::Invariant("unjustified quadratic tutorial step"));
        }
        self.steps.push(QuadraticTransition { action, proof });
        self.current = next;
        Ok(())
    }
}

/// Detect unexpanded products, powers of compound terms, or uncollected like terms.
fn needs_quadratic_collection(s: &Session, source: &str, b: &mut Budget) -> Result<bool> {
    let x = s.parse(source, b)?;
    let Some((op::EQ, [left, right])) = x.system_call(x.root()) else {
        return Ok(false);
    };
    for side in [*left, *right] {
        let expr = x.at(side)?;
        let mut seen = [false; 3];
        if !check_additive_side(&expr, expr.root(), &mut seen, b)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn check_additive_side(expr: &Expr, id: Id, seen: &mut [bool; 3], b: &mut Budget) -> Result<bool> {
    b.work(1)?;
    if let Some((op::ADD | op::SUB, [a, c])) = expr.system_call(id) {
        return Ok(
            check_additive_side(expr, *a, seen, b)? && check_additive_side(expr, *c, seen, b)?
        );
    }
    let Some(deg) = monomial_degree(expr, id, b)? else {
        return Ok(false);
    };
    if seen[deg] {
        return Ok(false);
    }
    seen[deg] = true;
    Ok(true)
}

fn monomial_degree(expr: &Expr, id: Id, b: &mut Budget) -> Result<Option<usize>> {
    b.work(1)?;
    if let Some((head, args)) = expr.system_call(id) {
        return match (head, args) {
            (op::NEG, [a]) => monomial_degree(expr, *a, b),
            (op::MUL, [a, c]) => {
                let (Some(da), Some(dc)) =
                    (monomial_degree(expr, *a, b)?, monomial_degree(expr, *c, b)?)
                else {
                    return Ok(None);
                };
                Ok((da + dc <= 2 && (da == 0 || dc == 0)).then_some(da + dc))
            }
            (op::DIV, [a, c]) => {
                let (Some(da), Some(dc)) =
                    (monomial_degree(expr, *a, b)?, monomial_degree(expr, *c, b)?)
                else {
                    return Ok(None);
                };
                Ok((dc == 0).then_some(da))
            }
            (op::POW, [base, exp]) => {
                let is_var = expr.term(*base)?.as_user().is_some();
                let is_two =
                    matches!(expr.term(*exp)?, rustmath::Term::Number(n) if n.as_ref() == "2");
                Ok((is_var && is_two).then_some(2))
            }
            _ => Ok(None),
        };
    }
    Ok(Some(usize::from(expr.term(id)?.as_user().is_some())))
}
