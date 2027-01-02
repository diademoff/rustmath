//! Finite linear combinations `sum_i alg_i * trans_i` in `math-algebra`.
//! Emits domain cuts eagerly on ingestion so cancelled or merged terms never
//! drop boundary points from the partition.
use super::super::logarithm::Log;
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Q, Result};
use super::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg, domain_trans,
    is_opaque_algebraic, is_tower_algebraic,
};
use super::factored::Factored;
use super::lin_factor::{
    emit_varexp_lin_pair_cuts, fold_trans_sum, scaled_trans_item, try_factor_four_term,
    try_factor_rank1,
};
use super::lin_lift::{
    copy_trans, expand_exp_terms, expand_log_rat_terms, lift_factored, mul_term_exp,
    trans_proportional_ratio,
};
use super::lin_quad::{
    emit_definite_homog_quad_cuts, try_factor_homog_quad, try_reduce_shared_arg_logs,
};
use math_kernel::op;

const MAX_LIN_RAW: usize = 16;
const MAX_LIN_TERMS: usize = 9;

#[derive(Debug)]
pub(super) struct LinTerm {
    pub(super) alg: Item,
    pub(super) trans: Option<Item>,
}

#[derive(Debug)]
pub(in crate::lower) struct LinCombo {
    pub(super) terms: Vec<LinTerm>,
    pub(super) invalid: bool,
}

impl LinCombo {
    pub(in crate::lower) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        let mut terms = Vec::with_capacity(self.terms.len());
        for t in &self.terms {
            terms.push(LinTerm {
                alg: copy_alg(&t.alg, b)?,
                trans: match &t.trans {
                    None => None,
                    Some(v) => Some(copy_trans(v, b)?),
                },
            });
        }
        Ok(Self {
            terms,
            invalid: self.invalid,
        })
    }

    pub(in crate::lower) fn negate(mut self, cover: &mut Cover, b: &mut Budget) -> Result<Self> {
        let neg1 = Q::from(-1);
        for t in &mut self.terms {
            t.alg = alg_scale(cover, &t.alg, &neg1, b)?;
        }
        Ok(self)
    }

    pub(in crate::lower) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        for t in &self.terms {
            alg_domain_cuts(cover, &t.alg, b)?;
            if let Some(tr) = &t.trans {
                domain_trans(cover, tr, b)?;
            }
        }
        Ok(())
    }

    fn lift_log_item(
        cover: &mut Cover,
        log: &Log,
        b: &mut Budget,
    ) -> Result<Option<(Vec<LinTerm>, bool)>> {
        match log {
            Log::Rat(lr) => {
                lr.domain_cuts(cover, b)?;
                let one = const_alg(Q::one());
                Ok(Some((
                    expand_log_rat_terms(cover, lr, &one, b)?,
                    lr.invalid,
                )))
            }
            Log::Prod(lp) => {
                let Some((scale, r0, r1)) = lp.try_as_log_rat_pair(cover, b)? else {
                    return Ok(None);
                };
                let pair = Factored::combine(op::MUL, &r0, &r1, b)?;
                Ok(Some((
                    vec![LinTerm {
                        alg: const_alg(scale),
                        trans: Some(Item::Factored(Box::new(pair))),
                    }],
                    false,
                )))
            }
        }
    }

    pub(super) fn from_item(
        cover: &mut Cover,
        item: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        if let Item::LinCombo(lc) = item {
            return Ok(Some(lc.duplicate(b)?));
        }
        if let Item::Factored(f) = item {
            return lift_factored(cover, f, b);
        }
        cover.needs_sign_domain = true;
        let unit = |item: &Item, b: &mut Budget| -> Result<Vec<LinTerm>> {
            Ok(vec![LinTerm {
                alg: const_alg(Q::one()),
                trans: Some(copy_trans(item, b)?),
            }])
        };
        let (terms, invalid) = if is_tower_algebraic(item) {
            alg_domain_cuts(cover, item, b)?;
            (
                vec![LinTerm {
                    alg: copy_alg(item, b)?,
                    trans: None,
                }],
                false,
            )
        } else if is_opaque_algebraic(item) {
            alg_domain_cuts(cover, item, b)?;
            (unit(item, b)?, false)
        } else if let Item::Exp(e) = item {
            e.domain_cuts(cover, b)?;
            let one = const_alg(Q::one());
            let Some(ts) = expand_exp_terms(cover, e, &one, b)? else {
                return Ok(None);
            };
            (ts, e.invalid)
        } else if let Item::SurdExp(s) = item {
            s.domain_cuts(cover, b)?;
            (unit(item, b)?, s.invalid)
        } else if let Item::VarExp(v) = item {
            v.domain_cuts(cover, b)?;
            (unit(item, b)?, false)
        } else if let Item::Log(l) = item {
            let Some(res) = Self::lift_log_item(cover, l, b)? else {
                return Ok(None);
            };
            res
        } else {
            return Ok(None);
        };
        let mut out = Self { terms, invalid };
        out.drop_zero_terms(b)?;
        Ok(Some(out))
    }

    pub(super) fn drop_zero_terms(&mut self, b: &mut Budget) -> Result<()> {
        let mut kept = Vec::with_capacity(self.terms.len());
        for t in self.terms.drain(..) {
            if alg_constant_value(&t.alg, b)?.is_some_and(|c| c.is_zero()) {
                continue;
            }
            kept.push(t);
        }
        self.terms = kept;
        Ok(())
    }

    fn merge_like_terms(&mut self, cover: &mut Cover, b: &mut Budget) -> Result<bool> {
        let raw = std::mem::take(&mut self.terms);
        let mut merged: Vec<LinTerm> = Vec::with_capacity(raw.len());
        for term in raw {
            if alg_constant_value(&term.alg, b)?.is_some_and(|c| c.is_zero()) {
                continue;
            }
            let mut hit = None;
            for (idx, prev) in merged.iter().enumerate() {
                if let Some(c) = trans_proportional_ratio(cover, &prev.trans, &term.trans, b)? {
                    hit = Some((idx, c));
                    break;
                }
            }
            if let Some((idx, c)) = hit {
                let scaled = alg_scale(cover, &term.alg, &c, b)?;
                let sum_alg = alg_binary(cover, op::ADD, &merged[idx].alg, &scaled, b)?;
                alg_domain_cuts(cover, &sum_alg, b)?;
                merged[idx].alg = sum_alg;
            } else {
                merged.push(term);
            }
        }
        self.terms = merged;
        self.drop_zero_terms(b)?;
        Ok(self.terms.len() <= MAX_LIN_TERMS)
    }

    pub(in crate::lower) fn combine(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        match name {
            op::ADD | op::SUB => Self::combine_add_sub(cover, name, lhs, rhs, b),
            op::MUL => Self::combine_mul(cover, lhs, rhs, b),
            op::DIV => Self::combine_div(cover, lhs, rhs, b),
            _ => Err(Error::Unsupported("unsupported linear-combo operation")),
        }
    }

    fn combine_add_sub(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        let Some(mut a) = Self::from_item(cover, lhs, b)? else {
            return Err(Error::Unsupported("cannot lift left operand to linear sum"));
        };
        let Some(mut d) = Self::from_item(cover, rhs, b)? else {
            return Err(Error::Unsupported(
                "cannot lift right operand to linear sum",
            ));
        };
        if name == op::SUB {
            d = d.negate(cover, b)?;
        }
        if a.terms.len() + d.terms.len() > MAX_LIN_RAW {
            return Err(Error::Unsupported("linear combination term limit"));
        }
        a.invalid |= d.invalid;
        a.terms.extend(d.terms);
        if !a.merge_like_terms(cover, b)? {
            return Err(Error::Unsupported("linear combination term limit"));
        }
        if a.terms.len() <= 1
            && let Some(v) = a.try_reduce_to_item(cover, b)?
        {
            return Ok(v);
        }
        Ok(Item::LinCombo(Box::new(a)))
    }

    fn combine_mul(cover: &mut Cover, lhs: &Item, rhs: &Item, b: &mut Budget) -> Result<Item> {
        let (lc, other) = match (lhs, rhs) {
            (Item::LinCombo(lc), o) => (lc, o),
            (o, Item::LinCombo(lc)) => (lc, o),
            _ => return Err(Error::Unsupported("expected linear combination")),
        };
        if is_tower_algebraic(other) {
            let mut out = lc.duplicate(b)?;
            alg_domain_cuts(cover, other, b)?;
            for t in &mut out.terms {
                t.alg = alg_binary(cover, op::MUL, &t.alg, other, b)?;
            }
            out.drop_zero_terms(b)?;
            return Ok(Item::LinCombo(Box::new(out)));
        }
        if let Item::Exp(em) = other
            && em.is_monomial()
            && lc.terms.iter().all(|t| {
                t.trans.is_none() || matches!(&t.trans, Some(Item::Exp(e)) if e.is_monomial())
            })
        {
            let mut out = lc.duplicate(b)?;
            em.domain_cuts(cover, b)?;
            out.invalid |= em.invalid;
            for t in &mut out.terms {
                t.trans = mul_term_exp(cover, t.trans.take(), em, &mut t.alg, b)?;
            }
            out.drop_zero_terms(b)?;
            return Ok(Item::LinCombo(Box::new(out)));
        }
        let Some(reduced) = lc.try_reduce_to_item(cover, b)? else {
            return Err(Error::Unsupported("cannot multiply unfactored linear sum"));
        };
        Ok(Item::Factored(Box::new(Factored::combine(
            op::MUL,
            &reduced,
            other,
            b,
        )?)))
    }

    fn combine_div(cover: &mut Cover, lhs: &Item, rhs: &Item, b: &mut Budget) -> Result<Item> {
        if let Item::LinCombo(lc) = lhs
            && is_tower_algebraic(rhs)
        {
            let mut out = lc.duplicate(b)?;
            cover.compare(rhs, &const_alg(Q::zero()), b)?;
            if alg_constant_value(rhs, b)?.is_some_and(|c| c.is_zero()) {
                out.invalid = true;
                out.terms.clear();
                return Ok(Item::LinCombo(Box::new(out)));
            }
            for t in &mut out.terms {
                t.alg = alg_binary(cover, op::DIV, &t.alg, rhs, b)?;
            }
            out.drop_zero_terms(b)?;
            return Ok(Item::LinCombo(Box::new(out)));
        }
        // A sum can have a certified sign even when it does not factor.
        // Leave each operand intact until a sign or a domain is requested.
        Ok(Item::Factored(Box::new(Factored::combine(
            op::DIV,
            lhs,
            rhs,
            b,
        )?)))
    }

    pub(super) fn term_to_item(cover: &mut Cover, t: &LinTerm, b: &mut Budget) -> Result<Item> {
        let Some(tr) = &t.trans else {
            return copy_alg(&t.alg, b);
        };
        if let Some(c) = alg_constant_value(&t.alg, b)?
            && let Some(v) = scaled_trans_item(cover, &c, &t.trans, b)?
        {
            return Ok(v);
        }
        Ok(Item::Factored(Box::new(Factored::combine(
            op::MUL,
            &t.alg,
            tr,
            b,
        )?)))
    }

    pub(super) fn try_reduce_to_item(
        &self,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Option<Item>> {
        if self.terms.is_empty() {
            return Ok(Some(Item::Value(
                Form::PLAIN,
                Fraction::constant(Q::zero()),
            )));
        }
        if self.terms.len() == 1 {
            return Ok(Some(Self::term_to_item(cover, &self.terms[0], b)?));
        }
        if self.terms.len() == 2
            && let Some(v) = try_combine_two_terms(cover, &self.terms[0], &self.terms[1], b)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = try_reduce_shared_arg_logs(cover, self, b)? {
            return Ok(Some(v));
        }
        if let Some(v) = try_factor_homog_quad(cover, self, b)? {
            return Ok(Some(v));
        }
        if let Some(v) = try_factor_rank1(cover, self, b)? {
            return Ok(Some(v));
        }
        try_factor_four_term(cover, self, b)
            .map(|opt| opt.filter(|x| !matches!(x, Item::LinCombo(_))))
    }

    pub(in crate::lower) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if let Some(reduced) = self.try_reduce_to_item(cover, b)? {
            return emit_item_cuts(cover, &reduced, b);
        }
        if emit_definite_homog_quad_cuts(cover, self, b)? {
            return Ok(());
        }
        if emit_varexp_lin_pair_cuts(cover, self, b)? {
            return Ok(());
        }
        if super::family::sum_cuts(self, cover, b)? {
            return Ok(());
        }
        super::shifted_sum::emit_cuts(self, cover, b)?;
        // The checker can still prove a sum of terms with matching signs.
        for term in &self.terms {
            emit_item_cuts(cover, &term.alg, b)?;
            if let Some(v) = &term.trans {
                emit_item_cuts(cover, v, b)?;
            }
        }
        Ok(())
    }

    pub(in crate::lower) fn compare(
        cover: &mut Cover,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<()> {
        let diff = Self::combine_add_sub(cover, op::SUB, a, d, b)?;
        emit_item_cuts(cover, &diff, b)
    }
}

fn emit_item_cuts(cover: &mut Cover, item: &Item, b: &mut Budget) -> Result<()> {
    match item {
        Item::LinCombo(lc) => lc.cuts(cover, b),
        Item::Factored(f) => f.cuts(cover, b),
        Item::Exp(e) => e.cuts(cover, b),
        Item::SurdExp(s) => s.cuts(cover, b),
        Item::VarExp(v) => v.domain_cuts(cover, b),
        Item::Log(l) => l.cuts(cover, b),
        Item::SameBase(sb) => sb.cuts(cover, b),
        Item::Quadratic(q) => q.cuts(cover, b),
        Item::Value(_, f) => {
            cover.domain(f, b)?;
            cover.add(f.numerator(), b)
        }
        _ => Err(Error::Unsupported("unsupported linear-combo reduced item")),
    }
}

fn try_combine_two_terms(
    cover: &mut Cover,
    t0: &LinTerm,
    t1: &LinTerm,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let v0 = LinCombo::term_to_item(cover, t0, b)?;
    let v1 = LinCombo::term_to_item(cover, t1, b)?;
    fold_trans_sum(cover, v0, v1, b)
}
