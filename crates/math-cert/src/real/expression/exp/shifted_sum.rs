//! Cell-wise shifted sum sign certification for `LinCombo` in `math-cert`.
//!
//! For any exact rational shifts `(a_0, ..., a_{k-1})` drawn from
//! `{0} U line.levels()` with exact residual `R = sum_i a_i`,
//! `sum_i T_i(x) = R + sum_i (T_i(x) - a_i)` holds identically on `lc.valid`.
use super::super::super::arithmetic::constant;
use super::super::levels;
use super::super::logarithm::{Log, LogRat};
use super::super::same_base::SameBase;
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};
use super::alg::{alg_constant_value, alg_defined_mask, const_alg, copy_alg, zero_alg};
use super::family::common_sign;
use super::lin_combo::{LinCombo, LinTerm};
use super::poly::exact_log_int;
use super::{Exp, VarExp};

const MAX_PAIR_POOL: usize = 32;

type ShiftSigns = Vec<Option<i8>>;

struct ShiftCache {
    pool: Vec<Q>,
    entries: Vec<Vec<Option<Option<ShiftSigns>>>>,
}

impl ShiftCache {
    fn new(terms: usize, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        let mut pool = Vec::with_capacity(1 + line.levels().len());
        pool.push(Q::zero());
        for level in line.levels() {
            if !level.is_zero() {
                pool.push(level.clone());
            }
        }
        let slots = terms.saturating_mul(pool.len());
        m.pay(
            slots + 1,
            slots.saturating_mul(size_of::<Option<Option<ShiftSigns>>>()),
        )?;
        Ok(Self {
            entries: vec![vec![None; pool.len()]; terms],
            pool,
        })
    }

    fn get(
        &mut self,
        idx: usize,
        p_idx: usize,
        lc: &LinCombo,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<&[Option<i8>]>> {
        m.pay(1, 0)?;
        if self.entries[idx][p_idx].is_none() {
            let strict_zero = self.pool.len() == 1;
            let computed = term_shift_signs(
                &lc.terms[idx],
                &self.pool[p_idx],
                &lc.valid,
                strict_zero,
                line,
                m,
            )?;
            self.entries[idx][p_idx] = Some(computed);
        }
        Ok(self.entries[idx][p_idx]
            .as_ref()
            .and_then(|inner| inner.as_deref()))
    }
}

fn ok_or_skip<T>(res: Result<T>) -> Result<Option<T>> {
    match res {
        Ok(v) => Ok(Some(v)),
        Err(e @ CertError::BudgetExceeded(_)) => Err(e),
        Err(_) => Ok(None),
    }
}

fn cells_to_signs(cells: Vec<OrderingCell>, scale: i8, alg_def: Option<&[bool]>) -> ShiftSigns {
    cells
        .into_iter()
        .enumerate()
        .map(|(j, cell)| {
            let ok = cell.left && cell.right && alg_def.is_none_or(|mask| mask[j]);
            ok.then_some(scale * cell.difference)
        })
        .collect()
}

fn atomic_shift_signs(
    tr: &Value,
    target: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<ShiftSigns>> {
    match tr {
        Value::Scalar(s) => {
            let rhs = Scalar::new(constant(target.clone()), line);
            let Some(cells) = ok_or_skip(s.compare(&rhs, line, m))? else {
                return Ok(None);
            };
            Ok(Some(cells_to_signs(cells, 1, None)))
        }
        Value::SameBase(_) => {
            let rhs = const_alg(target.clone(), line);
            let Some(Some(cells)) = ok_or_skip(SameBase::compare_values(tr, &rhs, line, m))? else {
                return Ok(None);
            };
            Ok(Some(cells_to_signs(cells, 1, None)))
        }
        Value::Exp(e) => exp_shift_signs(e, target, line, m),
        Value::SurdExp(s) => {
            let mut diff = s.duplicate(m)?;
            let td = crate::poly_q::poly_scale(target, &diff.den, m.bits())?;
            diff.num = m.combine(&diff.num, &td, true)?;
            ok_or_skip(diff.signs(line, m))
        }
        Value::Log(l) if matches!(l.as_ref(), Log::Rat(_)) => {
            let rhs = const_alg(target.clone(), line);
            let Some(Some(diff)) =
                ok_or_skip(LogRat::combine_value(Op::Subtract, tr, &rhs, line, m))?
            else {
                return Ok(None);
            };
            ok_or_skip(diff.eval_signs(line, m))
        }
        Value::VarExp(_) => {
            let rhs = const_alg(target.clone(), line);
            let Some(Some(cells)) = ok_or_skip(VarExp::try_compare(tr, &rhs, line, m))? else {
                return Ok(None);
            };
            Ok(Some(cells_to_signs(cells, 1, None)))
        }
        _ => Ok(None),
    }
}

fn exp_shift_signs(
    e: &Exp,
    target: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<ShiftSigns>> {
    if !e.is_monomial() || e.den.len() != 1 || e.den[0].is_zero() {
        return Ok(None);
    }
    let c_e = e
        .num
        .first()
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(&e.den[0], m.bits())?;
    if c_e.is_zero() || e.scale_base == Q::one() {
        let mask = e.defined_mask(line, m)?;
        let s = c_e.checked_sub(target, m.bits())?.sign_i8();
        return Ok(Some(mask.into_iter().map(|ok| ok.then_some(s)).collect()));
    }
    if e.scale_base <= Q::one() {
        return Ok(None);
    }
    let ratio = target.checked_div(&c_e, m.bits())?;
    let c_sign = c_e.sign_i8();
    if ratio.sign_i8() <= 0 {
        let mask = e.defined_mask(line, m)?;
        return Ok(Some(
            mask.into_iter().map(|ok| ok.then_some(c_sign)).collect(),
        ));
    }
    if let Some(k) = exact_log_int(&ratio, &e.scale_base, m)? {
        let kq = Q::from_pair(k, 1, m.bits())?;
        let Some(cmp) = ok_or_skip(levels::compare_exponent(&e.scale_exp, &kq, line, m))? else {
            return Ok(None);
        };
        return Ok(Some(
            cmp.into_iter()
                .zip(&e.valid)
                .map(|(s, &ok)| if ok { s.map(|v| c_sign * v) } else { None })
                .collect(),
        ));
    }
    let diff = Exp {
        scale_base: Q::one(),
        scale_exp: Box::new(zero_alg(line)),
        ratio_base: e.scale_base.clone(),
        ratio_exp: Box::new(copy_alg(&e.scale_exp, m)?),
        num: crate::poly_q::trim_zeros(vec![target.neg(), c_e]),
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: e.valid.clone(),
    };
    ok_or_skip(diff.signs(line, m))
}

fn zero_shift_signs(
    term: &LinTerm,
    lc_valid: &[bool],
    strict: bool,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<ShiftSigns>> {
    let a = if strict {
        term.alg.signs(line, m)?
    } else {
        let Some(s) = ok_or_skip(term.alg.signs(line, m))? else {
            return Ok(None);
        };
        s
    };
    let t = match &term.trans {
        None => None,
        Some(v) if strict => Some(v.signs(line, m)?),
        Some(v) => match ok_or_skip(v.signs(line, m))? {
            Some(ts) => Some(ts),
            None => return Ok(None),
        },
    };
    let mut out = Vec::with_capacity(line.len());
    for (j, &ok) in lc_valid.iter().enumerate() {
        if !ok {
            out.push(None);
            continue;
        }
        let prod = a[j].and_then(|sa| t.as_ref().map_or(Some(sa), |ts| ts[j].map(|st| sa * st)));
        if strict && prod.is_none() {
            return Err(CertError::CompletenessUnproved);
        }
        out.push(prod);
    }
    Ok(Some(out))
}

fn term_shift_signs(
    term: &LinTerm,
    shift: &Q,
    lc_valid: &[bool],
    strict_zero: bool,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<ShiftSigns>> {
    m.pay(
        line.len() + 1,
        line.len().saturating_mul(size_of::<Option<i8>>()),
    )?;
    if shift.is_zero() {
        return zero_shift_signs(term, lc_valid, strict_zero, line, m);
    }
    let Some(tr) = &term.trans else {
        let rhs = const_alg(shift.clone(), line);
        let Some(cells) = ok_or_skip(term.alg.compare(&rhs, line, m))? else {
            return Ok(None);
        };
        return Ok(Some(cells_to_signs(cells, 1, None)));
    };
    let Some(c) = alg_constant_value(&term.alg, line, m)? else {
        return Ok(None);
    };
    if c.is_zero() {
        return Ok(None);
    }
    let alg_def = alg_defined_mask(&term.alg, line, m)?;
    let target = shift.checked_div(&c, m.bits())?;
    let Some(raw) = atomic_shift_signs(tr, &target, line, m)? else {
        return Ok(None);
    };
    let scale = c.sign_i8();
    Ok(Some(
        raw.into_iter()
            .zip(alg_def)
            .map(|(s, ok)| if ok { s.map(|v| scale * v) } else { None })
            .collect(),
    ))
}

fn apply_tuple(
    tuple: &[usize],
    residual_sign: i8,
    lc: &LinCombo,
    cache: &ShiftCache,
    decided: &mut [Option<i8>],
    undecided: &mut usize,
    m: &mut Meter<'_>,
) -> Result<()> {
    m.pay(lc.valid.len().saturating_mul(tuple.len().max(1)), 0)?;
    for (j, slot) in decided.iter_mut().enumerate() {
        if !lc.valid[j] || slot.is_some() {
            continue;
        }
        let mut acc = Some(residual_sign);
        for (i, &p_idx) in tuple.iter().enumerate() {
            let Some(Some(Some(signs))) = cache.entries[i].get(p_idx) else {
                acc = None;
                break;
            };
            let Some(s) = signs[j] else {
                acc = None;
                break;
            };
            acc = acc.and_then(|cur| common_sign(cur, s));
            if acc.is_none() {
                break;
            }
        }
        if let Some(sign) = acc {
            *slot = Some(sign);
            *undecided = undecided.saturating_sub(1);
        }
    }
    Ok(())
}

fn matches_boundary(signs: &[Option<i8>], b_idx: usize) -> bool {
    if signs[b_idx] == Some(0) {
        return true;
    }
    signs[b_idx].is_none()
        && b_idx > 0
        && b_idx + 1 < signs.len()
        && matches!(
            (signs[b_idx - 1], signs[b_idx + 1]),
            (Some(l), Some(r)) if l * r < 0
        )
}

fn boundary_pass(
    lc: &LinCombo,
    cache: &mut ShiftCache,
    decided: &mut [Option<i8>],
    undecided: &mut usize,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<()> {
    let k = lc.terms.len();
    let pool_len = cache.pool.len();
    let mut tuple = vec![0usize; k];
    for b_idx in (1..line.len()).step_by(2) {
        if *undecided == 0 {
            return Ok(());
        }
        m.pay(1, 0)?;
        let mut matched = true;
        for (i, slot) in tuple.iter_mut().enumerate() {
            let mut found = None;
            for p_idx in 0..pool_len {
                if let Some(signs) = cache.get(i, p_idx, lc, line, m)?
                    && matches_boundary(signs, b_idx)
                {
                    found = Some(p_idx);
                    break;
                }
            }
            let Some(p_idx) = found else {
                matched = false;
                break;
            };
            *slot = p_idx;
        }
        if !matched {
            continue;
        }
        let mut residual = Q::zero();
        for &p_idx in &tuple {
            residual = residual.checked_add(&cache.pool[p_idx], m.bits())?;
        }
        apply_tuple(&tuple, residual.sign_i8(), lc, cache, decided, undecided, m)?;
    }
    Ok(())
}

fn pair_pass(
    lc: &LinCombo,
    cache: &mut ShiftCache,
    decided: &mut [Option<i8>],
    undecided: &mut usize,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<()> {
    let pool_len = cache.pool.len();
    if lc.terms.len() != 2 || pool_len > MAX_PAIR_POOL {
        return Ok(());
    }
    for p0 in 0..pool_len {
        if *undecided == 0 {
            return Ok(());
        }
        if cache.get(0, p0, lc, line, m)?.is_none() {
            continue;
        }
        for p1 in 0..pool_len {
            if *undecided == 0 {
                return Ok(());
            }
            if cache.get(1, p1, lc, line, m)?.is_none() {
                continue;
            }
            let r_sign = cache.pool[p0]
                .checked_add(&cache.pool[p1], m.bits())?
                .sign_i8();
            apply_tuple(&[p0, p1], r_sign, lc, cache, decided, undecided, m)?;
        }
    }
    Ok(())
}

pub(super) fn signs(
    lc: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    let k = lc.terms.len();
    let mut decided = vec![None; line.len()];
    let mut undecided = lc.valid.iter().filter(|&&ok| ok).count();
    let mut cache = ShiftCache::new(k, line, m)?;
    let zeros = vec![0usize; k];
    for i in 0..k {
        let _ = cache.get(i, 0, lc, line, m)?;
    }
    apply_tuple(&zeros, 0, lc, &cache, &mut decided, &mut undecided, m)?;
    if undecided > 0 && cache.pool.len() > 1 {
        boundary_pass(lc, &mut cache, &mut decided, &mut undecided, line, m)?;
    }
    if undecided > 0 && cache.pool.len() > 1 {
        pair_pass(lc, &mut cache, &mut decided, &mut undecided, line, m)?;
    }
    if undecided > 0 {
        return Err(CertError::TranscendentalSignUnproved);
    }
    Ok(decided)
}
