//! Conic classification, exact invariants, completing the square and rotation.
#![allow(clippy::possible_missing_else, clippy::too_many_arguments)]
use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, outcome};
use crate::ast::{
    Answer, ConicKind, ConicProperties, Expr, MethodId, Obligation, Opts, PhaseId, RelOp, SymbolId,
    Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use std::collections::BTreeSet;
const IRRATIONAL_ROTATION: &str = "conic_irrational_rotation";
#[derive(Clone)]
#[rustfmt::skip]
struct Coeffs { a: QuadSurd, b: QuadSurd, c: QuadSurd, d: QuadSurd, e: QuadSurd, f: QuadSurd, }
#[rustfmt::skip]
fn zero() -> QuadSurd { QuadSurd::from_rat(&Rat::zero()) }
#[rustfmt::skip]
fn one() -> QuadSurd { QuadSurd::from_rat(&Rat::one()) }
#[rustfmt::skip]
fn rat(value: i64) -> QuadSurd { QuadSurd::from_rat(&Rat::from_i64(value)) }
#[rustfmt::skip]
fn qadd(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
left.checked_add(right) }
#[rustfmt::skip]
fn qsub(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
left.checked_sub(right) }
#[rustfmt::skip]
fn qmul(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
left.checked_mul(right) }
#[rustfmt::skip]
fn qdiv(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
left.checked_div(right) }
/// Multiplies two exact values, folding pure radical products of any radicand.
#[rustfmt::skip]
fn qvalue(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
if left.b().is_zero() || right.b().is_zero() { return left.checked_mul(right); }
if left.a().is_zero() && right.a().is_zero() {
let coeff = left.b().checked_mul(right.b()).map_err(|_| {
Unsupported::OutOfScope("conic_coefficient_budget") })?;
let radicand = left.d().checked_mul(right.d()).map_err(|_| {
Unsupported::OutOfScope("conic_coefficient_budget") })?;
return QuadSurd::new(Rat::zero(), coeff, radicand); } left.checked_mul(right) }
#[rustfmt::skip]
fn sqrt_value(value: &QuadSurd) -> Result<QuadSurd, Unsupported> { if !value.b().is_zero() {
return Err(Unsupported::OutOfScope(IRRATIONAL_ROTATION)); } QuadSurd::from_sqrt_rat(value.a()) }
#[rustfmt::skip]
fn residual(problem: &Expr) -> Option<Expr> { match problem {
Expr::Rel(RelOp::Eq, left, right) => Some(Expr::add(vec![ left.as_ref().clone(),
Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]), ])), _ => None, } }
#[rustfmt::skip]
fn parse(problem: &Expr) -> Result<Option<(Coeffs, SymbolId, SymbolId)>, Unsupported> {
let Some(residual) = residual(problem) else { return Ok(None); };
let residual = crate::canon::canon_expand(&residual)?;
let Some(poly) = MultiPoly::from_expr(&residual)? else { return Ok(None); }; if poly.is_zero() {
return Ok(None); } let mut vars = BTreeSet::new(); for monomial in poly.terms().keys() {
for var in monomial.keys() { vars.insert(var.clone()); } } if vars.len() != 2 { return Ok(None); }
let mut names = vars.into_iter();
let x = names.next().ok_or(Unsupported::OutOfScope("conic_not_quadratic"))?;
let y = names.next().ok_or(Unsupported::OutOfScope("conic_not_quadratic"))?;
let mut values = [zero(), zero(), zero(), zero(), zero(), zero()];
for (monomial, coefficient) in poly.terms() { if monomial.keys().any(|var| var != &x && var != &y) {
return Ok(None); } let xp = *monomial.get(&x).unwrap_or(&0);
let yp = *monomial.get(&y).unwrap_or(&0); let slot = match (xp, yp) { (2, 0) => 0, (1, 1) => 1,
(0, 2) => 2, (1, 0) => 3, (0, 1) => 4, (0, 0) => 5, _ => return Ok(None), };
values[slot] = qadd(&values[slot], &QuadSurd::from_rat(coefficient))?; } Ok(Some(( Coeffs {
a: values[0].clone(), b: values[1].clone(), c: values[2].clone(), d: values[3].clone(),
e: values[4].clone(), f: values[5].clone(), }, x, y, ))) }
#[rustfmt::skip]
fn invariants(coeffs: &Coeffs) -> Result<(QuadSurd, QuadSurd), Unsupported> {
let half_b = qdiv(&coeffs.b, &rat(2))?;
let delta = qsub(&qmul(&coeffs.a, &coeffs.c)?, &qmul(&half_b, &half_b)?)?;
let half_d = qdiv(&coeffs.d, &rat(2))?; let half_e = qdiv(&coeffs.e, &rat(2))?; let first = qmul(
&coeffs.a, &qsub( &qmul(&coeffs.c, &coeffs.f)?, &qmul(&half_e, &half_e)?, )?, )?; let second = qmul(
&half_b, &qsub( &qmul(&half_b, &coeffs.f)?, &qmul(&half_e, &half_d)?, )?, )?; let third = qmul(
&half_d, &qsub( &qmul(&half_b, &half_e)?, &qmul(&coeffs.c, &half_d)?, )?, )?;
Ok((delta, qsub(&qadd(&first, &third)?, &second)?)) }
#[rustfmt::skip]
fn kind_of(coeffs: &Coeffs) -> Result<ConicKind, Unsupported> {
let (delta, big_delta) = invariants(coeffs)?; let delta_sign = delta.sign_real()?;
let big_sign = big_delta.sign_real()?; if delta_sign == core::cmp::Ordering::Equal {
if big_sign == core::cmp::Ordering::Equal { return Ok(parallel_kind(coeffs)); }
return Ok(ConicKind::Parabola); } if big_sign == core::cmp::Ordering::Equal {
return Ok(if delta_sign == core::cmp::Ordering::Greater { ConicKind::DegeneratePoint } else {
ConicKind::DegenerateLines }); } if delta_sign == core::cmp::Ordering::Less {
return Ok(ConicKind::Hyperbola); } let ratio = qdiv(&big_delta, &delta)?;
let ratio_sign = ratio.sign_real()?; if ratio_sign == core::cmp::Ordering::Equal {
return Ok(ConicKind::DegeneratePoint); } if ratio_sign == coeffs.a.sign_real()? {
return Ok(ConicKind::DegenerateEmpty); } if coeffs.a == coeffs.c && coeffs.b.is_zero() {
Ok(ConicKind::Circle) } else { Ok(ConicKind::Ellipse) } }
#[rustfmt::skip]
fn parallel_kind(coeffs: &Coeffs) -> ConicKind { let mut signs = BTreeSet::new(); for x in -2..=2 {
for y in -2..=2 { let Some(value) = sample(coeffs, x, y) else { continue; }; if value.is_zero() {
return ConicKind::DegenerateLines; } signs.insert(value.is_positive()); if signs.len() > 1 {
return ConicKind::DegenerateLines; } } } ConicKind::DegenerateEmpty }
#[rustfmt::skip]
fn sample(coeffs: &Coeffs, x: i64, y: i64) -> Option<Rat> { if !coeffs.a.b().is_zero()
|| !coeffs.b.b().is_zero() || !coeffs.c.b().is_zero() || !coeffs.d.b().is_zero()
|| !coeffs.e.b().is_zero() || !coeffs.f.b().is_zero() { return None; } let x = Rat::from_i64(x);
let y = Rat::from_i64(y); let mut value = coeffs.f.a().clone();
value = value.checked_add(&coeffs.d.a().checked_mul(&x).ok()?).ok()?;
value = value.checked_add(&coeffs.e.a().checked_mul(&y).ok()?).ok()?; value = value
.checked_add(&coeffs.a.a().checked_mul(&x.checked_mul(&x).ok()?).ok()?) .ok()?; value = value
.checked_add(&coeffs.b.a().checked_mul(&x.checked_mul(&y).ok()?).ok()?) .ok()?; value = value
.checked_add(&coeffs.c.a().checked_mul(&y.checked_mul(&y).ok()?).ok()?) .ok()?; Some(value) }
#[rustfmt::skip]
fn rotation(coeffs: &Coeffs) -> Result<Option<(QuadSurd, QuadSurd)>, Unsupported> {
if coeffs.b.is_zero() { return Ok(Some((one(), zero()))); } let p = qsub(&coeffs.a, &coeffs.c)?;
if p.is_zero() { let half = QuadSurd::new( Rat::zero(),
Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2))
.map_err(|_| Unsupported::OutOfScope("conic_coefficient_budget"))?, crate::num::Int::from_i64(2),
)?; return Ok(Some((half.clone(), half))); }
let radicand = qadd(&qmul(&p, &p)?, &qmul(&coeffs.b, &coeffs.b)?)?; if !radicand.b().is_zero() {
return Ok(None); } let Some(root) = radicand .a() .checked_exact_sqrt()
.map_err(|_| Unsupported::OutOfScope("conic_coefficient_budget"))? else { return Ok(None); };
let r = QuadSurd::from_rat(&root); let cos2 = qdiv(&p, &r)?; let sin2 = qdiv(&coeffs.b, &r)?;
let cos_sq = qdiv(&qadd(&one(), &cos2)?, &rat(2))?;
let sin_sq = qdiv(&qsub(&one(), &cos2)?, &rat(2))?; let Ok(cos) = sqrt_value(&cos_sq) else {
return Ok(None); }; let Ok(mut sin) = sqrt_value(&sin_sq) else { return Ok(None); };
if coeffs.b.sign_real()? == core::cmp::Ordering::Less { sin = qsub(&zero(), &sin)?; }
let identity = qadd(&qmul(&cos, &cos)?, &qmul(&sin, &sin)?)?; let cross = qmul(&cos, &sin)?;
if identity == one() && cross == qdiv(&sin2, &rat(2))? { return Ok(Some((cos, sin))); } Ok(None) }
#[rustfmt::skip]
fn rotated(coeffs: &Coeffs, cos: &QuadSurd, sin: &QuadSurd) -> Result<Coeffs, Unsupported> {
let cc = qmul(cos, cos)?; let ss = qmul(sin, sin)?; let cs = qmul(cos, sin)?;
let a = qadd(&qadd(&qmul(&coeffs.a, &cc)?, &qmul(&coeffs.b, &cs)?)?, &qmul(&coeffs.c, &ss)?)?;
let c = qadd(&qsub(&qmul(&coeffs.a, &ss)?, &qmul(&coeffs.b, &cs)?)?, &qmul(&coeffs.c, &cc)?)?;
let d = qadd(&qmul(&coeffs.d, cos)?, &qmul(&coeffs.e, sin)?)?;
let e = qsub(&qmul(&coeffs.e, cos)?, &qmul(&coeffs.d, sin)?)?; Ok(Coeffs { a, b: zero(), c, d, e,
f: coeffs.f.clone(), }) }
#[rustfmt::skip]
fn qexpr(value: &QuadSurd) -> Expr { value.to_expr() }
#[rustfmt::skip]
fn square(var: &SymbolId) -> Expr { Expr::pow(Expr::Symbol(var.clone()), Expr::int(2)) }
#[rustfmt::skip]
fn term(coeff: &QuadSurd, factors: Vec<Expr>) -> Option<Expr> { if coeff.is_zero() { return None; }
if *coeff == one() && !factors.is_empty() { return Some(match factors.len() {
1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(0)), _ => Expr::mul(factors), }); }
let mut items = vec![qexpr(coeff)]; items.extend(factors); Some(if items.len() == 1 {
items.remove(0) } else { Expr::mul(items) }) }
#[rustfmt::skip]
fn sum_terms(terms: Vec<Option<Expr>>) -> Expr {
let mut items = terms.into_iter().flatten().collect::<Vec<_>>(); match items.len() {
0 => Expr::int(0), 1 => items.remove(0), _ => Expr::add(items), } }
#[rustfmt::skip]
fn centered(a: &QuadSurd, c: &QuadSurd, f: &QuadSurd, x: &SymbolId, y: &SymbolId) -> Expr {
Expr::rel( RelOp::Eq, sum_terms(vec![ term(a, vec![square(x)]), term(c, vec![square(y)]),
term(f, Vec::new()), ]), Expr::int(0), ) }
#[rustfmt::skip]
fn shifted_square(coeff: &QuadSurd, shift: &QuadSurd, var: &SymbolId) -> Option<Expr> {
let base = Expr::add(vec![ Expr::Symbol(var.clone()), Expr::mul(vec![Expr::int(-1), qexpr(shift)]),
]); term(coeff, vec![Expr::pow(base, Expr::int(2))]) }
#[rustfmt::skip]
fn linear(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd, x: &SymbolId, y: &SymbolId) -> Option<Expr> {
if !compatible(&[a.clone(), b.clone(), c.clone()]) { return None; } let expr = sum_terms(vec![
term(a, vec![Expr::Symbol(x.clone())]), term(b, vec![Expr::Symbol(y.clone())]), term(c, Vec::new()),
]); Some(Expr::rel(RelOp::Eq, expr, Expr::int(0))) }
#[rustfmt::skip]
fn compatible(values: &[QuadSurd]) -> bool { let mut field = None; for value in values {
if value.b().is_zero() { continue; } match &field { None => field = Some(value.d().clone()),
Some(found) if found == value.d() => {} Some(_) => return false, } } true }
#[rustfmt::skip]
fn center(coeffs: &Coeffs, delta: &QuadSurd) -> Result<(QuadSurd, QuadSurd), Unsupported> {
let four = rat(4); let denominator = qmul(delta, &four)?; let h = qdiv(
&qsub(&qmul(&coeffs.b, &coeffs.e)?, &qmul(&rat(2), &qmul(&coeffs.c, &coeffs.d)?)?)?, &denominator,
)?; let k = qdiv(
&qsub(&qmul(&rat(2), &qmul(&coeffs.a, &coeffs.e)?)?, &qmul(&coeffs.b, &coeffs.d)?)?,
&qmul(&denominator, &rat(-1))?, )?; Ok((h, k)) }
#[rustfmt::skip]
fn shifted_constant(coeffs: &Coeffs, h: &QuadSurd, k: &QuadSurd) -> Result<QuadSurd, Unsupported> {
let quadratic = qadd( &qadd(&qmul(&coeffs.a, &qmul(h, h)?)?, &qmul(&coeffs.b, &qmul(h, k)?)?)?,
&qmul(&coeffs.c, &qmul(k, k)?)?, )?; qsub(&coeffs.f, &quadratic) }
#[rustfmt::skip]
fn map_point( u: &QuadSurd, v: &QuadSurd, cos: &QuadSurd, sin: &QuadSurd,
origin: &(QuadSurd, QuadSurd), ) -> Result<(QuadSurd, QuadSurd), Unsupported> { let x = qadd(
&origin.0, &qsub(&qvalue(cos, u)?, &qvalue(sin, v)?)?, )?; let y = qadd( &origin.1,
&qadd(&qvalue(sin, u)?, &qvalue(cos, v)?)?, )?; Ok((x, y)) }
#[rustfmt::skip]
fn point_expr(point: &(QuadSurd, QuadSurd)) -> (Expr, Expr) { (qexpr(&point.0), qexpr(&point.1)) }
#[rustfmt::skip]
fn sorted_points(mut points: Vec<(Expr, Expr)>) -> Vec<(Expr, Expr)> { points.sort();
points.dedup(); points }
#[rustfmt::skip]
fn sorted_exprs(mut exprs: Vec<Expr>) -> Vec<Expr> { exprs.sort(); exprs.dedup(); exprs }
#[rustfmt::skip]
fn semi_axis(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
if value.sign_real()? == core::cmp::Ordering::Less {
return Err(Unsupported::OutOfScope("conic_coefficient_budget")); } sqrt_value(value) }
#[rustfmt::skip]
fn centered_properties( kind: ConicKind, coeffs: &Coeffs, turn: &Coeffs, cos: &QuadSurd,
sin: &QuadSurd, x: &SymbolId, y: &SymbolId, ) -> Result<ConicProperties, Unsupported> {
let delta = invariants(coeffs)?.0; let (h, k) = center(coeffs, &delta)?;
let f = shifted_constant(coeffs, &h, &k)?; let mut properties = ConicProperties { kind,
canonical_eq: centered(&turn.a, &turn.c, &f, x, y), center: Some((qexpr(&h), qexpr(&k))),
rotation: rotation_expr(coeffs, cos, sin), foci: Vec::new(), vertices: Vec::new(),
eccentricity: None, asymptotes: Vec::new(), directrices: Vec::new(), }; let origin = (h, k);
match kind { ConicKind::Circle => fill_circle(&mut properties, turn, &f, cos, sin, &origin)?,
ConicKind::Ellipse => fill_ellipse(&mut properties, turn, &f, cos, sin, &origin, x, y)?,
ConicKind::Hyperbola => { fill_hyperbola(&mut properties, turn, &f, cos, sin, &origin, x, y)? }
_ => {} } Ok(properties) }
#[rustfmt::skip]
fn rotation_expr( coeffs: &Coeffs, cos: &QuadSurd, sin: &QuadSurd, ) -> Option<(Expr, Expr)> {
(!coeffs.b.is_zero()).then(|| (qexpr(cos), qexpr(sin))) }
#[rustfmt::skip]
fn fill_circle( properties: &mut ConicProperties, turn: &Coeffs, f: &QuadSurd, cos: &QuadSurd,
sin: &QuadSurd, origin: &(QuadSurd, QuadSurd), ) -> Result<(), Unsupported> {
let radius = semi_axis(&qdiv(&qsub(&zero(), f)?, &turn.a)?)?;
let points = [(&radius, &zero()), (&zero(), &radius)]; let mut vertices = Vec::new();
for (u, v) in points { for sign in [&one(), &rat(-1)] { let du = qmul(sign, u)?;
let dv = qmul(sign, v)?; vertices.push(point_expr(&map_point(&du, &dv, cos, sin, origin)?)); } }
properties.vertices = sorted_points(vertices);
properties.foci = sorted_points(vec![point_expr(origin)]);
properties.eccentricity = Some(Expr::int(0)); Ok(()) }
#[rustfmt::skip]
fn fill_ellipse( properties: &mut ConicProperties, turn: &Coeffs, f: &QuadSurd, cos: &QuadSurd,
sin: &QuadSurd, origin: &(QuadSurd, QuadSurd), x: &SymbolId, y: &SymbolId,
) -> Result<(), Unsupported> { let a2 = qdiv(&qsub(&zero(), f)?, &turn.a)?;
let b2 = qdiv(&qsub(&zero(), f)?, &turn.c)?;
let horizontal = a2.cmp_real(&b2)? != core::cmp::Ordering::Less;
let (major2, minor2) = if horizontal { (a2.clone(), b2.clone()) } else { (b2, a2) };
let a = semi_axis(&major2)?; let b = semi_axis(&minor2)?; let (ux, uy, vx, vy) = if horizontal {
(a.clone(), zero(), zero(), b.clone()) } else { (zero(), a.clone(), b.clone(), zero()) };
let vertices = vec![ point_expr(&map_point(&ux, &uy, cos, sin, origin)?),
point_expr(&map_point(&qmul(&rat(-1), &ux)?, &qmul(&rat(-1), &uy)?, cos, sin, origin)?),
point_expr(&map_point(&vx, &vy, cos, sin, origin)?),
point_expr(&map_point(&qmul(&rat(-1), &vx)?, &qmul(&rat(-1), &vy)?, cos, sin, origin)?), ];
properties.vertices = sorted_points(vertices); let c2 = qsub(&major2, &minor2)?; if c2.is_zero() {
properties.foci = sorted_points(vec![point_expr(origin)]);
properties.eccentricity = Some(Expr::int(0)); return Ok(()); } let c = semi_axis(&c2)?;
let (fx, fy) = if horizontal { (c.clone(), zero()) } else { (zero(), c) };
properties.foci = sorted_points(vec![ point_expr(&map_point(&fx, &fy, cos, sin, origin)?),
point_expr(&map_point(&qmul(&rat(-1), &fx)?, &qmul(&rat(-1), &fy)?, cos, sin, origin)?), ]);
properties.eccentricity = Some(qexpr(&semi_axis(&qdiv(&c2, &major2)?)?));
properties.directrices = directrices(&major2, &c2, horizontal, cos, sin, origin, x, y)?; Ok(()) }
#[rustfmt::skip]
fn fill_hyperbola( properties: &mut ConicProperties, turn: &Coeffs, f: &QuadSurd, cos: &QuadSurd,
sin: &QuadSurd, origin: &(QuadSurd, QuadSurd), x: &SymbolId, y: &SymbolId,
) -> Result<(), Unsupported> { let minus_f = qsub(&zero(), f)?;
let along_u = qmul(&minus_f, &turn.a)?.sign_real()? == core::cmp::Ordering::Greater;
let (a2, b2) = if along_u { ( qdiv(&minus_f, &turn.a)?, qdiv(f, &turn.c)?, ) } else { (
qdiv(&minus_f, &turn.c)?, qdiv(f, &turn.a)?, ) }; let a = semi_axis(&a2)?;
let (ax, ay) = if along_u { (a.clone(), zero()) } else { (zero(), a.clone()) };
properties.vertices = sorted_points(vec![ point_expr(&map_point(&ax, &ay, cos, sin, origin)?),
point_expr(&map_point(&qmul(&rat(-1), &ax)?, &qmul(&rat(-1), &ay)?, cos, sin, origin)?), ]);
let c2 = qadd(&a2, &b2)?; let c = semi_axis(&c2)?; let (fx, fy) = if along_u { (c.clone(), zero())
} else { (zero(), c) }; properties.foci = sorted_points(vec![
point_expr(&map_point(&fx, &fy, cos, sin, origin)?),
point_expr(&map_point(&qmul(&rat(-1), &fx)?, &qmul(&rat(-1), &fy)?, cos, sin, origin)?), ]);
properties.eccentricity = Some(qexpr(&semi_axis(&qdiv(&c2, &a2)?)?));
let slope = semi_axis(&qdiv(&b2, &a2)?)?; let mut asymptotes = Vec::new();
for sign in [&one(), &rat(-1)] { let k = qmul(sign, &slope)?;
if let Some(expr) = asymptote_line(&k, along_u, cos, sin, origin, x, y) { asymptotes.push(expr); } }
properties.asymptotes = sorted_exprs(asymptotes); properties.directrices =
directrices(&a2, &c2, along_u, cos, sin, origin, x, y)?; Ok(()) }
#[rustfmt::skip]
fn offset(a: &QuadSurd, b: &QuadSurd, origin: &(QuadSurd, QuadSurd)) -> Option<QuadSurd> {
qadd(&qmul(a, &origin.0).ok()?, &qmul(b, &origin.1).ok()?).ok() }
#[rustfmt::skip]
fn asymptote_line( slope: &QuadSurd, along_u: bool, cos: &QuadSurd, sin: &QuadSurd,
origin: &(QuadSurd, QuadSurd), x: &SymbolId, y: &SymbolId, ) -> Option<Expr> {
let (ax, ay) = if along_u { ( qsub(&qsub(&zero(), sin).ok()?, &qmul(slope, cos).ok()?).ok()?,
qsub(cos, &qmul(slope, sin).ok()?).ok()?, ) } else { ( qadd(cos, &qmul(slope, sin).ok()?).ok()?,
qsub(sin, &qmul(slope, cos).ok()?).ok()?, ) };
let constant = qsub(&zero(), &offset(&ax, &ay, origin)?).ok()?; linear(&ax, &ay, &constant, x, y) }
#[rustfmt::skip]
fn directrices( major2: &QuadSurd, c2: &QuadSurd, horizontal: bool, cos: &QuadSurd, sin: &QuadSurd,
origin: &(QuadSurd, QuadSurd), x: &SymbolId, y: &SymbolId, ) -> Result<Vec<Expr>, Unsupported> {
let dist2 = qdiv(&qmul(major2, major2)?, c2)?; let Ok(dist) = sqrt_value(&dist2) else {
return Ok(Vec::new()); }; let (ax, ay) = if horizontal { (cos.clone(), sin.clone()) } else {
(qsub(&zero(), sin)?, cos.clone()) }; let shift = match offset(&ax, &ay, origin) {
Some(value) => value, None => return Ok(Vec::new()), }; let mut lines = Vec::new();
for sign in [&one(), &rat(-1)] { let constant = qsub(&qsub(&zero(), &shift)?, &qmul(sign, &dist)?)?;
if let Some(line) = linear(&ax, &ay, &constant, x, y) { lines.push(line); } }
Ok(sorted_exprs(lines)) }
#[rustfmt::skip]
fn zero_delta_properties( kind: ConicKind, coeffs: &Coeffs, turn: &Coeffs, cos: &QuadSurd,
sin: &QuadSurd, x: &SymbolId, y: &SymbolId, ) -> Result<ConicProperties, Unsupported> {
let mut properties = ConicProperties { kind,
canonical_eq: Expr::rel(RelOp::Eq, qexpr(&turn.f), Expr::int(0)), center: None,
rotation: rotation_expr(coeffs, cos, sin), foci: Vec::new(), vertices: Vec::new(),
eccentricity: None, asymptotes: Vec::new(), directrices: Vec::new(), };
let origin = (zero(), zero()); if !turn.a.is_zero() {
let h = qdiv(&qsub(&zero(), &turn.d)?, &qmul(&rat(2), &turn.a)?)?;
let f = qsub(&turn.f, &qmul(&turn.a, &qmul(&h, &h)?)?)?; let canonical = sum_terms(vec![
shifted_square(&turn.a, &h, x), term(&turn.e, vec![Expr::Symbol(y.clone())]), term(&f, Vec::new()),
]); properties.canonical_eq = Expr::rel(RelOp::Eq, canonical, Expr::int(0));
if kind == ConicKind::Parabola && !turn.e.is_zero() { let v = qdiv(&qsub(&zero(), &f)?, &turn.e)?;
let p = qdiv(&qsub(&zero(), &turn.e)?, &qmul(&rat(4), &turn.a)?)?; properties.vertices =
sorted_points(vec![point_expr(&map_point(&h, &v, cos, sin, &origin)?)]);
properties.foci = sorted_points(vec![point_expr(&map_point( &h, &qadd(&v, &p)?, cos, sin, &origin,
)?)]); let directrix = qsub(&v, &p)?; if let Some(line) = linear( &qsub(&zero(), sin)?, cos,
&qsub(&zero(), &directrix)?, x, y, ) { properties.directrices = vec![line]; }
properties.eccentricity = Some(Expr::int(1)); } return Ok(properties); } if !turn.c.is_zero() {
let k = qdiv(&qsub(&zero(), &turn.e)?, &qmul(&rat(2), &turn.c)?)?;
let f = qsub(&turn.f, &qmul(&turn.c, &qmul(&k, &k)?)?)?; let canonical = sum_terms(vec![
shifted_square(&turn.c, &k, y), term(&turn.d, vec![Expr::Symbol(x.clone())]), term(&f, Vec::new()),
]); properties.canonical_eq = Expr::rel(RelOp::Eq, canonical, Expr::int(0));
if kind == ConicKind::Parabola && !turn.d.is_zero() { let u = qdiv(&qsub(&zero(), &f)?, &turn.d)?;
let p = qdiv(&qsub(&zero(), &turn.d)?, &qmul(&rat(4), &turn.c)?)?; properties.vertices =
sorted_points(vec![point_expr(&map_point(&u, &k, cos, sin, &origin)?)]);
properties.foci = sorted_points(vec![point_expr(&map_point( &qadd(&u, &p)?, &k, cos, sin, &origin,
)?)]); let directrix = qsub(&u, &p)?; if let Some(line) = linear( cos, sin,
&qsub(&zero(), &directrix)?, x, y, ) { properties.directrices = vec![line]; }
properties.eccentricity = Some(Expr::int(1)); } } Ok(properties) }
#[rustfmt::skip]
fn properties(problem: &Expr) -> Result<Option<ConicProperties>, Unsupported> {
let Some((coeffs, x, y)) = parse(problem)? else { return Ok(None); }; let kind = kind_of(&coeffs)?;
let Some((cos, sin)) = rotation(&coeffs)? else {
return Err(Unsupported::OutOfScope(IRRATIONAL_ROTATION)); };
let turn = rotated(&coeffs, &cos, &sin)?; let delta = invariants(&coeffs)?.0;
let props = if delta.is_zero() { zero_delta_properties(kind, &coeffs, &turn, &cos, &sin, &x, &y)?
} else { centered_properties(kind, &coeffs, &turn, &cos, &sin, &x, &y)? }; Ok(Some(props)) }
#[rustfmt::skip]
fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
let Some(props) = properties(problem)? else { return Ok(None); }; Ok(Some(outcome( problem.clone(),
Obligation::ConicCheck, Some(Answer::Conic(props)), Vec::new(), ))) }
/// Routes conic inputs selected by `--conic` or `--method conic_classify`.
#[rustfmt::skip]
pub(super) fn classify( input: &Expr, opts: &Opts,
) -> Option<Result<Classification, Unsupported>> {
let mode = opts.analysis_mode() == Some(crate::ast::AnalysisMode::ConicSection);
let forced = opts.method() == Some(MethodId::ConicClassify); if !mode && !forced { return None; }
if opts.area_mode() { return Some(Err(Unsupported::OutOfScope("area_conic_conflict"))); }
if opts.deriv_order().is_some() {
return Some(Err(Unsupported::OutOfScope("deriv_order_m4_conflict"))); } match parse(input) {
Ok(Some(_)) => Some(Ok(Classification { problem: input.clone(),
kind: ProblemKind::ComplexComb(MethodId::ConicClassify), target_vars: Vec::new(), target: None, })),
Ok(None) if forced => Some(Err(Unsupported::OutOfScope("method_problem_mismatch"))),
Ok(None) => None, Err(error) => Some(Err(error)), } }
/// Ordered phases for the conic classifier.
#[rustfmt::skip]
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
(method == MethodId::ConicClassify).then_some(&[PhaseId::ConicCompleteSquare]) }
/// Dispatches the conic plan phase.
#[rustfmt::skip]
pub(super) fn phase( phase: PhaseId, method: MethodId, problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> { match phase {
PhaseId::ConicCompleteSquare if method == MethodId::ConicClassify => solve_kernel(problem),
_ => Ok(None), } }
/// Dispatches the conic YAML kernel by name.
#[rustfmt::skip]
pub(super) fn named_kernel( name: &str, problem: &Expr,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
(name == "conic_classify_canonical").then(|| solve_kernel(problem)) }
