//! Function study: domain, intercepts, parity, asymptotes, extrema and samples.
#![allow(clippy::possible_missing_else, clippy::type_complexity)]
use super::classifier::{Classification, ProblemKind};
use super::graph_sample;
use super::ineq_roots::roots_of;
use super::kernels::{KernelOutcome, outcome};
use crate::ast::{
    AnalysisMode, Answer, Asymptote, AsymptoteKind, Constraint, Domain, Expr, Extremum,
    ExtremumKind, FuncKind, FunctionAnalysis, MethodId, Obligation, Opts, Parity, PhaseId, RelOp,
    SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::{RationalForm, extract_rational};
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeSet;
#[rustfmt::skip]
fn neg(expr: Expr) -> Expr { Expr::mul(vec![Expr::int(-1), expr]) }
#[rustfmt::skip]
fn minus_one(expr: Expr) -> Expr { Expr::add(vec![expr, Expr::int(-1)]) }
#[rustfmt::skip]
fn one_minus_square(expr: &Expr) -> Expr {
Expr::add(vec![Expr::int(1), neg(Expr::pow(expr.clone(), Expr::int(2)))]) }
#[rustfmt::skip]
fn symbolic(expr: &Expr) -> bool { !expr.free_symbols().is_empty() }
/// Routes function-study inputs selected by `--analyze` or `function_analyze`.
#[rustfmt::skip]
pub(super) fn classify( input: &Expr, opts: &Opts,
) -> Option<Result<Classification, Unsupported>> {
let mode = opts.analysis_mode() == Some(AnalysisMode::FunctionProperties);
let forced = opts.method() == Some(MethodId::FunctionAnalyze); if !mode && !forced { return None; }
if opts.area_mode() { return Some(Err(Unsupported::OutOfScope("area_m4_conflict"))); }
if opts.deriv_order().is_some() {
return Some(Err(Unsupported::OutOfScope("deriv_order_m4_conflict"))); }
match parse_function(input, opts.target_var()) { Ok(Some((_, var))) => Some(Ok(Classification {
problem: input.clone(), kind: ProblemKind::ComplexComb(MethodId::FunctionAnalyze),
target_vars: vec![var.clone()], target: Some(var), })),
Ok(None) if forced => Some(Err(Unsupported::OutOfScope("method_problem_mismatch"))),
Ok(None) => None, Err(error) => Some(Err(error)), } }
#[rustfmt::skip]
fn parse_function( input: &Expr, target: Option<&SymbolId>,
) -> Result<Option<(Expr, SymbolId)>, Unsupported> { let function = match input {
Expr::Rel(RelOp::Eq, left, right) => {
if matches!(left.as_ref(), Expr::Symbol(_)) && !matches!(right.as_ref(), Expr::Symbol(_)) {
right.as_ref().clone() } else if matches!(right.as_ref(), Expr::Symbol(_))
&& !matches!(left.as_ref(), Expr::Symbol(_)) { left.as_ref().clone() } else { return Ok(None); } }
Expr::Symbol(_) | Expr::Rel(..) | Expr::System(_) => return Ok(None), other => other.clone(), };
let symbols = function.free_symbols(); let var = target.cloned().or_else(|| {
(symbols.len() == 1).then(|| symbols.into_iter().next()).flatten() }); let Some(var) = var else {
return Ok(None); };
if !function.free_symbols().contains(&var) || function.free_symbols().len() != 1 { return Ok(None);
} Ok(Some((function, var))) }
#[rustfmt::skip]
fn collect_domain(expr: &Expr, out: &mut BTreeSet<Constraint>) { match expr {
Expr::Pow(base, exponent) => { power_guard(base, exponent, out); collect_domain(base, out);
collect_domain(exponent, out); } Expr::Func(kind, args) => { function_guard(*kind, args, out);
for arg in args { collect_domain(arg, out); } }
Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => { for item in items {
collect_domain(item, out); } } Expr::Rel(_, left, right) => { collect_domain(left, out);
collect_domain(right, out); } _ => {} } }
#[rustfmt::skip]
fn power_guard(base: &Expr, exponent: &Expr, out: &mut BTreeSet<Constraint>) { match exponent {
Expr::Int(value) if value.is_negative() && symbolic(base) => {
out.insert(Constraint::non_zero(base.clone())); } Expr::Rat(value) if symbolic(base) => {
if value.denom().to_i64().is_some_and(|denom| denom % 2 == 0) {
out.insert(Constraint::non_negative(base.clone())); } if value.is_negative() {
out.insert(Constraint::non_zero(base.clone())); } } _ => {} } }
#[rustfmt::skip]
fn function_guard(kind: FuncKind, args: &[Expr], out: &mut BTreeSet<Constraint>) {
let Some(argument) = args.first() else { return; }; match kind { FuncKind::Sqrt => {
if symbolic(argument) { out.insert(Constraint::non_negative(argument.clone())); } }
FuncKind::Root => { if let [degree, radicand] = args && symbolic(radicand) && match degree {
Expr::Int(value) => value.to_i64().is_none_or(|value| value < 2 || value % 2 == 0), _ => true, } {
out.insert(Constraint::non_negative(radicand.clone())); } } FuncKind::Ln | FuncKind::Log10 => {
out.insert(Constraint::positive(argument.clone())); } FuncKind::Log => {
out.insert(Constraint::positive(argument.clone())); if let Some(base) = args.get(1) && symbolic(base) {
out.insert(Constraint::positive(base.clone()));
out.insert(Constraint::non_zero(minus_one(base.clone()))); } } FuncKind::Tan | FuncKind::Sec => {
out.insert(Constraint::non_zero(Expr::func( FuncKind::Cos, vec![argument.clone()], ))); }
FuncKind::Cot | FuncKind::Csc => { out.insert(Constraint::non_zero(Expr::func( FuncKind::Sin,
vec![argument.clone()], ))); } FuncKind::Asin | FuncKind::Acos => {
out.insert(Constraint::non_negative(one_minus_square(argument))); } _ => {} } }
#[rustfmt::skip]
fn value_at(expr: &Expr, var: &SymbolId, point: &Expr) -> Option<QuadSurd> {
let substituted = super::ode::substitute(expr, var, point);
let value = crate::canon::canon(&substituted).ok()?; QuadSurd::try_from_expr(&value).ok().flatten()
}
#[rustfmt::skip]
fn constraint_holds(constraint: &Constraint, var: &SymbolId, point: &Expr) -> Option<bool> {
let (expr, check): (&Expr, fn(core::cmp::Ordering) -> bool) = match constraint {
Constraint::NonZero(expr) => (expr, |sign| sign != core::cmp::Ordering::Equal),
Constraint::NonNegative(expr) => (expr, |sign| sign != core::cmp::Ordering::Less),
Constraint::Positive(expr) => (expr, |sign| sign == core::cmp::Ordering::Greater),
Constraint::Negative(expr) => (expr, |sign| sign == core::cmp::Ordering::Less),
Constraint::Zero(expr) => (expr, |sign| sign == core::cmp::Ordering::Equal), };
let value = value_at(expr, var, point)?; Some(check(value.sign_real().ok()?)) }
#[rustfmt::skip]
fn in_domain(domain: &Domain, var: &SymbolId, point: &Expr) -> bool { domain .constraints .iter()
.all(|item| constraint_holds(item, var, point) == Some(true)) }
#[rustfmt::skip]
fn sorted_values(mut values: Vec<Expr>) -> Vec<Expr> { for value in &mut values {
if let Ok(canonical) = crate::canon::canon(value) { *value = canonical; } } values.sort();
values.dedup(); values }
#[rustfmt::skip]
fn roots_from_poly(poly: &UniPoly) -> Result<Vec<Expr>, Unsupported> {
let mut values = roots_of(poly)? .into_iter() .map(|value| value.to_expr()) .collect::<Vec<_>>();
values.sort(); values.dedup(); Ok(values) }
#[rustfmt::skip]
fn zeros(expr: &Expr, var: &SymbolId) -> Result<Vec<Expr>, Unsupported> {
if let Some(form) = extract_rational(expr, var)? { return roots_from_poly(&form.numer); }
let mut values = Vec::new(); match expr { Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
values = zeros(&args[0], var)?; }
Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
values = zeros(&minus_one(args[0].clone()), var)?; }
Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
values = zeros(&minus_one(args[0].clone()), var)?; } Expr::Func(FuncKind::Sin | FuncKind::Tan, args)
if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) => { values.push(Expr::int(0)); }
Expr::Mul(items) => { for item in items {
if matches!(item, Expr::Pow(_, exponent) if is_negative_exponent(exponent)) { continue; }
values.extend(zeros(item, var)?); } } _ => {} } Ok(sorted_values(values)) }
#[rustfmt::skip]
fn is_negative_exponent(exponent: &Expr) -> bool {
matches!(exponent, Expr::Int(value) if value.is_negative())
|| matches!(exponent, Expr::Rat(value) if value.is_negative()) }
#[rustfmt::skip]
fn filtered_roots( expr: &Expr, var: &SymbolId, domain: &Domain,
) -> Result<Vec<Expr>, Unsupported> { Ok(zeros(expr, var)? .into_iter()
.filter(|root| in_domain(domain, var, root)) .collect()) }
#[rustfmt::skip]
fn rational_form(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
let form = extract_rational(expr, var).ok().flatten()?; Some((form.numer, form.denom)) }
#[rustfmt::skip]
fn forms_equal(left: &(UniPoly, UniPoly), right: &(UniPoly, UniPoly)) -> bool {
left.0 == right.0 && left.1 == right.1 }
#[rustfmt::skip]
fn forms_opposite(left: &(UniPoly, UniPoly), right: &(UniPoly, UniPoly)) -> bool {
matches!(right.0.checked_neg(), Ok(negated) if negated == left.0) && left.1 == right.1 }
#[rustfmt::skip]
fn contains_transcendental(expr: &Expr) -> bool { match expr { Expr::Func( FuncKind::Sin
| FuncKind::Cos | FuncKind::Tan | FuncKind::Cot | FuncKind::Sec | FuncKind::Csc | FuncKind::Sinh
| FuncKind::Cosh | FuncKind::Tanh | FuncKind::Asin | FuncKind::Acos | FuncKind::Atan, _, ) => true,
other => other.any_child(contains_transcendental), } }
#[rustfmt::skip]
fn parity(function: &Expr, var: &SymbolId) -> Result<Parity, Unsupported> {
let reflected = super::ode::substitute(function, var, &neg(Expr::Symbol(var.clone())));
if let (Some(base), Some(flipped)) = (rational_form(function, var), rational_form(&reflected, var))
{ if forms_equal(&flipped, &base) { return Ok(Parity::Even); } if forms_opposite(&flipped, &base) {
return Ok(Parity::Odd); } return Ok(Parity::Neither); } if contains_transcendental(function) {
return Ok(Parity::Neither); } let reflected = crate::canon::canon(&reflected)?;
let base = crate::canon::canon(function)?; let inverted = crate::canon::canon(&neg(base.clone()))?;
if reflected == base { Ok(Parity::Even) } else if reflected == inverted { Ok(Parity::Odd) } else {
Ok(Parity::Neither) } }
#[rustfmt::skip]
fn sign_at(expr: &Expr, var: &SymbolId, point: &Expr) -> Option<core::cmp::Ordering> {
value_at(expr, var, point)?.sign_real().ok() }
#[rustfmt::skip]
fn sign_change(first: &Expr, var: &SymbolId, point: &Expr) -> Option<ExtremumKind> {
let left = sign_at(first, var, &minus_one(point.clone()))?;
let right = sign_at(first, var, &Expr::add(vec![point.clone(), Expr::int(1)]))?;
match (left, right) {
(core::cmp::Ordering::Less, core::cmp::Ordering::Greater) => Some(ExtremumKind::LocalMin),
(core::cmp::Ordering::Greater, core::cmp::Ordering::Less) => Some(ExtremumKind::LocalMax),
_ => None, } }
#[rustfmt::skip]
fn extrema( function: &Expr, first: &Expr, second: &Expr, var: &SymbolId, critical: &[Expr],
) -> Vec<Extremum> { let mut extrema = Vec::new(); for point in critical {
let kind = match sign_at(second, var, point) {
Some(core::cmp::Ordering::Greater) => Some(ExtremumKind::LocalMin),
Some(core::cmp::Ordering::Less) => Some(ExtremumKind::LocalMax),
_ => sign_change(first, var, point), }; let Some(kind) = kind else { continue; };
let Some(value) = value_at(function, var, point) else { continue; }; extrema.push(Extremum { kind,
x: point.clone(), y: value.to_expr(), }); } extrema }
#[rustfmt::skip]
fn inflections(second: &Expr, var: &SymbolId, roots: Vec<Expr>) -> Vec<Expr> { roots .into_iter()
.filter(|point| { let left = sign_at(second, var, &minus_one(point.clone()));
let right = sign_at(second, var, &Expr::add(vec![point.clone(), Expr::int(1)])); matches!(
(left, right), (Some(core::cmp::Ordering::Less), Some(core::cmp::Ordering::Greater))
| (Some(core::cmp::Ordering::Greater), Some(core::cmp::Ordering::Less)) ) }) .collect() }
#[rustfmt::skip]
fn vertical_asymptote(var: &SymbolId, root: &Expr) -> Asymptote { Asymptote {
kind: AsymptoteKind::Vertical, expr: Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.clone()),
} }
#[rustfmt::skip]
fn line_answer(value: Expr) -> Expr { Expr::rel(RelOp::Eq, Expr::sym("y"), value) }
#[rustfmt::skip]
fn asymptotes( function: &Expr, var: &SymbolId,
) -> Result<(Vec<Asymptote>, Vec<QuadSurd>), Unsupported> { let mut list = Vec::new();
let mut poles = Vec::new(); let form = extract_rational(function, var)?; if let Some(form) = &form
&& form.denom.degree().is_some_and(|degree| degree > 0) {
for root in roots_from_poly(&form.denom)? {
if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() { poles.push(value); }
list.push(vertical_asymptote(var, &root)); }
let (quotient, _) = form.numer.checked_div_rem(&form.denom)?; match quotient.degree() {
None => list.push(Asymptote { kind: AsymptoteKind::Horizontal, expr: line_answer(Expr::int(0)), }),
Some(0) => list.push(Asymptote { kind: AsymptoteKind::Horizontal,
expr: line_answer(quotient.to_expr(var)), }), Some(1) => list.push(Asymptote {
kind: AsymptoteKind::Oblique, expr: line_answer(quotient.to_expr(var)), }), _ => {} } }
if form.is_none() { collect_power_poles(function, function, var, &mut poles, &mut list)?; }
collect_log_poles(function, var, &mut poles, &mut list)?; list.sort(); list.dedup(); poles.sort();
poles.dedup(); Ok((list, poles)) }
#[rustfmt::skip]
fn collect_power_poles( expr: &Expr, function: &Expr, var: &SymbolId, poles: &mut Vec<QuadSurd>,
list: &mut Vec<Asymptote>, ) -> Result<(), Unsupported> { match expr {
Expr::Pow(base, exponent) => { if is_negative_exponent(exponent) { for root in zeros(base, var)? {
if !verifier_constant_shape(&super::ode::substitute(function, var, &root)) { continue; }
if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() { poles.push(value); }
list.push(vertical_asymptote(var, &root)); } }
collect_power_poles(base, function, var, poles, list)?;
collect_power_poles(exponent, function, var, poles, list)?; }
Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => { for arg in args {
collect_power_poles(arg, function, var, poles, list)?; } } Expr::Rel(_, left, right) => {
collect_power_poles(left, function, var, poles, list)?;
collect_power_poles(right, function, var, poles, list)?; } _ => {} } Ok(()) }
#[rustfmt::skip]
fn collect_log_poles( expr: &Expr, var: &SymbolId, poles: &mut Vec<QuadSurd>,
list: &mut Vec<Asymptote>, ) -> Result<(), Unsupported> { match expr {
Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
for root in zeros(&args[0], var)? {
if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() { poles.push(value); }
list.push(vertical_asymptote(var, &root)); } collect_log_poles(&args[0], var, poles, list)?; }
Expr::Func(FuncKind::Log, args) if args.len() == 2 => { for root in zeros(&args[0], var)? {
if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() { poles.push(value); }
list.push(vertical_asymptote(var, &root)); } }
Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => { for arg in args {
collect_log_poles(arg, var, poles, list)?; } } Expr::Pow(base, exponent) => {
collect_log_poles(base, var, poles, list)?; collect_log_poles(exponent, var, poles, list)?; }
Expr::Rel(_, left, right) => { collect_log_poles(left, var, poles, list)?;
collect_log_poles(right, var, poles, list)?; } _ => {} } Ok(()) }
#[rustfmt::skip]
fn collect_breaks(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) -> Result<(), Unsupported> {
match expr { Expr::Pow(base, exponent) => {
if matches!(exponent.as_ref(), Expr::Int(value) if value.is_negative()) {
push_roots(&zeros(base, var)?, out); } collect_breaks(base, var, out)?;
collect_breaks(exponent, var, out)?; }
Expr::Func(FuncKind::Sqrt | FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
push_roots(&zeros(&args[0], var)?, out); collect_breaks(&args[0], var, out)?; }
Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => { for arg in args {
collect_breaks(arg, var, out)?; } } Expr::Rel(_, left, right) => { collect_breaks(left, var, out)?;
collect_breaks(right, var, out)?; } _ => {} } Ok(()) }
#[rustfmt::skip]
fn push_roots(roots: &[Expr], out: &mut Vec<QuadSurd>) { for root in roots {
if let Ok(Some(value)) = QuadSurd::try_from_expr(root) { out.push(value); } } }
#[rustfmt::skip]
fn feature_values(points: &[Expr]) -> Vec<QuadSurd> { let mut values = Vec::new();
for point in points { if let Ok(Some(value)) = QuadSurd::try_from_expr(point) { values.push(value);
} } values }
#[rustfmt::skip]
fn poly_sign(poly: &UniPoly, var: &SymbolId, point: &Expr) -> Option<core::cmp::Ordering> {
sign_at(&poly.to_expr(var), var, point) }
#[rustfmt::skip]
fn sign_product( left: core::cmp::Ordering, right: core::cmp::Ordering, ) -> core::cmp::Ordering {
use core::cmp::Ordering::{Equal, Greater, Less}; match (left, right) {
(Equal, _) | (_, Equal) => Equal, (Greater, Greater) | (Less, Less) => Greater, _ => Less, } }
#[rustfmt::skip]
fn rational_second_sign( second: &UniPoly, denom: &UniPoly, var: &SymbolId, point: &Expr,
) -> Option<core::cmp::Ordering> { Some(sign_product( poly_sign(second, var, point)?,
poly_sign(denom, var, point)?, )) }
#[rustfmt::skip]
fn rational_sign_change( first: &UniPoly, var: &SymbolId, point: &Expr, ) -> Option<ExtremumKind> {
let left = poly_sign(first, var, &minus_one(point.clone()))?;
let right = poly_sign(first, var, &Expr::add(vec![point.clone(), Expr::int(1)]))?;
match (left, right) {
(core::cmp::Ordering::Less, core::cmp::Ordering::Greater) => Some(ExtremumKind::LocalMin),
(core::cmp::Ordering::Greater, core::cmp::Ordering::Less) => Some(ExtremumKind::LocalMax),
_ => None, } }
#[rustfmt::skip]
fn derivative_numerators(form: &RationalForm) -> Result<(UniPoly, UniPoly), Unsupported> {
let numer = &form.numer; let denom = &form.denom; let numer_prime = numer.derivative()?;
let denom_prime = denom.derivative()?; let first = numer_prime .checked_mul(denom)?
.checked_sub(&numer.checked_mul(&denom_prime)?)?; let first_prime = first.derivative()?;
let doubled = first.checked_mul(&denom_prime)?.checked_scale(&Rat::from_i64(2))?;
let second = first_prime.checked_mul(denom)?.checked_sub(&doubled)?; Ok((first, second)) }
#[rustfmt::skip]
fn rational_points( first: &UniPoly, second: &UniPoly, denom: &UniPoly, function: &Expr,
var: &SymbolId, domain: &Domain, ) -> Result<(Vec<Expr>, Vec<Expr>, Vec<Extremum>), Unsupported> {
let critical = roots_from_poly(first)? .into_iter() .filter(|root| in_domain(domain, var, root))
.collect::<Vec<_>>(); let second_roots = roots_from_poly(second)? .into_iter()
.filter(|root| in_domain(domain, var, root)) .collect::<Vec<_>>(); let inflections = second_roots
.into_iter() .filter(|point| {
let left = rational_second_sign(second, denom, var, &minus_one(point.clone()));
let right = rational_second_sign(second, denom, var, &Expr::add(vec![ point.clone(), Expr::int(1),
])); matches!( (left, right), (Some(core::cmp::Ordering::Less), Some(core::cmp::Ordering::Greater))
| (Some(core::cmp::Ordering::Greater), Some(core::cmp::Ordering::Less)) ) }) .collect();
let mut extrema = Vec::new(); for point in &critical {
let kind = match rational_second_sign(second, denom, var, point) {
Some(core::cmp::Ordering::Greater) => Some(ExtremumKind::LocalMin),
Some(core::cmp::Ordering::Less) => Some(ExtremumKind::LocalMax),
_ => rational_sign_change(first, var, point), }; if let Some(kind) = kind
&& let Some(value) = value_at(function, var, point) { extrema.push(Extremum { kind,
x: point.clone(), y: value.to_expr(), }); } } Ok((critical, inflections, extrema)) }
#[rustfmt::skip]
fn literal_number(expr: &Expr) -> bool { matches!(expr, Expr::Int(_) | Expr::Rat(_)) }
#[rustfmt::skip]
fn verifier_constant_shape(expr: &Expr) -> bool { match expr { Expr::Int(_) | Expr::Rat(_) => true,
Expr::Const(_) | Expr::Symbol(_) => false, Expr::Pow(base, exponent) => {
verifier_constant_shape(base) && verifier_constant_shape(exponent) }
Expr::Mul(items) | Expr::Add(items) => items.iter().all(verifier_constant_shape),
Expr::Func(FuncKind::Sqrt, args) => { args.len() == 1 && literal_number(&args[0]) }
Expr::Func(FuncKind::Root, args) => {
args.len() == 2 && literal_number(&args[1]) && literal_number(&args[0]) } Expr::Func(
FuncKind::Abs | FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, args,
) => args.iter().all(verifier_constant_shape), _ => false, } }
#[rustfmt::skip]
fn analysis(function: &Expr, var: &SymbolId) -> Result<FunctionAnalysis, Unsupported> {
let mut domain = Domain::real(); let mut guards = BTreeSet::new();
collect_domain(function, &mut guards); for guard in guards { domain.insert(guard); }
let x_intercepts = filtered_roots(function, var, &domain)? .into_iter()
.filter(|root| verifier_constant_shape(&super::ode::substitute(function, var, root)))
.collect::<Vec<Expr>>(); let at_zero = super::ode::substitute(function, var, &Expr::int(0));
let y_intercept = if in_domain(&domain, var, &Expr::int(0)) && verifier_constant_shape(&at_zero) {
value_at(function, var, &Expr::int(0)).map(|value| value.to_expr()) } else { None };
let (critical_points, inflection_points, extrema) =
if let Some(form) = extract_rational(function, var)? {
let (first, second) = derivative_numerators(&form)?;
rational_points(&first, &second, &form.denom, function, var, &domain)? } else {
let first = super::deriv_rules::differentiate(function, var)?.0;
let second = super::deriv_rules::differentiate(&first, var)?.0;
let critical = filtered_roots(&first, var, &domain)?;
let second_roots = filtered_roots(&second, var, &domain)?;
let inflections = inflections(&second, var, second_roots);
let extrema = extrema(function, &first, &second, var, &critical); (critical, inflections, extrema)
}; let (asymptotes, poles) = asymptotes(function, var)?;
let mut features = feature_values(&x_intercepts); features.extend(feature_values(&critical_points));
features.extend(feature_values(&inflection_points)); let mut breaks = poles.clone();
collect_breaks(function, var, &mut breaks)?; breaks.sort(); breaks.dedup();
let graph_samples = graph_sample::samples(function, var, &features, &breaks); Ok(FunctionAnalysis {
var: var.clone(), domain, x_intercepts, y_intercept, parity: parity(function, var)?, asymptotes,
critical_points, extrema, inflection_points, graph_samples, }) }
#[rustfmt::skip]
fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
let Some((function, var)) = parse_function(problem, None)? else { return Ok(None); };
let result = analysis(&function, &var)?; Ok(Some(outcome( problem.clone(),
Obligation::FunctionAnalysisCheck, Some(Answer::FunctionAnalysis(result)), Vec::new(), ))) }
/// Ordered phases for function analysis.
#[rustfmt::skip]
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
(method == MethodId::FunctionAnalyze).then_some(&[PhaseId::FuncStudyProperty]) }
/// Dispatches the function-study plan phase.
#[rustfmt::skip]
pub(super) fn phase( phase: PhaseId, method: MethodId, problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> { match phase {
PhaseId::FuncStudyProperty if method == MethodId::FunctionAnalyze => solve_kernel(problem),
_ => Ok(None), } }
/// Dispatches the function-analysis YAML kernel by name.
#[rustfmt::skip]
pub(super) fn named_kernel( name: &str, problem: &Expr,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
(name == "func_analyze_properties").then(|| solve_kernel(problem)) }
